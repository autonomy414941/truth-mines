import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow
import TruthMines.TutteFiveFlowConjecture.FlowResistanceBounds

/-!
# Infinite `r_f = 3`, `ω' ≤ 4`, `ω → ∞` Bridgeless Cubic Snark Family

Constructs an explicit infinite family `flowSnark b` (`28 + 24 * b` vertices) of loopless,
bridgeless cubic graphs built from a central hub `hub`, three `9`-vertex corner `5`-poles, and
three cyclic chains of `b` copies of the `8`-vertex Petersen-fragment `4`-pole `X`, proving:

1. **Cubic Structure, Nowhere-Zero `5`-Flow & Bridgelessness
   (`flowSnark_card_vertices`, `flowSnark_isLooplessCubic`,
   `flowSnark_hasNowhereZeroIntFlow_five`, `flowSnark_isBridgeless`)**:
   every `flowSnark b` (`b : ℕ`) is a loopless, bridgeless cubic graph on `28 + 24 * b` vertices
   satisfying Tutte's `5`-Flow Conjecture.
2. **Bounded Flow Resistance & Weak Oddness (`flowSnark_flowResistance_le_three`,
   `flowSnark_flowResistance_eq_three`, `flowSnark_weakOddness_le_four`)**:
   `flowResistance (flowSnark b) ≤ 3` and `weakOddness (flowSnark b) ≤ 4` for all `b : ℕ`, with
   exact equality `flowResistance (flowSnark b) = 3` for all `b ≥ 5`.
3. **Unbounded Oddness (`flowSnark_oddness_ge`,
   `exists_bridgeless_cubic_flowResistance_three_oddness_ge`)**:
   `b ≤ oddness (flowSnark b)` for every `b : ℕ`. Combined with
   `oddness_le_four_of_flowResistance_le_two` (`r_f(G) ≤ 2 → ω(G) ≤ 4`) and
   `weakOddness_le_two_mul_flowResistance` (`ω'(G) ≤ 2 r_f(G)`), this completely resolves
   Fiol–Mazzuoccolo–Steffen (2018) Problem 5.9 for flow resistance `r_f` versus oddness `ω` and
   weak oddness `ω'`, pinpointing the sharp phase transition at `r_f = 2 → 3`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Vertex and Edge Types of `flowSnark b` -/

/-- Vertices of `flowSnark b` (`1 + 3 * 9 + 3 * b * 8 = 28 + 24 * b` vertices). -/
inductive SnarkV (b : ℕ) : Type
  | hub : SnarkV b
  | corner (c : Fin 3) (v : Fin 9) : SnarkV b
  | block (c : Fin 3) (i : Fin b) (v : Fin 8) : SnarkV b
  deriving DecidableEq

/-- Edges of `flowSnark b` (`3 + 3 * 11 + 3 * b * 10 + 3 * (b + 1) * 2 = 42 + 36 * b` edges). -/
inductive SnarkE (b : ℕ) : Type
  | spoke (c : Fin 3) : SnarkE b
  | cInt (c : Fin 3) (e : Fin 11) : SnarkE b
  | bInt (c : Fin 3) (i : Fin b) (e : Fin 10) : SnarkE b
  | wire (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2) : SnarkE b
  deriving DecidableEq

/-- Equivalence between `SnarkV b` and `Unit ⊕ (Fin 3 × Fin 9) ⊕ (Fin 3 × Fin b × Fin 8)`. -/
def snarkVEquiv (b : ℕ) :
    (Unit ⊕ (Fin 3 × Fin 9) ⊕ (Fin 3 × Fin b × Fin 8)) ≃ SnarkV b where
  toFun
    | .inl () => .hub
    | .inr (.inl (c, v)) => .corner c v
    | .inr (.inr (c, i, v)) => .block c i v
  invFun
    | .hub => .inl ()
    | .corner c v => .inr (.inl (c, v))
    | .block c i v => .inr (.inr (c, i, v))
  left_inv
    | .inl () => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (_, _, _)) => rfl
  right_inv
    | .hub => rfl
    | .corner _ _ => rfl
    | .block _ _ _ => rfl

instance instFintypeSnarkV (b : ℕ) : Fintype (SnarkV b) :=
  Fintype.ofEquiv _ (snarkVEquiv b)

lemma flowSnark_card_vertices (b : ℕ) : Fintype.card (SnarkV b) = 28 + 24 * b := by
  rw [← Fintype.card_congr (snarkVEquiv b)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Equivalence between `SnarkE b` and standard `Fin` sum/product types. -/
def snarkEEquiv (b : ℕ) :
    (Fin 3 ⊕ (Fin 3 × Fin 11) ⊕ (Fin 3 × Fin b × Fin 10) ⊕
      (Fin 3 × Fin (b + 1) × Fin 2)) ≃ SnarkE b where
  toFun
    | .inl c => .spoke c
    | .inr (.inl (c, e)) => .cInt c e
    | .inr (.inr (.inl (c, i, e))) => .bInt c i e
    | .inr (.inr (.inr (c, j, t))) => .wire c j t
  invFun
    | .spoke c => .inl c
    | .cInt c e => .inr (.inl (c, e))
    | .bInt c i e => .inr (.inr (.inl (c, i, e)))
    | .wire c j t => .inr (.inr (.inr (c, j, t)))
  left_inv
    | .inl _ => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (.inl (_, _, _))) => rfl
    | .inr (.inr (.inr (_, _, _))) => rfl
  right_inv
    | .spoke _ => rfl
    | .cInt _ _ => rfl
    | .bInt _ _ _ => rfl
    | .wire _ _ _ => rfl

instance instFintypeSnarkE (b : ℕ) : Fintype (SnarkE b) :=
  Fintype.ofEquiv _ (snarkEEquiv b)

/-! ### Gadget Adjacency Tables and Oriented Graph Definition -/

/-- Source endpoint in `Fin 8` of internal edge `e : Fin 10` of the `8`-vertex Petersen fragment `X`. -/
def xSrc : Fin 10 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1
  | 5 => 2 | 6 => 3 | 7 => 5 | 8 => 7 | 9 => 4

/-- Destination endpoint in `Fin 8` of internal edge `e : Fin 10` of `X`. -/
def xDst : Fin 10 → Fin 8
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
  | 5 => 6 | 6 => 7 | 7 => 7 | 8 => 4 | 9 => 6

/-- Source endpoint in `Fin 9` of internal edge `e : Fin 11` of the `9`-vertex corner `5`-pole `C`. -/
def cSrc : Fin 11 → Fin 9
  | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 2 | 4 => 0 | 5 => 1
  | 6 => 2 | 7 => 3 | 8 => 5 | 9 => 7 | 10 => 4

/-- Destination endpoint in `Fin 9` of internal edge `e : Fin 11` of `C`. -/
def cDst : Fin 11 → Fin 9
  | 0 => 1 | 1 => 8 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 6 | 7 => 7 | 8 => 7 | 9 => 4 | 10 => 6

/-- Right-terminal local vertex (`5` or `6`) for wire track `t : Fin 2` in `X`. -/
def xRightTerm (t : Fin 2) : Fin 8 := if t = 0 then 5 else 6

/-- Left-terminal local vertex (`0` or `3`) for wire track `t : Fin 2` in `X`. -/
def xLeftTerm (t : Fin 2) : Fin 8 := if t = 0 then 0 else 3

/-- Right-terminal local vertex (`5` or `6`) for wire track `t : Fin 2` in `C`. -/
def cRightTerm (t : Fin 2) : Fin 9 := if t = 0 then 5 else 6

/-- Left-terminal local vertex (`0` or `3`) for wire track `t : Fin 2` in `C`. -/
def cLeftTerm (t : Fin 2) : Fin 9 := if t = 0 then 0 else 3

/-- Source vertex of wire `(c, j, t)` in `flowSnark b`. -/
def wireSrc (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2) : SnarkV b :=
  if h : (j : ℕ) = 0 then
    .corner c (cRightTerm t)
  else
    .block c ⟨(j : ℕ) - 1, by omega⟩ (xRightTerm t)

/-- Destination vertex of wire `(c, j, t)` in `flowSnark b`. -/
def wireDst (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2) : SnarkV b :=
  if h : (j : ℕ) < b then
    .block c ⟨(j : ℕ), h⟩ (xLeftTerm t)
  else
    .corner (c + 1) (cLeftTerm t)

/-- The explicit `(28 + 24 * b)`-vertex oriented cubic graph `flowSnark b`. -/
def flowSnark (b : ℕ) : OrientedGraph (SnarkV b) (SnarkE b) where
  src
    | .spoke _ => .hub
    | .cInt c e => .corner c (cSrc e)
    | .bInt c i e => .block c i (xSrc e)
    | .wire c j t => wireSrc b c j t
  dst
    | .spoke c => .corner c 8
    | .cInt c e => .corner c (cDst e)
    | .bInt c i e => .block c i (xDst e)
    | .wire c j t => wireDst b c j t

/-! ### Exact Incoming, Outgoing, and Incident Edge Lists at Every Vertex -/

/-- Exact incoming edge Finset `{e | dst e = w}` at vertex `w : SnarkV b`. -/
def snarkInEdges (b : ℕ) : SnarkV b → Finset (SnarkE b)
  | .hub => ∅
  | .corner c v =>
    match v with
    | ⟨0, _⟩ => {.wire (c - 1) (Fin.last b) 0}
    | ⟨1, _⟩ => {.cInt c 0}
    | ⟨2, _⟩ => {.cInt c 2}
    | ⟨3, _⟩ => {.cInt c 3, .wire (c - 1) (Fin.last b) 1}
    | ⟨4, _⟩ => {.cInt c 4, .cInt c 9}
    | ⟨5, _⟩ => {.cInt c 5}
    | ⟨6, _⟩ => {.cInt c 6, .cInt c 10}
    | ⟨7, _⟩ => {.cInt c 7, .cInt c 8}
    | ⟨8, _⟩ => {.cInt c 1, .spoke c}
  | .block c i v =>
    match v with
    | ⟨0, _⟩ => {.wire c i.castSucc 0}
    | ⟨1, _⟩ => {.bInt c i 0}
    | ⟨2, _⟩ => {.bInt c i 1}
    | ⟨3, _⟩ => {.bInt c i 2, .wire c i.castSucc 1}
    | ⟨4, _⟩ => {.bInt c i 3, .bInt c i 8}
    | ⟨5, _⟩ => {.bInt c i 4}
    | ⟨6, _⟩ => {.bInt c i 5, .bInt c i 9}
    | ⟨7, _⟩ => {.bInt c i 6, .bInt c i 7}

/-- Exact outgoing edge Finset `{e | src e = w}` at vertex `w : SnarkV b`. -/
def snarkOutEdges (b : ℕ) : SnarkV b → Finset (SnarkE b)
  | .hub => {.spoke 0, .spoke 1, .spoke 2}
  | .corner c v =>
    match v with
    | ⟨0, _⟩ => {.cInt c 0, .cInt c 4}
    | ⟨1, _⟩ => {.cInt c 1, .cInt c 5}
    | ⟨2, _⟩ => {.cInt c 3, .cInt c 6}
    | ⟨3, _⟩ => {.cInt c 7}
    | ⟨4, _⟩ => {.cInt c 10}
    | ⟨5, _⟩ => {.cInt c 8, .wire c 0 0}
    | ⟨6, _⟩ => {.wire c 0 1}
    | ⟨7, _⟩ => {.cInt c 9}
    | ⟨8, _⟩ => {.cInt c 2}
  | .block c i v =>
    match v with
    | ⟨0, _⟩ => {.bInt c i 0, .bInt c i 3}
    | ⟨1, _⟩ => {.bInt c i 1, .bInt c i 4}
    | ⟨2, _⟩ => {.bInt c i 2, .bInt c i 5}
    | ⟨3, _⟩ => {.bInt c i 6}
    | ⟨4, _⟩ => {.bInt c i 9}
    | ⟨5, _⟩ => {.bInt c i 7, .wire c i.succ 0}
    | ⟨6, _⟩ => {.wire c i.succ 1}
    | ⟨7, _⟩ => {.bInt c i 8}

private lemma xSrc_ne_xDst : ∀ e : Fin 10, xSrc e ≠ xDst e := by decide
private lemma cSrc_ne_cDst : ∀ e : Fin 11, cSrc e ≠ cDst e := by decide
private lemma fin3_add_one_eq_iff : ∀ c₀ c : Fin 3, c₀ + 1 = c ↔ c₀ = c - 1 := by decide
private lemma cLeftTerm_eq_iff :
    ∀ (t : Fin 2) (v : Fin 9), cLeftTerm t = v ↔ ((v = 0 ∧ t = 0) ∨ (v = 3 ∧ t = 1)) := by decide
private lemma cRightTerm_eq_iff :
    ∀ (t : Fin 2) (v : Fin 9), cRightTerm t = v ↔ ((v = 5 ∧ t = 0) ∨ (v = 6 ∧ t = 1)) := by decide
private lemma xLeftTerm_eq_iff :
    ∀ (t : Fin 2) (v : Fin 8), xLeftTerm t = v ↔ ((v = 0 ∧ t = 0) ∨ (v = 3 ∧ t = 1)) := by decide
private lemma xRightTerm_eq_iff :
    ∀ (t : Fin 2) (v : Fin 8), xRightTerm t = v ↔ ((v = 5 ∧ t = 0) ∨ (v = 6 ∧ t = 1)) := by decide

lemma filter_dst_flowSnark_eq (b : ℕ) (w : SnarkV b) :
    Finset.univ.filter (fun e : SnarkE b => (flowSnark b).dst e = w) = snarkInEdges b w := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases w with
  | hub =>
    cases e with
    | spoke c₀ => simp [flowSnark, snarkInEdges]
    | cInt c₀ e₀ => simp [flowSnark, snarkInEdges]
    | bInt c₀ i₀ e₀ => simp [flowSnark, snarkInEdges]
    | wire c₀ j₀ t₀ =>
      dsimp [flowSnark, wireDst, snarkInEdges]
      split_ifs <;> simp
  | corner c v =>
    cases e with
    | spoke c₀ =>
      fin_cases v <;> simp [flowSnark, snarkInEdges, eq_comm]
    | cInt c₀ e₀ =>
      by_cases hc : c₀ = c
      · subst hc
        have h : ∀ (v' : Fin 9) (e' : Fin 11),
            cDst e' = v' ↔ SnarkE.cInt c₀ e' ∈ snarkInEdges b (.corner c₀ v') := by
          intro v' e'
          fin_cases v' <;>
            simp only [snarkInEdges, Finset.mem_insert, Finset.mem_singleton,
              SnarkE.cInt.injEq, true_and, reduceCtorEq, or_false] <;>
            revert e' <;> decide
        simpa [flowSnark] using h v e₀
      · fin_cases v <;> simp [flowSnark, snarkInEdges, hc]
    | bInt c₀ i₀ e₀ =>
      fin_cases v <;> simp [flowSnark, snarkInEdges]
    | wire c₀ j₀ t₀ =>
      have hj_iff : ¬((j₀ : ℕ) < b) ↔ j₀ = Fin.last b := by
        constructor
        · intro hnl; apply Fin.ext; dsimp [Fin.last]; omega
        · rintro rfl; dsimp [Fin.last]; omega
      dsimp [flowSnark, wireDst]
      by_cases hlt : (j₀ : ℕ) < b
      · have hne_last : j₀ ≠ Fin.last b := fun h => by rw [h] at hlt; dsimp [Fin.last] at hlt; omega
        fin_cases v <;> simp [hlt, snarkInEdges, hne_last]
      · have hj_last : j₀ = Fin.last b := hj_iff.mp hlt
        simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, fin3_add_one_eq_iff, cLeftTerm_eq_iff]
        subst hj_last
        fin_cases v <;> fin_cases t₀ <;> simp [snarkInEdges, eq_comm]
  | block c i v =>
    cases e with
    | spoke c₀ => fin_cases v <;> simp [flowSnark, snarkInEdges]
    | cInt c₀ e₀ => fin_cases v <;> simp [flowSnark, snarkInEdges]
    | bInt c₀ i₀ e₀ =>
      by_cases hci : c₀ = c ∧ i₀ = i
      · rcases hci with ⟨rfl, rfl⟩
        have h : ∀ (v' : Fin 8) (e' : Fin 10),
            xDst e' = v' ↔ SnarkE.bInt c₀ i₀ e' ∈ snarkInEdges b (.block c₀ i₀ v') := by
          intro v' e'
          fin_cases v' <;>
            simp only [snarkInEdges, Finset.mem_insert, Finset.mem_singleton,
              SnarkE.bInt.injEq, true_and, reduceCtorEq, or_false] <;>
            revert e' <;> decide
        simpa [flowSnark] using h v e₀
      · fin_cases v <;> simp [flowSnark, snarkInEdges] <;> tauto
    | wire c₀ j₀ t₀ =>
      dsimp [flowSnark, wireDst]
      by_cases hlt : (j₀ : ℕ) < b
      · have hj_eq : (⟨(j₀ : ℕ), hlt⟩ : Fin b) = i ↔ j₀ = i.castSucc := by
          constructor
          · intro h; apply Fin.ext; simpa using congrArg Fin.val h
          · rintro rfl; rfl
        simp only [hlt, ↓reduceDIte, SnarkV.block.injEq, hj_eq, xLeftTerm_eq_iff]
        fin_cases v <;> fin_cases t₀ <;> simp [snarkInEdges, eq_comm]
      · have hne_cs : j₀ ≠ i.castSucc := fun h => hlt (by rw [h]; exact i.isLt)
        fin_cases v <;> simp [hlt, snarkInEdges, hne_cs]

lemma filter_src_flowSnark_eq (b : ℕ) (w : SnarkV b) :
    Finset.univ.filter (fun e : SnarkE b => (flowSnark b).src e = w) = snarkOutEdges b w := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases w with
  | hub =>
    cases e with
    | spoke c₀ =>
      fin_cases c₀ <;> simp [flowSnark, snarkOutEdges]
    | cInt c₀ e₀ => simp [flowSnark, snarkOutEdges]
    | bInt c₀ i₀ e₀ => simp [flowSnark, snarkOutEdges]
    | wire c₀ j₀ t₀ =>
      dsimp [flowSnark, wireSrc, snarkOutEdges]
      split_ifs <;> simp
  | corner c v =>
    cases e with
    | spoke c₀ => fin_cases v <;> simp [flowSnark, snarkOutEdges]
    | cInt c₀ e₀ =>
      by_cases hc : c₀ = c
      · subst hc
        have h : ∀ (v' : Fin 9) (e' : Fin 11),
            cSrc e' = v' ↔ SnarkE.cInt c₀ e' ∈ snarkOutEdges b (.corner c₀ v') := by
          intro v' e'
          fin_cases v' <;>
            simp only [snarkOutEdges, Finset.mem_insert, Finset.mem_singleton,
              SnarkE.cInt.injEq, true_and, reduceCtorEq, or_false] <;>
            revert e' <;> decide
        simpa [flowSnark] using h v e₀
      · fin_cases v <;> simp [flowSnark, snarkOutEdges, hc]
    | bInt c₀ i₀ e₀ =>
      fin_cases v <;> simp [flowSnark, snarkOutEdges]
    | wire c₀ j₀ t₀ =>
      dsimp [flowSnark, wireSrc]
      by_cases hz : (j₀ : ℕ) = 0
      · have hj0 : j₀ = 0 := Fin.ext hz
        subst hj0
        simp only [Fin.val_zero, ↓reduceDIte, SnarkV.corner.injEq, cRightTerm_eq_iff]
        fin_cases v <;> fin_cases t₀ <;> simp [snarkOutEdges, eq_comm]
      · have hne0 : j₀ ≠ 0 := fun h => hz (by simp [h])
        fin_cases v <;> simp [hz, snarkOutEdges, hne0]
  | block c i v =>
    cases e with
    | spoke c₀ => fin_cases v <;> simp [flowSnark, snarkOutEdges]
    | cInt c₀ e₀ => fin_cases v <;> simp [flowSnark, snarkOutEdges]
    | bInt c₀ i₀ e₀ =>
      by_cases hci : c₀ = c ∧ i₀ = i
      · rcases hci with ⟨rfl, rfl⟩
        have h : ∀ (v' : Fin 8) (e' : Fin 10),
            xSrc e' = v' ↔ SnarkE.bInt c₀ i₀ e' ∈ snarkOutEdges b (.block c₀ i₀ v') := by
          intro v' e'
          fin_cases v' <;>
            simp only [snarkOutEdges, Finset.mem_insert, Finset.mem_singleton,
              SnarkE.bInt.injEq, true_and, reduceCtorEq, or_false] <;>
            revert e' <;> decide
        simpa [flowSnark] using h v e₀
      · fin_cases v <;> simp [flowSnark, snarkOutEdges] <;> tauto
    | wire c₀ j₀ t₀ =>
      dsimp [flowSnark, wireSrc]
      by_cases hz : (j₀ : ℕ) = 0
      · have hne_succ : j₀ ≠ i.succ := fun h => by simp [h] at hz
        fin_cases v <;> simp [hz, snarkOutEdges, hne_succ]
      · have hj_eq : (⟨(j₀ : ℕ) - 1, by omega⟩ : Fin b) = i ↔ j₀ = i.succ := by
          constructor
          · intro h; apply Fin.ext
            have hv := congrArg Fin.val h
            dsimp at hv ⊢; omega
          · rintro rfl; apply Fin.ext; simp
        simp only [hz, ↓reduceDIte, SnarkV.block.injEq, hj_eq, xRightTerm_eq_iff]
        fin_cases v <;> fin_cases t₀ <;> simp [snarkOutEdges, eq_comm]

lemma flowSnark_loopless (b : ℕ) (e : SnarkE b) :
    (flowSnark b).src e ≠ (flowSnark b).dst e := by
  cases e with
  | spoke c => simp [flowSnark]
  | cInt c e₀ =>
    simp only [flowSnark, ne_eq, SnarkV.corner.injEq, true_and]
    exact cSrc_ne_cDst e₀
  | bInt c i e₀ =>
    simp only [flowSnark, ne_eq, SnarkV.block.injEq, true_and]
    exact xSrc_ne_xDst e₀
  | wire c j t =>
    dsimp [flowSnark, wireSrc, wireDst]
    split_ifs with hz hlt hlt
    · simp
    · simp only [SnarkV.corner.injEq]
      intro h
      have h1 : ∀ c' : Fin 3, c' ≠ c' + 1 := by decide
      exact h1 c h.1
    · simp only [SnarkV.block.injEq]
      intro h
      have hv := congrArg Fin.val h.2.1
      dsimp at hv; omega
    · simp

lemma incidentEdges_flowSnark_eq (b : ℕ) (w : SnarkV b) :
    incidentEdges (flowSnark b) w = snarkInEdges b w ∪ snarkOutEdges b w := by
  rw [← filter_dst_flowSnark_eq b w, ← filter_src_flowSnark_eq b w]
  ext e
  simp [incidentEdges]

/-- Every `flowSnark b` (`b : ℕ`) is a loopless cubic (`3`-regular) graph. -/
theorem flowSnark_isLooplessCubic (b : ℕ) : IsLooplessCubic (flowSnark b) := by
  refine ⟨flowSnark_loopless b, fun w => ?_⟩
  change ∃ e₁ e₂ e₃ : SnarkE b,
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ incidentEdges (flowSnark b) w = {e₁, e₂, e₃}
  rw [incidentEdges_flowSnark_eq b w]
  cases w with
  | hub =>
    refine ⟨.spoke 0, .spoke 1, .spoke 2, by simp, by simp, by simp, ?_⟩
    ext e; simp [snarkInEdges, snarkOutEdges]
  | corner c v =>
    fin_cases v
    · refine ⟨.wire (c - 1) (Fin.last b) 0, .cInt c 0, .cInt c 4, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.cInt c 0, .cInt c 1, .cInt c 5, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.cInt c 2, .cInt c 3, .cInt c 6, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.cInt c 3, .wire (c - 1) (Fin.last b) 1, .cInt c 7, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
    · refine ⟨.cInt c 4, .cInt c 9, .cInt c 10, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
    · refine ⟨.cInt c 5, .cInt c 8, .wire c 0 0, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.cInt c 6, .cInt c 10, .wire c 0 1, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
    · refine ⟨.cInt c 7, .cInt c 8, .cInt c 9, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
    · refine ⟨.cInt c 1, .spoke c, .cInt c 2, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
  | block c i v =>
    fin_cases v
    · refine ⟨.wire c i.castSucc 0, .bInt c i 0, .bInt c i 3, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.bInt c i 0, .bInt c i 1, .bInt c i 4, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.bInt c i 1, .bInt c i 2, .bInt c i 5, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.bInt c i 2, .wire c i.castSucc 1, .bInt c i 6, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
    · refine ⟨.bInt c i 3, .bInt c i 8, .bInt c i 9, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
    · refine ⟨.bInt c i 4, .bInt c i 7, .wire c i.succ 0, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]; tauto
    · refine ⟨.bInt c i 5, .bInt c i 9, .wire c i.succ 1, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]
    · refine ⟨.bInt c i 6, .bInt c i 7, .bInt c i 8, by simp, by simp, by simp, ?_⟩
      ext e; simp [snarkInEdges, snarkOutEdges]

/-! ### Explicit Nowhere-Zero `5`-Flow and Bridgelessness for All `b : ℕ` -/

private def xFiveVal : Fin 3 → Fin 10 → ℤ
  | 0, 0 => -3 | 0, 1 => -2 | 0, 2 => -1 | 0, 3 => -1 | 0, 4 => -1
  | 0, 5 => -1 | 0, 6 => -4 | 0, 7 =>  3 | 0, 8 => -1 | 0, 9 => -2
  | 1, 0 => -3 | 1, 1 => -1 | 1, 2 => -2 | 1, 3 => -1 | 1, 4 => -2
  | 1, 5 =>  1 | 1, 6 => -4 | 1, 7 =>  2 | 1, 8 => -2 | 1, 9 => -3
  | 2, 0 => -3 | 2, 1 => -1 | 2, 2 =>  1 | 2, 3 => -1 | 2, 4 => -2
  | 2, 5 => -2 | 2, 6 => -3 | 2, 7 =>  2 | 2, 8 => -1 | 2, 9 => -2

private def cFiveVal : Fin 3 → Fin 11 → ℤ
  | 0, 0 => -3 | 0, 1 => -2 | 0, 2 => -1 | 0, 3 =>  3 | 0, 4 => -1 | 0, 5 => -1
  | 0, 6 => -4 | 0, 7 => -1 | 0, 8 =>  3 | 0, 9 =>  2 | 0, 10 =>  1
  | 1, 0 => -3 | 1, 1 => -2 | 1, 2 => -1 | 1, 3 =>  2 | 1, 4 => -1 | 1, 5 => -1
  | 1, 6 => -3 | 1, 7 => -1 | 1, 8 =>  3 | 1, 9 =>  2 | 1, 10 =>  1
  | 2, 0 => -3 | 2, 1 => -2 | 2, 2 => -4 | 2, 3 => -2 | 2, 4 => -1 | 2, 5 => -1
  | 2, 6 => -2 | 2, 7 => -4 | 2, 8 =>  3 | 2, 9 => -1 | 2, 10 => -2

private def wFiveVal : Fin 3 → Fin 2 → ℤ
  | 0, 0 => -4 | 0, 1 => -3
  | 1, 0 => -4 | 1, 1 => -2
  | 2, 0 => -4 | 2, 1 => -4

private def sFiveVal : Fin 3 → ℤ
  | 0 => 1 | 1 => 1 | 2 => -2

/-- Explicit uniform nowhere-zero integer `5`-flow on `flowSnark b`. -/
def snarkFiveFlow (b : ℕ) : SnarkE b → ℤ
  | .spoke c => sFiveVal c
  | .cInt c e => cFiveVal c e
  | .bInt c _ e => xFiveVal c e
  | .wire c _ t => wFiveVal c t

private lemma fin3_neg_one : (-1 : Fin 3) = 2 := by decide
private lemma fin3_sub_2 : (2 - 1 : Fin 3) = 1 := by decide

/-- Every member `flowSnark b` (`b : ℕ`) of the infinite snark family admits a nowhere-zero integer
`5`-flow (satisfying Tutte's `5`-Flow Conjecture). -/
theorem flowSnark_hasNowhereZeroIntFlow_five (b : ℕ) :
    HasNowhereZeroIntFlow (flowSnark b) 5 := by
  refine ⟨snarkFiveFlow b, ?_, ?_⟩
  · intro w
    rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
    cases w with
    | hub =>
      have h01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by
        simp
      have h12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
      simp only [snarkInEdges, snarkOutEdges, Finset.sum_empty,
        Finset.sum_insert h01, Finset.sum_pair h12, snarkFiveFlow, sFiveVal]
      norm_num
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkFiveFlow, cFiveVal, wFiveVal, sFiveVal,
          fin3_neg_one, fin3_sub_2]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkFiveFlow, xFiveVal, wFiveVal]
  · intro e
    cases e with
    | spoke c =>
      dsimp [snarkFiveFlow]
      have : ∀ c' : Fin 3, sFiveVal c' ≠ 0 ∧ |sFiveVal c'| < 5 := by decide
      exact this c
    | cInt c e₀ =>
      dsimp [snarkFiveFlow]
      have : ∀ (c' : Fin 3) (e' : Fin 11), cFiveVal c' e' ≠ 0 ∧ |cFiveVal c' e'| < 5 := by decide
      exact this c e₀
    | bInt c _ e₀ =>
      dsimp [snarkFiveFlow]
      have : ∀ (c' : Fin 3) (e' : Fin 10), xFiveVal c' e' ≠ 0 ∧ |xFiveVal c' e'| < 5 := by decide
      exact this c e₀
    | wire c _ t =>
      dsimp [snarkFiveFlow]
      have : ∀ (c' : Fin 3) (t' : Fin 2), wFiveVal c' t' ≠ 0 ∧ |wFiveVal c' t'| < 5 := by decide
      exact this c t

/-- Every `flowSnark b` (`b : ℕ`) is bridgeless. -/
theorem flowSnark_isBridgeless (b : ℕ) : IsBridgeless (flowSnark b) := by
  rcases flowSnark_hasNowhereZeroIntFlow_five b with ⟨f, hcirc, hnz⟩
  exact isBridgeless_of_hasNowhereZeroGroupFlow ⟨f, hcirc, fun e => (hnz e).1⟩

/-! ### Explicit Klein-Four Flow Witnessing `r_f(flowSnark b) ≤ 3` and `ω'(flowSnark b) ≤ 4` -/

private def xKleinVal : Fin 10 → ZMod 2 × ZMod 2
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 1)
  | 5 => (1, 1) | 6 => (1, 1) | 7 => (1, 0) | 8 => (0, 1) | 9 => (1, 0)

private def cKleinVal : Fin 11 → ZMod 2 × ZMod 2
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (0, 1) | 3 => (1, 0) | 4 => (1, 1) | 5 => (1, 1)
  | 6 => (1, 1) | 7 => (1, 1) | 8 => (1, 0) | 9 => (0, 1) | 10 => (1, 0)

/-- Explicit `(ZMod 2 × ZMod 2)`-circulation on `flowSnark b` vanishing exclusively on the three
hub spokes `{spoke 0, spoke 1, spoke 2}`. -/
def snarkKleinFlow (b : ℕ) : SnarkE b → ZMod 2 × ZMod 2
  | .spoke _ => (0, 0)
  | .cInt _ e => cKleinVal e
  | .bInt _ _ e => xKleinVal e
  | .wire _ _ _ => (0, 1)

lemma snarkKleinFlow_isCirculation (b : ℕ) :
    IsCirculation (flowSnark b) (snarkKleinFlow b) := by
  intro w
  rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
  cases w with
  | hub =>
    have h01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by
      simp
    have h12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
    simp only [snarkInEdges, snarkOutEdges, Finset.sum_empty,
      Finset.sum_insert h01, Finset.sum_pair h12, snarkKleinFlow]
    decide
  | corner c v =>
    fin_cases v <;>
      simp [snarkInEdges, snarkOutEdges, snarkKleinFlow, cKleinVal] <;> decide
  | block c i v =>
    fin_cases v <;>
      simp [snarkInEdges, snarkOutEdges, snarkKleinFlow, xKleinVal] <;> decide

lemma zeroEdges_snarkKleinFlow (b : ℕ) :
    zeroEdges (snarkKleinFlow b) = {.spoke 0, .spoke 1, .spoke 2} := by
  ext e
  simp only [zeroEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c => fin_cases c <;> simp [snarkKleinFlow]
  | cInt c e₀ =>
    simp only [reduceCtorEq, or_self, iff_false, snarkKleinFlow]
    have : ∀ e' : Fin 11, cKleinVal e' ≠ 0 := by decide
    exact this e₀
  | bInt c i e₀ =>
    simp only [reduceCtorEq, or_self, iff_false, snarkKleinFlow]
    have : ∀ e' : Fin 10, xKleinVal e' ≠ 0 := by decide
    exact this e₀
  | wire c j t =>
    simp [snarkKleinFlow]

/-- Every `flowSnark b` (`b : ℕ`) has flow resistance at most `3`. -/
theorem flowSnark_flowResistance_le_three (b : ℕ) :
    flowResistance (flowSnark b) ≤ 3 := by
  rw [flowResistance_le_iff, hasFlowResistanceLe_iff_kleinFourZerosLe]
  refine ⟨snarkKleinFlow b, snarkKleinFlow_isCirculation b, ?_⟩
  rw [zeroEdges_snarkKleinFlow b]
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-- Every `flowSnark b` (`b : ℕ`) has weak oddness at most `4` (`ω'(flowSnark b) ≤ 4`). -/
theorem flowSnark_weakOddness_le_four (b : ℕ) :
    weakOddness (flowSnark b) ≤ 4 := by
  apply weakOddness_le_of_hasWeakOddnessLe
  let G := flowSnark b
  let φ := snarkKleinFlow b
  have hcubic := flowSnark_isLooplessCubic b
  have hφ := snarkKleinFlow_isCirculation b
  let a : ZMod 2 × ZMod 2 := (1, 0)
  let bcol : ZMod 2 × ZMod 2 := (0, 1)
  have ha : a ≠ 0 := by decide
  have hbcol : bcol ≠ 0 := by decide
  have hab : a ≠ bcol := by decide
  let F := kempeEdges φ a bcol
  let F₁ := colorEdges φ a
  let D := edgeEndpoints G (zeroEdges φ)
  have hEven : IsEvenFactor G F := isEvenFactor_kempeEdges hcubic hφ ha hbcol hab
  have hsub : F₁ ⊆ F := by
    intro e he
    simp only [F₁, F, colorEdges, kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact Or.inl he
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ D).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
      intro w hw
      have hwD : w ∉ D := fun hd =>
        Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hd⟩)
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ ha hwD
    exact not_odd_card_compOf_of_unit_submatching G F F₁
      (fun e _ => hcubic.1 e) hsub hdeg1 hodd
  have hD_sub : D ⊆ ({.hub, .corner 0 8, .corner 1 8, .corner 2 8} : Finset (SnarkV b)) := by
    intro w hw
    simp only [D, φ, zeroEdges_snarkKleinFlow, edgeEndpoints, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨e, rfl | rfl | rfl, hsd⟩
    · rcases hsd with rfl | rfl <;> simp [G, flowSnark]
    · rcases hsd with rfl | rfl <;> simp [G, flowSnark]
    · rcases hsd with rfl | rfl <;> simp [G, flowSnark]
  have hD_le4 : D.card ≤ 4 := by
    refine (Finset.card_le_card hD_sub).trans ?_
    have hc3 : ({SnarkV.corner 0 8, .corner 1 8, .corner 2 8} : Finset (SnarkV b)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc3 1)
  exact ⟨F, hEven, (oddComponentCount_le_card_of_hitting G F D hhit).trans hD_le4⟩

/-! ### Gadget Boundary Cuts and Exact Flow Resistance `r_f(flowSnark b) = 3` for `b ≥ 5` -/

/-- The `8` vertices belonging to chain `c`, block `i`. -/
def blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) : Finset (SnarkV b) :=
  Finset.univ.image (SnarkV.block c i)

/-- The `9` vertices belonging to corner `c`. -/
def cornerVerts (b : ℕ) (c : Fin 3) : Finset (SnarkV b) :=
  Finset.univ.image (SnarkV.corner c)

private lemma mem_blockVerts_iff (b : ℕ) (c : Fin 3) (i : Fin b) (w : SnarkV b) :
    w ∈ blockVerts b c i ↔ ∃ v : Fin 8, w = .block c i v := by
  simp [blockVerts, eq_comm]

private lemma mem_cornerVerts_iff (b : ℕ) (c : Fin 3) (w : SnarkV b) :
    w ∈ cornerVerts b c ↔ ∃ v : Fin 9, w = .corner c v := by
  simp [cornerVerts, eq_comm]

lemma inCutEdges_blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) :
    inCutEdges (flowSnark b) (blockVerts b c i) = {.wire c i.castSucc 0, .wire c i.castSucc 1} := by
  ext e
  simp only [inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_blockVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ => simp [flowSnark]
  | bInt c₀ i₀ e₀ =>
    simp only [flowSnark, SnarkV.block.injEq, exists_and_left, exists_eq']
    tauto
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨hsrc, v, hdst⟩
      by_cases hlt : (j₀ : ℕ) < b
      · simp only [hlt, ↓reduceDIte, SnarkV.block.injEq] at hdst
        rcases hdst with ⟨rfl, hij, _⟩
        have hj : j₀ = i.castSucc := by apply Fin.ext; simpa using congrArg Fin.val hij
        subst hj
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [hlt] at hdst
    · have hsrc_not : ∀ t : Fin 2, ¬∃ v : Fin 8, wireSrc b c i.castSucc t = .block c i v := by
        intro t
        dsimp [wireSrc]
        split_ifs with hz
        · simp
        · simp only [SnarkV.block.injEq, true_and, not_exists]
          intro v h
          have hv := congrArg Fin.val h.1
          dsimp at hv hz; omega
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_not 0, xLeftTerm 0, by simp [i.isLt]⟩
      · exact ⟨hsrc_not 1, xLeftTerm 1, by simp [i.isLt]⟩

lemma outCutEdges_blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) :
    outCutEdges (flowSnark b) (blockVerts b c i) = {.wire c i.succ 0, .wire c i.succ 1} := by
  ext e
  simp only [outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_blockVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ => simp [flowSnark]
  | bInt c₀ i₀ e₀ =>
    simp only [flowSnark, SnarkV.block.injEq, exists_and_left, exists_eq']
    tauto
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨⟨v, hsrc⟩, hdst⟩
      by_cases hz : (j₀ : ℕ) = 0
      · simp [hz] at hsrc
      · simp only [hz, ↓reduceDIte, SnarkV.block.injEq] at hsrc
        rcases hsrc with ⟨rfl, hij, _⟩
        have hj : j₀ = i.succ := by
          apply Fin.ext
          have hv := congrArg Fin.val hij
          dsimp at hv ⊢; omega
        subst hj
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
    · have hsrc_in : ∀ t : Fin 2, ∃ v : Fin 8, wireSrc b c i.succ t = .block c i v := by
        intro t
        have hnz : ¬((i.succ : ℕ) = 0) := by simp
        refine ⟨xRightTerm t, ?_⟩
        simp only [wireSrc, hnz, ↓reduceDIte, SnarkV.block.injEq, true_and, and_true]
        apply Fin.ext; simp
      have hdst_not : ∀ t : Fin 2, ¬∃ v : Fin 8, wireDst b c i.succ t = .block c i v := by
        intro t
        dsimp [wireDst]
        split_ifs with hlt
        · simp only [SnarkV.block.injEq, true_and, not_exists]
          intro v h
          have hv := congrArg Fin.val h.1
          dsimp at hv; omega
        · simp
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_in 0, hdst_not 0⟩
      · exact ⟨hsrc_in 1, hdst_not 1⟩

lemma inCutEdges_cornerVerts (b : ℕ) (c : Fin 3) :
    inCutEdges (flowSnark b) (cornerVerts b c) =
      {.spoke c, .wire (c - 1) (Fin.last b) 0, .wire (c - 1) (Fin.last b) 1} := by
  ext e
  simp only [inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_cornerVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ =>
    simp [flowSnark, eq_comm]
  | cInt c₀ e₀ =>
    simp only [flowSnark, SnarkV.corner.injEq, exists_and_left, exists_eq']
    tauto
  | bInt c₀ i₀ e₀ => simp [flowSnark]
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨hsrc, v, hdst⟩
      by_cases hlt : (j₀ : ℕ) < b
      · simp [hlt] at hdst
      · simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, fin3_add_one_eq_iff] at hdst
        have hj : j₀ = Fin.last b := by apply Fin.ext; dsimp [Fin.last]; omega
        rcases hdst with ⟨rfl, _⟩
        subst hj
        fin_cases t₀
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · have hsrc_not : ∀ t : Fin 2, ¬∃ v : Fin 9, wireSrc b (c - 1) (Fin.last b) t = .corner c v := by
        intro t
        dsimp [wireSrc]
        split_ifs with hz
        · simp only [SnarkV.corner.injEq, not_exists]
          intro v h
          have hc_ne : ∀ c' : Fin 3, c' - 1 ≠ c' := by decide
          exact hc_ne c h.1
        · simp
      have hdst_in : ∀ t : Fin 2, ∃ v : Fin 9, wireDst b (c - 1) (Fin.last b) t = .corner c v := by
        intro t
        have hc_add : ∀ c' : Fin 3, (c' - 1) + 1 = c' := by decide
        exact ⟨cLeftTerm t, by simp [wireDst, hc_add c]⟩
      rintro (h | h | h)
      · cases h
      · rcases SnarkE.wire.inj h with ⟨rfl, rfl, rfl⟩
        exact ⟨hsrc_not 0, hdst_in 0⟩
      · rcases SnarkE.wire.inj h with ⟨rfl, rfl, rfl⟩
        exact ⟨hsrc_not 1, hdst_in 1⟩

lemma outCutEdges_cornerVerts (b : ℕ) (c : Fin 3) :
    outCutEdges (flowSnark b) (cornerVerts b c) = {.wire c 0 0, .wire c 0 1} := by
  ext e
  simp only [outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_cornerVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ =>
    simp only [flowSnark, SnarkV.corner.injEq, exists_and_left, exists_eq']
    tauto
  | bInt c₀ i₀ e₀ => simp [flowSnark]
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨⟨v, hsrc⟩, hdst⟩
      by_cases hz : (j₀ : ℕ) = 0
      · simp only [hz, ↓reduceDIte, SnarkV.corner.injEq] at hsrc
        have hj0 : j₀ = 0 := Fin.ext hz
        rcases hsrc with ⟨rfl, _⟩
        subst hj0
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [hz] at hsrc
    · have hsrc_in : ∀ t : Fin 2, ∃ v : Fin 9, wireSrc b c 0 t = .corner c v :=
        fun t => ⟨cRightTerm t, by simp [wireSrc]⟩
      have hdst_not : ∀ t : Fin 2, ¬∃ v : Fin 9, wireDst b c 0 t = .corner c v := by
        intro t
        dsimp [wireDst]
        by_cases hlt : 0 < b
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, not_exists]
          intro v h
          have hc_ne : ∀ c' : Fin 3, c' + 1 ≠ c' := by decide
          exact hc_ne c h.1
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_in 0, hdst_not 0⟩
      · exact ⟨hsrc_in 1, hdst_not 1⟩

private def xKleinValid (wl0 e0 e1 e2 wl1 wr0 : ZMod 2 × ZMod 2) : Bool :=
  (wl0 != 0) && (e0 != 0) && (wl0 + e0 != 0) &&
  (e1 != 0) && (e0 + e1 != 0) &&
  (e2 != 0) && (e1 + e2 != 0) &&
  (wl1 != 0) && (wl1 + e2 != 0) &&
  (wr0 != 0) && ((e0 + e1) + wr0 != 0) &&
  ((wl1 + e2) + ((e0 + e1) + wr0) != 0) &&
  ((wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0)) != 0) &&
  ((e1 + e2) + ((wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0))) != 0)

private lemma xKleinValid_imp_eq :
    ∀ wl0 e0 e1 e2 wl1 wr0 : ZMod 2 × ZMod 2,
      xKleinValid wl0 e0 e1 e2 wl1 wr0 = true → wl0 = wl1 := by decide

/-- `8`-vertex gadget `X` Klein-four propagation lemma: if all `10` internal edges and `4` boundary
wires of `X` carry nonzero `(ZMod 2 × ZMod 2)` flow values satisfying Kirchhoff's law at all `8`
vertices, then the two left boundary wires carry equal values (`wl0 = wl1`). -/
private lemma x_klein_left_wires_eq :
    ∀ wl0 e0 e1 e2 wl1 wr0 : ZMod 2 × ZMod 2,
      wl0 ≠ 0 → e0 ≠ 0 → wl0 + e0 ≠ 0 →
      e1 ≠ 0 → e0 + e1 ≠ 0 →
      e2 ≠ 0 → e1 + e2 ≠ 0 →
      wl1 ≠ 0 → wl1 + e2 ≠ 0 →
      wr0 ≠ 0 → (e0 + e1) + wr0 ≠ 0 →
      (wl1 + e2) + ((e0 + e1) + wr0) ≠ 0 →
      (wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0)) ≠ 0 →
      (e1 + e2) + ((wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0))) ≠ 0 →
      wl0 = wl1 := by
  intro wl0 e0 e1 e2 wl1 wr0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  apply xKleinValid_imp_eq wl0 e0 e1 e2 wl1 wr0
  simp [xKleinValid, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private lemma klein_eq_add_of_eq_add {a x y : ZMod 2 × ZMod 2} (h : a = x + y) : y = a + x := by
  have h0 : ∀ a' x' y' : ZMod 2 × ZMod 2, a' = x' + y' → y' = a' + x' := by decide
  exact h0 a x y h

/-- The `14` edges incident to chain `c`, block `i` (`10` internal + `4` boundary wires). -/
def blockAllEdges (b : ℕ) (c : Fin 3) (i : Fin b) : Finset (SnarkE b) :=
  (Finset.univ.image (SnarkE.bInt c i)) ∪
  {.wire c i.castSucc 0, .wire c i.castSucc 1, .wire c i.succ 0, .wire c i.succ 1}

private lemma disjoint_blockAllEdges {b : ℕ} (c : Fin 3) {i₁ i₂ : Fin b}
    (hgap : (i₁ : ℕ) + 2 ≤ (i₂ : ℕ)) :
    Disjoint (blockAllEdges b c i₁) (blockAllEdges b c i₂) := by
  have hi_ne : i₁ ≠ i₂ := fun h => by subst h; omega
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [blockAllEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at he1 he2
  rcases he1 with ⟨e₀, rfl⟩ | (rfl | rfl | rfl | rfl)
  · rcases he2 with ⟨e₀', h⟩ | (h | h | h | h)
    · exact hi_ne (SnarkE.bInt.inj h).2.1.symm
    all_goals cases h
  all_goals
    rcases he2 with ⟨_, h⟩ | (h | h | h | h)
    · cases h
    all_goals
      have hj := congrArg Fin.val (SnarkE.wire.inj h).2.1
      dsimp at hj; omega

private lemma wireSum_eq_of_isCirculation {b : ℕ}
    {φ : SnarkE b → ZMod 2 × ZMod 2} (hφ : IsCirculation (flowSnark b) φ)
    (c : Fin 3) (j : Fin (b + 1)) :
    φ (.wire c j 0) + φ (.wire c j 1) = φ (.wire c 0 0) + φ (.wire c 0 1) := by
  have hstep : ∀ (n : ℕ) (hn : n < b + 1),
      φ (.wire c ⟨n, hn⟩ 0) + φ (.wire c ⟨n, hn⟩ 1) = φ (.wire c 0 0) + φ (.wire c 0 1) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hmb : m < b := by omega
      let i : Fin b := ⟨m, hmb⟩
      have hcut := circulation_cut_eq hφ (blockVerts b c i)
      rw [inCutEdges_blockVerts, outCutEdges_blockVerts] at hcut
      have hne_in : (SnarkE.wire c i.castSucc 0 : SnarkE b) ≠ .wire c i.castSucc 1 := by simp
      have hne_out : (SnarkE.wire c i.succ 0 : SnarkE b) ≠ .wire c i.succ 1 := by simp
      rw [Finset.sum_pair hne_in, Finset.sum_pair hne_out] at hcut
      have hsucc : i.succ = ⟨m + 1, hm⟩ := rfl
      have hcast : i.castSucc = ⟨m, by omega⟩ := rfl
      rw [← hsucc, ← hcut, hcast]
      exact ih (by omega)
  exact hstep j.val j.isLt

private lemma wireSum_zero_of_disjoint_block {b : ℕ}
    {φ : SnarkE b → ZMod 2 × ZMod 2} (hφ : IsCirculation (flowSnark b) φ)
    (c : Fin 3) (i : Fin b)
    (hdisj : Disjoint (blockAllEdges b c i) (zeroEdges φ)) :
    φ (.wire c 0 0) + φ (.wire c 0 1) = 0 := by
  have hnz : ∀ e ∈ blockAllEdges b c i, φ e ≠ 0 := by
    intro e he h0
    exact Finset.disjoint_left.mp hdisj he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩)
  have hbi : ∀ e₀ : Fin 10, φ (.bInt c i e₀) ≠ 0 :=
    fun e₀ => hnz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e₀)))
  have hwl0 : φ (.wire c i.castSucc 0) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hwl1 : φ (.wire c i.castSucc 1) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hwr0 : φ (.wire c i.succ 0) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hwr1 : φ (.wire c i.succ 1) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hkv : ∀ v : Fin 8,
      ∑ e ∈ snarkInEdges b (.block c i v), φ e = ∑ e ∈ snarkOutEdges b (.block c i v), φ e := by
    intro v
    have h := hφ (.block c i v)
    rwa [filter_dst_flowSnark_eq, filter_src_flowSnark_eq] at h
  have hv0 : φ (.wire c i.castSucc 0) = φ (.bInt c i 0) + φ (.bInt c i 3) := by
    have h := hkv ⟨0, by omega⟩
    have hne : (SnarkE.bInt c i 0 : SnarkE b) ≠ .bInt c i 3 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv1 : φ (.bInt c i 0) = φ (.bInt c i 1) + φ (.bInt c i 4) := by
    have h := hkv ⟨1, by omega⟩
    have hne : (SnarkE.bInt c i 1 : SnarkE b) ≠ .bInt c i 4 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv2 : φ (.bInt c i 1) = φ (.bInt c i 2) + φ (.bInt c i 5) := by
    have h := hkv ⟨2, by omega⟩
    have hne : (SnarkE.bInt c i 2 : SnarkE b) ≠ .bInt c i 5 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv3 : φ (.bInt c i 2) + φ (.wire c i.castSucc 1) = φ (.bInt c i 6) := by
    have h := hkv ⟨3, by omega⟩
    have hne : (SnarkE.bInt c i 2 : SnarkE b) ≠ .wire c i.castSucc 1 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv4 : φ (.bInt c i 3) + φ (.bInt c i 8) = φ (.bInt c i 9) := by
    have h := hkv ⟨4, by omega⟩
    have hne : (SnarkE.bInt c i 3 : SnarkE b) ≠ .bInt c i 8 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv5 : φ (.bInt c i 4) = φ (.bInt c i 7) + φ (.wire c i.succ 0) := by
    have h := hkv ⟨5, by omega⟩
    have hne : (SnarkE.bInt c i 7 : SnarkE b) ≠ .wire c i.succ 0 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv6 : φ (.bInt c i 5) + φ (.bInt c i 9) = φ (.wire c i.succ 1) := by
    have h := hkv ⟨6, by omega⟩
    have hne : (SnarkE.bInt c i 5 : SnarkE b) ≠ .bInt c i 9 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv7 : φ (.bInt c i 6) + φ (.bInt c i 7) = φ (.bInt c i 8) := by
    have h := hkv ⟨7, by omega⟩
    have hne : (SnarkE.bInt c i 6 : SnarkE b) ≠ .bInt c i 7 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have he3 : φ (.bInt c i 3) = φ (.wire c i.castSucc 0) + φ (.bInt c i 0) :=
    klein_eq_add_of_eq_add hv0
  have he4 : φ (.bInt c i 4) = φ (.bInt c i 0) + φ (.bInt c i 1) :=
    klein_eq_add_of_eq_add hv1
  have he5 : φ (.bInt c i 5) = φ (.bInt c i 1) + φ (.bInt c i 2) :=
    klein_eq_add_of_eq_add hv2
  have he6 : φ (.bInt c i 6) = φ (.wire c i.castSucc 1) + φ (.bInt c i 2) := by
    rw [← hv3, add_comm]
  have he7 : φ (.bInt c i 7) = (φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0) := by
    have h7'' : φ (.bInt c i 7) = φ (.bInt c i 4) + φ (.wire c i.succ 0) := by
      have : φ (.bInt c i 4) = φ (.wire c i.succ 0) + φ (.bInt c i 7) := by
        rw [hv5, add_comm]
      exact klein_eq_add_of_eq_add this
    rwa [he4] at h7''
  have he8 : φ (.bInt c i 8) =
      (φ (.wire c i.castSucc 1) + φ (.bInt c i 2)) +
      ((φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0)) := by
    rw [← hv7, he6, he7]
  have he9 : φ (.bInt c i 9) =
      (φ (.wire c i.castSucc 0) + φ (.bInt c i 0)) +
      ((φ (.wire c i.castSucc 1) + φ (.bInt c i 2)) +
       ((φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0))) := by
    rw [← hv4, he3, he8]
  have hwr1_eq : φ (.wire c i.succ 1) =
      (φ (.bInt c i 1) + φ (.bInt c i 2)) +
      ((φ (.wire c i.castSucc 0) + φ (.bInt c i 0)) +
       ((φ (.wire c i.castSucc 1) + φ (.bInt c i 2)) +
        ((φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0)))) := by
    rw [← hv6, he5, he9]
  have heq_wl : φ (.wire c i.castSucc 0) = φ (.wire c i.castSucc 1) :=
    x_klein_left_wires_eq
      (φ (.wire c i.castSucc 0)) (φ (.bInt c i 0)) (φ (.bInt c i 1)) (φ (.bInt c i 2))
      (φ (.wire c i.castSucc 1)) (φ (.wire c i.succ 0))
      hwl0 (hbi 0) (by have h := hbi 3; rwa [he3] at h)
      (hbi 1) (by have h := hbi 4; rwa [he4] at h)
      (hbi 2) (by have h := hbi 5; rwa [he5] at h)
      hwl1 (by have h := hbi 6; rwa [he6] at h)
      hwr0 (by have h := hbi 7; rwa [he7] at h)
      (by have h := hbi 8; rwa [he8] at h)
      (by have h := hbi 9; rwa [he9] at h)
      (by rwa [hwr1_eq] at hwr1)
  have hsum_i : φ (.wire c i.castSucc 0) + φ (.wire c i.castSucc 1) = 0 := by
    rw [heq_wl]
    have : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
    exact this _
  rw [← wireSum_eq_of_isCirculation hφ c i.castSucc]
  exact hsum_i

/-- **Exact Flow Resistance `r_f(flowSnark b) = 3` for `b ≥ 5`**:
for every `b ≥ 5`, `flowSnark b` has exact flow resistance `3`. -/
theorem flowSnark_flowResistance_eq_three {b : ℕ} (hb : 5 ≤ b) :
    flowResistance (flowSnark b) = 3 := by
  apply le_antisymm (flowSnark_flowResistance_le_three b)
  by_contra hlt3
  have hle2 : flowResistance (flowSnark b) ≤ 2 := by omega
  rw [flowResistance_le_iff, hasFlowResistanceLe_iff_kleinFourZerosLe] at hle2
  rcases hle2 with ⟨φ, hφ, hcard⟩
  have hchain_zero : ∀ c : Fin 3, φ (.wire c 0 0) + φ (.wire c 0 1) = 0 := by
    intro c
    let i0 : Fin b := ⟨0, by omega⟩
    let i2 : Fin b := ⟨2, by omega⟩
    let i4 : Fin b := ⟨4, by omega⟩
    by_cases hd0 : Disjoint (blockAllEdges b c i0) (zeroEdges φ)
    · exact wireSum_zero_of_disjoint_block hφ c i0 hd0
    · by_cases hd2 : Disjoint (blockAllEdges b c i2) (zeroEdges φ)
      · exact wireSum_zero_of_disjoint_block hφ c i2 hd2
      · by_cases hd4 : Disjoint (blockAllEdges b c i4) (zeroEdges φ)
        · exact wireSum_zero_of_disjoint_block hφ c i4 hd4
        · exfalso
          rw [Finset.not_disjoint_iff] at hd0 hd2 hd4
          rcases hd0 with ⟨e0, he0_B, he0_Z⟩
          rcases hd2 with ⟨e2, he2_B, he2_Z⟩
          rcases hd4 with ⟨e4, he4_B, he4_Z⟩
          have h02 : e0 ≠ e2 := fun h =>
            Finset.disjoint_left.mp (disjoint_blockAllEdges c (i₁ := i0) (i₂ := i2) (by dsimp [i0, i2]; omega))
              he0_B (h ▸ he2_B)
          have h04 : e0 ≠ e4 := fun h =>
            Finset.disjoint_left.mp (disjoint_blockAllEdges c (i₁ := i0) (i₂ := i4) (by dsimp [i0, i4]; omega))
              he0_B (h ▸ he4_B)
          have h24 : e2 ≠ e4 := fun h =>
            Finset.disjoint_left.mp (disjoint_blockAllEdges c (i₁ := i2) (i₂ := i4) (by dsimp [i2, i4]; omega))
              he2_B (h ▸ he4_B)
          have hsub : ({e0, e2, e4} : Finset (SnarkE b)) ⊆ zeroEdges φ := by
            intro e he
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          have h3 : 3 ≤ (zeroEdges φ).card := by
            have hle := Finset.card_le_card hsub
            have hne1 : e0 ∉ ({e2, e4} : Finset (SnarkE b)) := by simp [h02, h04]
            rw [Finset.card_insert_of_notMem hne1, Finset.card_pair h24] at hle
            omega
          omega
  have hspoke_zero : ∀ c : Fin 3, φ (.spoke c) = 0 := by
    intro c
    have hcut := circulation_cut_eq hφ (cornerVerts b c)
    rw [inCutEdges_cornerVerts, outCutEdges_cornerVerts] at hcut
    have h1 : (SnarkE.spoke c : SnarkE b) ∉
        ({.wire (c - 1) (Fin.last b) 0, .wire (c - 1) (Fin.last b) 1} : Finset (SnarkE b)) := by
      simp
    have h2 : (SnarkE.wire (c - 1) (Fin.last b) 0 : SnarkE b) ≠ .wire (c - 1) (Fin.last b) 1 := by
      simp
    have h3 : (SnarkE.wire c 0 0 : SnarkE b) ≠ .wire c 0 1 := by simp
    rw [Finset.sum_insert h1, Finset.sum_pair h2, Finset.sum_pair h3,
        wireSum_eq_of_isCirculation hφ (c - 1) (Fin.last b),
        hchain_zero (c - 1), hchain_zero c, add_zero] at hcut
    exact hcut
  have hspokes_sub : ({.spoke 0, .spoke 1, .spoke 2} : Finset (SnarkE b)) ⊆ zeroEdges φ := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
    rw [zeroEdges, Finset.mem_filter]
    rcases he with rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, hspoke_zero 0⟩
    · exact ⟨Finset.mem_univ _, hspoke_zero 1⟩
    · exact ⟨Finset.mem_univ _, hspoke_zero 2⟩
  have h3 : 3 ≤ (zeroEdges φ).card := by
    have hle := Finset.card_le_card hspokes_sub
    have hne1 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by
      simp
    have hne2 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
    rw [Finset.card_insert_of_notMem hne1, Finset.card_pair hne2] at hle
    omega
  omega

/-! ### Explicit `1`-Factor / `2`-Factor Existence and `ZMod 2` Cut-Parity Propagation -/

private def inSnarkM0 {b : ℕ} : SnarkE b → Bool
  | .spoke c => decide (c = 0)
  | .cInt c e =>
    if c = 0 then decide (e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7)
    else if c = 1 then decide (e = 1 ∨ e = 4 ∨ e = 6 ∨ e = 7)
    else decide (e = 2 ∨ e = 5 ∨ e = 7 ∨ e = 10)
  | .bInt c _ e =>
    if c = 1 then decide (e = 1 ∨ e = 6 ∨ e = 9)
    else decide (e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6)
  | .wire c _ t => decide (c = 1 ∧ t = 0)

lemma flowSnark_exists_isTwoFactor (b : ℕ) : ∃ F : Finset (SnarkE b), IsTwoFactor (flowSnark b) F := by
  let M₀ : Finset (SnarkE b) := Finset.univ.filter (fun e => inSnarkM0 e = true)
  have hM₀ : IsOneFactor (flowSnark b) M₀ := by
    intro w
    have hfilt :
        incidentEdges (flowSnark b) w ∩ M₀ =
        (snarkInEdges b w ∪ snarkOutEdges b w).filter (fun e => inSnarkM0 e = true) := by
      rw [incidentEdges_flowSnark_eq]; ext e; simp [M₀]
    rw [hfilt]
    cases w with
    | hub =>
      simp [snarkInEdges, snarkOutEdges, Finset.filter_insert, Finset.filter_singleton, inSnarkM0]
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, Finset.insert_union,
          Finset.filter_insert, Finset.filter_singleton, inSnarkM0,
          fin3_neg_one, fin3_sub_2]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, Finset.insert_union,
          Finset.filter_insert, Finset.filter_singleton, inSnarkM0]
  exact ⟨Finset.univ \ M₀, isTwoFactor_compl_of_isOneFactor (flowSnark_isLooplessCubic b) hM₀⟩

private lemma cutEdges_inter_card_zmod2_zero_of_isTwoFactor {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F) (R : Finset (SnarkV b)) :
    (((cutEdges (flowSnark b) R ∩ F).card : ℕ) : ZMod 2) = 0 := by
  let G := flowSnark b
  have hloop := flowSnark_loopless b
  have hsum_zero : ∑ w ∈ R, (((incidentEdges G w ∩ F).card : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [hF w]; decide
  have hrew :
      ∀ w ∈ R,
        (((incidentEdges G w ∩ F).card : ℕ) : ZMod 2) =
        ∑ e ∈ F, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0) := by
    intro w _
    have hc :
        (incidentEdges G w ∩ F).card =
        (F.filter (fun e => G.dst e = w ∨ G.src e = w)).card := by
      congr 1; ext e; simp [incidentEdges, and_comm]
    rw [hc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.dst e = w ∨ G.src e = w <;> simp [h]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm] at hsum_zero
  have hedge :
      ∀ e ∈ F,
        (∑ w ∈ R, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0)) =
        (if e ∈ cutEdges G R then (1 : ZMod 2) else 0) := by
    intro e _
    have hne_ep : G.src e ≠ G.dst e := hloop e
    rw [← Finset.sum_filter]
    by_cases hs : G.src e ∈ R <;> by_cases hd : G.dst e ∈ R
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e, G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩; exact Or.inr rfl; exact Or.inl rfl
        · rintro (rfl | rfl); exact ⟨hs, Or.inr rfl⟩; exact ⟨hd, Or.inl rfl⟩
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_pair hne_ep]; simp only [hnc, ↓reduceIte]; decide
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; exact False.elim (hd hw); rfl
        · rintro rfl; exact ⟨hs, Or.inr rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; rfl; exact False.elim (hs hw)
        · rintro rfl; exact ⟨hd, Or.inl rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hw, rfl | rfl⟩; exact hd hw; exact hs hw
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_empty]; simp [hnc]
  rw [Finset.sum_congr rfl hedge, ← Finset.sum_filter] at hsum_zero
  have hfilt_eq : F.filter (fun e => e ∈ cutEdges G R) = cutEdges G R ∩ F := by
    ext e; simp [and_comm]
  rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_zero
  exact hsum_zero

private def wireCount {b : ℕ} (F : Finset (SnarkE b)) (c : Fin 3) (j : Fin (b + 1)) : ℕ :=
  (if SnarkE.wire c j 0 ∈ F then 1 else 0) + (if SnarkE.wire c j 1 ∈ F then 1 else 0)

private lemma wireCount_zmod2_const {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F)
    (c : Fin 3) (j : Fin (b + 1)) :
    ((wireCount F c j : ℕ) : ZMod 2) = ((wireCount F c 0 : ℕ) : ZMod 2) := by
  have hstep : ∀ (n : ℕ) (hn : n < b + 1),
      ((wireCount F c ⟨n, hn⟩ : ℕ) : ZMod 2) = ((wireCount F c 0 : ℕ) : ZMod 2) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hmb : m < b := by omega
      let i : Fin b := ⟨m, hmb⟩
      have hpar := cutEdges_inter_card_zmod2_zero_of_isTwoFactor hF (blockVerts b c i)
      have hcut_eq :
          cutEdges (flowSnark b) (blockVerts b c i) ∩ F =
          ({.wire c i.castSucc 0, .wire c i.castSucc 1, .wire c i.succ 0, .wire c i.succ 1} :
            Finset (SnarkE b)).filter (fun e => e ∈ F) := by
        rw [cutEdges, inCutEdges_blockVerts, outCutEdges_blockVerts]
        ext e; simp; tauto
      have hcs_ne_su : i.castSucc ≠ i.succ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have h1 : (SnarkE.wire c i.castSucc 0 : SnarkE b) ∉
          ({.wire c i.castSucc 1, .wire c i.succ 0, .wire c i.succ 1} : Finset (SnarkE b)) := by
        simp [hcs_ne_su]
      have h2 : (SnarkE.wire c i.castSucc 1 : SnarkE b) ∉
          ({.wire c i.succ 0, .wire c i.succ 1} : Finset (SnarkE b)) := by
        simp [hcs_ne_su]
      have h3 : (SnarkE.wire c i.succ 0 : SnarkE b) ≠ .wire c i.succ 1 := by simp
      rw [hcut_eq, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2,
          Finset.sum_pair h3] at hpar
      have hcard_sum :
          (if SnarkE.wire c i.castSucc 0 ∈ F then 1 else 0) +
          ((if SnarkE.wire c i.castSucc 1 ∈ F then 1 else 0) +
           ((if SnarkE.wire c i.succ 0 ∈ F then 1 else 0) +
            (if SnarkE.wire c i.succ 1 ∈ F then 1 else 0))) =
          wireCount F c i.castSucc + wireCount F c i.succ := by
        dsimp [wireCount]; omega
      rw [hcard_sum, Nat.cast_add] at hpar
      have heq_z2 : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
      have hsucc : i.succ = ⟨m + 1, hm⟩ := rfl
      have hcast : i.castSucc = ⟨m, by omega⟩ := rfl
      rw [← hsucc, heq_z2 _ _ hpar, hcast]
      exact ih (by omega)
  exact hstep j.val j.isLt

private lemma exists_chain_with_unit_wires {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F) :
    ∃ c : Fin 3, ∀ j : Fin (b + 1), wireCount F c j = 1 := by
  have hhub := hF .hub
  have hhub_eq :
      incidentEdges (flowSnark b) .hub ∩ F =
      ({.spoke 0, .spoke 1, .spoke 2} : Finset (SnarkE b)).filter (fun e => e ∈ F) := by
    rw [incidentEdges_flowSnark_eq]
    ext e; simp [snarkInEdges, snarkOutEdges]
  have hs01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by simp
  have hs12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
  rw [hhub_eq, Finset.card_filter, Finset.sum_insert hs01, Finset.sum_pair hs12] at hhub
  have hex_spoke : ∃ c₀ : Fin 3, SnarkE.spoke c₀ ∈ F := by
    by_cases h0 : SnarkE.spoke 0 ∈ F
    · exact ⟨0, h0⟩
    · by_cases h1 : SnarkE.spoke 1 ∈ F
      · exact ⟨1, h1⟩
      · by_cases h2 : SnarkE.spoke 2 ∈ F
        · exact ⟨2, h2⟩
        · exfalso; simp [h0, h1, h2] at hhub
  rcases hex_spoke with ⟨c₀, hsp₀⟩
  have hpar := cutEdges_inter_card_zmod2_zero_of_isTwoFactor hF (cornerVerts b c₀)
  have hcut_eq :
      cutEdges (flowSnark b) (cornerVerts b c₀) ∩ F =
      ({.spoke c₀, .wire (c₀ - 1) (Fin.last b) 0, .wire (c₀ - 1) (Fin.last b) 1,
        .wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)).filter (fun e => e ∈ F) := by
    rw [cutEdges, inCutEdges_cornerVerts, outCutEdges_cornerVerts]
    ext e; simp; tauto
  have hc_ne : c₀ - 1 ≠ c₀ := by
    have : ∀ c' : Fin 3, c' - 1 ≠ c' := by decide
    exact this c₀
  have h1 : (SnarkE.spoke c₀ : SnarkE b) ∉
      ({.wire (c₀ - 1) (Fin.last b) 0, .wire (c₀ - 1) (Fin.last b) 1,
        .wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)) := by simp
  have h2 : (SnarkE.wire (c₀ - 1) (Fin.last b) 0 : SnarkE b) ∉
      ({.wire (c₀ - 1) (Fin.last b) 1, .wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)) := by
    simp [hc_ne]
  have h3 : (SnarkE.wire (c₀ - 1) (Fin.last b) 1 : SnarkE b) ∉
      ({.wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)) := by simp [hc_ne]
  have h4 : (SnarkE.wire c₀ 0 0 : SnarkE b) ≠ .wire c₀ 0 1 := by simp
  rw [hcut_eq, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_pair h4] at hpar
  have hsum_eq :
      (if SnarkE.spoke c₀ ∈ F then 1 else 0) +
      ((if SnarkE.wire (c₀ - 1) (Fin.last b) 0 ∈ F then 1 else 0) +
       ((if SnarkE.wire (c₀ - 1) (Fin.last b) 1 ∈ F then 1 else 0) +
        ((if SnarkE.wire c₀ 0 0 ∈ F then 1 else 0) +
         (if SnarkE.wire c₀ 0 1 ∈ F then 1 else 0)))) =
      1 + wireCount F (c₀ - 1) (Fin.last b) + wireCount F c₀ 0 := by
    simp only [hsp₀, ↓reduceIte, wireCount]; omega
  rw [hsum_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      wireCount_zmod2_const hF (c₀ - 1) (Fin.last b)] at hpar
  have hor_z2 : ∀ x y : ZMod 2, 1 + x + y = 0 → (x = 1 ∨ y = 1) := by decide
  have hw_eq_one : ∀ {c : Fin 3} {j : Fin (b + 1)},
      ((wireCount F c j : ℕ) : ZMod 2) = 1 → wireCount F c j = 1 := by
    intro c j hz1
    have hle : wireCount F c j ≤ 2 := by
      dsimp [wireCount]
      by_cases a : SnarkE.wire c j 0 ∈ F <;> by_cases d : SnarkE.wire c j 1 ∈ F <;> simp [a, d]
    have hcases : wireCount F c j = 0 ∨ wireCount F c j = 1 ∨ wireCount F c j = 2 := by omega
    rcases hcases with h0 | h1' | h2'
    · rw [h0] at hz1; exfalso; exact zero_ne_one hz1
    · exact h1'
    · rw [h2'] at hz1; exfalso; revert hz1; decide
  rcases hor_z2 _ _ hpar with hc_prev | hc_cur
  · refine ⟨c₀ - 1, fun j => hw_eq_one ?_⟩
    rw [wireCount_zmod2_const hF (c₀ - 1) j]
    exact hc_prev
  · refine ⟨c₀, fun j => hw_eq_one ?_⟩
    rw [wireCount_zmod2_const hF c₀ j]
    exact hc_cur

/-! ### Local `5`-Cycle Trap on `X` and `b ≤ oddness (flowSnark b)` -/

private def b2n (x : Bool) : ℕ := if x then 1 else 0

private lemma x_twoFactor_classify
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 wl0 wl1 wr0 wr1 : Bool)
    (hwl : b2n wl0 + b2n wl1 = 1)
    (hv0 : b2n wl0 + b2n b0 + b2n b3 = 2)
    (hv1 : b2n b0 + b2n b1 + b2n b4 = 2)
    (hv2 : b2n b1 + b2n b2 + b2n b5 = 2)
    (hv3 : b2n b2 + b2n wl1 + b2n b6 = 2)
    (hv4 : b2n b3 + b2n b8 + b2n b9 = 2)
    (hv5 : b2n b4 + b2n b7 + b2n wr0 = 2)
    (hv6 : b2n b5 + b2n b9 + b2n wr1 = 2)
    (hv7 : b2n b6 + b2n b7 + b2n b8 = 2) :
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (true, false, true, false, true, true, true, false, true, true, true, false, true, false)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (true, true, false, true, false, true, true, true, false, true, false, true, true, false)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (false, true, true, true, true, false, true, true, false, true, true, false, false, true)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (true, false, true, true, true, true, false, true, true, false, false, true, false, true)) := by
  cases wl0 <;> cases wl1 <;> simp [b2n] at hwl
  all_goals
    cases b0 <;> cases b3 <;> simp [b2n] at hv0
    all_goals
      cases b1 <;> cases b4 <;> simp [b2n] at hv1
      all_goals
        cases b2 <;> cases b5 <;> simp [b2n] at hv2
        all_goals
          cases b6 <;> simp [b2n] at hv3
          all_goals
            cases wr0 <;> cases b7 <;> simp [b2n] at hv5
            all_goals
              cases b8 <;> simp [b2n] at hv7
              all_goals
                cases b9 <;> simp [b2n] at hv4
                all_goals
                  cases wr1 <;> simp [b2n] at hv6
                  all_goals
                    simp

private lemma compOf_eq_local_fiveCycle {b : ℕ}
    {F : Finset (SnarkE b)} (c : Fin 3) (i : Fin b)
    (S : Finset (Fin 8)) (v₀ : Fin 8) (hv₀ : v₀ ∈ S)
    (hconn : ∀ v ∈ S,
      Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i v₀) (.block c i v))
    (hint_closed : ∀ e₀ : Fin 10, SnarkE.bInt c i e₀ ∈ F → (xSrc e₀ ∈ S ↔ xDst e₀ ∈ S))
    (hwl0 : (0 : Fin 8) ∈ S → SnarkE.wire c i.castSucc 0 ∉ F)
    (hwl1 : (3 : Fin 8) ∈ S → SnarkE.wire c i.castSucc 1 ∉ F)
    (hwr0 : (5 : Fin 8) ∈ S → SnarkE.wire c i.succ 0 ∉ F)
    (hwr1 : (6 : Fin 8) ∈ S → SnarkE.wire c i.succ 1 ∉ F) :
    compOf (flowSnark b) F (.block c i v₀) = S.image (SnarkV.block c i) := by
  let C₀ := S.image (SnarkV.block c i)
  have hmem_C₀ : ∀ w : SnarkV b, w ∈ C₀ ↔ ∃ v ∈ S, w = .block c i v := by
    intro w; simp [C₀, eq_comm]
  have hedge_closed :
      ∀ e ∈ F, ((flowSnark b).src e ∈ C₀ ↔ (flowSnark b).dst e ∈ C₀) := by
    intro e heF
    rw [hmem_C₀, hmem_C₀]
    cases e with
    | spoke c' => simp [flowSnark]
    | cInt c' e' => simp [flowSnark]
    | bInt c' i' e₀ =>
      by_cases hci : c' = c ∧ i' = i
      · rcases hci with ⟨rfl, rfl⟩
        simp only [flowSnark, SnarkV.block.injEq, true_and]
        have hl : (∃ v ∈ S, xSrc e₀ = v) ↔ xSrc e₀ ∈ S :=
          ⟨fun ⟨v, hv, heq⟩ => heq ▸ hv, fun h => ⟨xSrc e₀, h, rfl⟩⟩
        have hr : (∃ v ∈ S, xDst e₀ = v) ↔ xDst e₀ ∈ S :=
          ⟨fun ⟨v, hv, heq⟩ => heq ▸ hv, fun h => ⟨xDst e₀, h, rfl⟩⟩
        rw [hl, hr]
        exact hint_closed e₀ heF
      · dsimp [flowSnark]
        constructor
        · rintro ⟨v, _, h⟩
          exact False.elim (hci ⟨(SnarkV.block.inj h).1, (SnarkV.block.inj h).2.1⟩)
        · rintro ⟨v, _, h⟩
          exact False.elim (hci ⟨(SnarkV.block.inj h).1, (SnarkV.block.inj h).2.1⟩)
    | wire c' j' t' =>
      have hns : ¬∃ v ∈ S, wireSrc b c' j' t' = .block c i v := by
        rintro ⟨v, hvS, hsrc⟩
        dsimp [wireSrc] at hsrc
        by_cases hz : (j' : ℕ) = 0
        · simp [hz] at hsrc
        · simp only [hz, ↓reduceDIte, SnarkV.block.injEq] at hsrc
          rcases hsrc with ⟨rfl, hij, hv_eq⟩
          have hj : j' = i.succ := by
            apply Fin.ext
            have hv' := congrArg Fin.val hij
            dsimp at hv' ⊢; omega
          subst hj; subst hv_eq
          fin_cases t'
          · exact hwr0 hvS heF
          · exact hwr1 hvS heF
      have hnd : ¬∃ v ∈ S, wireDst b c' j' t' = .block c i v := by
        rintro ⟨v, hvS, hdst⟩
        dsimp [wireDst] at hdst
        by_cases hlt : (j' : ℕ) < b
        · simp only [hlt, ↓reduceDIte, SnarkV.block.injEq] at hdst
          rcases hdst with ⟨rfl, hij, hv_eq⟩
          have hj : j' = i.castSucc := by apply Fin.ext; simpa using congrArg Fin.val hij
          subst hj; subst hv_eq
          fin_cases t'
          · exact hwl0 hvS heF
          · exact hwl1 hvS heF
        · simp [hlt] at hdst
      dsimp [flowSnark]
      exact ⟨fun h => False.elim (hns h), fun h => False.elim (hnd h)⟩
  apply Finset.Subset.antisymm
  · intro w hw
    rw [mem_compOf_iff] at hw
    have hv₀_C₀ : SnarkV.block c i v₀ ∈ C₀ := (hmem_C₀ _).mpr ⟨v₀, hv₀, rfl⟩
    induction hw with
    | refl => exact hv₀_C₀
    | @tail a d _ hadj ih =>
      rcases hadj with ⟨e, heF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hedge_closed e heF).mp ih
      · exact (hedge_closed e heF).mpr ih
  · intro w hw
    rcases (hmem_C₀ w).mp hw with ⟨v, hvS, rfl⟩
    exact (mem_compOf_iff _ _ _ _).mpr (hconn v hvS)

private lemma adj_bInt_fwd {b : ℕ} {F : Finset (SnarkE b)} {c : Fin 3} {i : Fin b}
    {e₀ : Fin 10} (he : SnarkE.bInt c i e₀ ∈ F) :
    Relation.ReflTransGen (AdjIn (flowSnark b) F)
      (.block c i (xSrc e₀)) (.block c i (xDst e₀)) :=
  Relation.ReflTransGen.single ⟨.bInt c i e₀, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma adj_bInt_bwd {b : ℕ} {F : Finset (SnarkE b)} {c : Fin 3} {i : Fin b}
    {e₀ : Fin 10} (he : SnarkE.bInt c i e₀ ∈ F) :
    Relation.ReflTransGen (AdjIn (flowSnark b) F)
      (.block c i (xDst e₀)) (.block c i (xSrc e₀)) :=
  Relation.ReflTransGen.single ⟨.bInt c i e₀, he, Or.inr ⟨rfl, rfl⟩⟩

private lemma card_inter_three {E : Type} [DecidableEq E]
    {e₁ e₂ e₃ : E} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (F : Finset E) :
    (({e₁, e₂, e₃} : Finset E) ∩ F).card =
      b2n (decide (e₁ ∈ F)) + b2n (decide (e₂ ∈ F)) + b2n (decide (e₃ ∈ F)) := by
  have hfilt : ({e₁, e₂, e₃} : Finset E) ∩ F = ({e₁, e₂, e₃} : Finset E).filter (fun e => e ∈ F) := by
    ext e; simp
  have h1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  have h2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
  rw [hfilt, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  dsimp [b2n]
  by_cases m1 : e₁ ∈ F <;> by_cases m2 : e₂ ∈ F <;> by_cases m3 : e₃ ∈ F <;>
    simp [m1, m2, m3]

private lemma exists_odd_comp_in_block {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F)
    (c : Fin 3) (i : Fin b) (hwc : wireCount F c i.castSucc = 1) :
    ∃ v₀ : Fin 8,
      Odd (compOf (flowSnark b) F (.block c i v₀)).card ∧
      compOf (flowSnark b) F (.block c i v₀) ⊆ blockVerts b c i := by
  have hdeg : ∀ (v : Fin 8) (e₁ e₂ e₃ : SnarkE b),
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      snarkInEdges b (.block c i v) ∪ snarkOutEdges b (.block c i v) = {e₁, e₂, e₃} →
      b2n (decide (e₁ ∈ F)) + b2n (decide (e₂ ∈ F)) + b2n (decide (e₃ ∈ F)) = 2 := by
    intro v e₁ e₂ e₃ h12 h13 h23 hset
    have hv := hF (.block c i v)
    rw [incidentEdges_flowSnark_eq, hset, card_inter_three h12 h13 h23 F] at hv
    exact hv
  have hwl :
      b2n (decide (SnarkE.wire c i.castSucc 0 ∈ F)) +
      b2n (decide (SnarkE.wire c i.castSucc 1 ∈ F)) = 1 := by
    dsimp [wireCount] at hwc
    dsimp [b2n]
    by_cases a : SnarkE.wire c i.castSucc 0 ∈ F <;>
    by_cases d : SnarkE.wire c i.castSucc 1 ∈ F <;> simp_all
  have hv0 := hdeg 0 (.wire c i.castSucc 0) (.bInt c i 0) (.bInt c i 3)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv1 := hdeg 1 (.bInt c i 0) (.bInt c i 1) (.bInt c i 4)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv2 := hdeg 2 (.bInt c i 1) (.bInt c i 2) (.bInt c i 5)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv3 :
      b2n (decide (SnarkE.bInt c i 2 ∈ F)) +
      b2n (decide (SnarkE.wire c i.castSucc 1 ∈ F)) +
      b2n (decide (SnarkE.bInt c i 6 ∈ F)) = 2 :=
    hdeg 3 (.bInt c i 2) (.wire c i.castSucc 1) (.bInt c i 6)
      (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hv4 := hdeg 4 (.bInt c i 3) (.bInt c i 8) (.bInt c i 9)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hv5 := hdeg 5 (.bInt c i 4) (.bInt c i 7) (.wire c i.succ 0)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv6 := hdeg 6 (.bInt c i 5) (.bInt c i 9) (.wire c i.succ 1)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hv7 := hdeg 7 (.bInt c i 6) (.bInt c i 7) (.bInt c i 8)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hcls := x_twoFactor_classify
    (decide (SnarkE.bInt c i 0 ∈ F)) (decide (SnarkE.bInt c i 1 ∈ F))
    (decide (SnarkE.bInt c i 2 ∈ F)) (decide (SnarkE.bInt c i 3 ∈ F))
    (decide (SnarkE.bInt c i 4 ∈ F)) (decide (SnarkE.bInt c i 5 ∈ F))
    (decide (SnarkE.bInt c i 6 ∈ F)) (decide (SnarkE.bInt c i 7 ∈ F))
    (decide (SnarkE.bInt c i 8 ∈ F)) (decide (SnarkE.bInt c i 9 ∈ F))
    (decide (SnarkE.wire c i.castSucc 0 ∈ F)) (decide (SnarkE.wire c i.castSucc 1 ∈ F))
    (decide (SnarkE.wire c i.succ 0 ∈ F)) (decide (SnarkE.wire c i.succ 1 ∈ F))
    hwl hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7
  have hinj : Function.Injective (SnarkV.block c i) :=
    fun _ _ h => (SnarkV.block.inj h).2.2
  have hsub_bv : ∀ S : Finset (Fin 8), S.image (SnarkV.block c i) ⊆ blockVerts b c i :=
    fun S => Finset.image_subset_image (Finset.subset_univ S)
  rcases hcls with hm | hm | hm | hm
  · -- Mask 1: `S = {2, 3, 4, 6, 7}`, cycle `2 -(2)-> 3 -(6)-> 7 -(8)-> 4 -(9)-> 6`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨_, hb1, hb2, hb3, _, hb5, hb6, hb7, hb8, _, _, hwl1, _, hwr1⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 2) =
        ({2, 3, 4, 6, 7} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({2, 3, 4, 6, 7} : Finset (Fin 8)) 2 (by decide) ?_ ?_
        (fun h => by simp at h) (fun _ => hwl1)
        (fun h => by simp at h) (fun _ => hwr1)
      · have hp3 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 3) :=
          adj_bInt_fwd (e₀ := 2) hb2
        have hp7 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 7) :=
          hp3.trans (adj_bInt_fwd (e₀ := 6) hb6)
        have hp4 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 4) :=
          hp7.trans (adj_bInt_fwd (e₀ := 8) hb8)
        have hp6 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 6) :=
          adj_bInt_fwd (e₀ := 5) hb5
        intro v; fin_cases v
        · intro hv; simp at hv
        · intro hv; simp at hv
        · intro _; exact .refl
        · intro _; exact hp3
        · intro _; exact hp4
        · intro hv; simp at hv
        · intro _; exact hp6
        · intro _; exact hp7
      · intro e₀; fin_cases e₀
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb1 he₀)
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb3 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb7 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
    refine ⟨2, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _
  · -- Mask 2: `S = {0, 1, 2, 4, 6}`, cycle `0 -(0)-> 1 -(1)-> 2 -(5)-> 6 <-(9)- 4`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨hb0, hb1, hb2, hb3, hb4, hb5, _, _, hb8, _, hwl0, _, _, hwr1⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 0) =
        ({0, 1, 2, 4, 6} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({0, 1, 2, 4, 6} : Finset (Fin 8)) 0 (by decide) ?_ ?_
        (fun _ => hwl0) (fun h => by simp at h)
        (fun h => by simp at h) (fun _ => hwr1)
      · have hp1 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 1) :=
          adj_bInt_fwd (e₀ := 0) hb0
        have hp2 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 2) :=
          hp1.trans (adj_bInt_fwd (e₀ := 1) hb1)
        have hp6 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 6) :=
          hp2.trans (adj_bInt_fwd (e₀ := 5) hb5)
        have hp4 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 4) :=
          adj_bInt_fwd (e₀ := 3) hb3
        intro v; fin_cases v
        · intro _; exact .refl
        · intro _; exact hp1
        · intro _; exact hp2
        · intro hv; simp at hv
        · intro _; exact hp4
        · intro hv; simp at hv
        · intro _; exact hp6
        · intro hv; simp at hv
      · intro e₀; fin_cases e₀
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb2 he₀)
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb4 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb8 he₀)
        · intro _; simp [xSrc, xDst]
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _
  · -- Mask 3: `S = {1, 2, 3, 5, 7}`, cycle `1 -(1)-> 2 -(2)-> 3 -(6)-> 7 <-(7)- 5`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨hb0, hb1, hb2, _, hb4, hb5, hb6, _, hb8, _, _, hwl1, hwr0, _⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 1) =
        ({1, 2, 3, 5, 7} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({1, 2, 3, 5, 7} : Finset (Fin 8)) 1 (by decide) ?_ ?_
        (fun h => by simp at h) (fun _ => hwl1)
        (fun _ => hwr0) (fun h => by simp at h)
      · have hp2 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 2) :=
          adj_bInt_fwd (e₀ := 1) hb1
        have hp3 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 3) :=
          hp2.trans (adj_bInt_fwd (e₀ := 2) hb2)
        have hp7 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 7) :=
          hp3.trans (adj_bInt_fwd (e₀ := 6) hb6)
        have hp5 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 5) :=
          adj_bInt_fwd (e₀ := 4) hb4
        intro v; fin_cases v
        · intro hv; simp at hv
        · intro _; exact .refl
        · intro _; exact hp2
        · intro _; exact hp3
        · intro hv; simp at hv
        · intro _; exact hp5
        · intro hv; simp at hv
        · intro _; exact hp7
      · intro e₀; fin_cases e₀
        · intro he₀; exact False.elim (hb0 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb5 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb8 he₀)
        · intro _; simp [xSrc, xDst]
    refine ⟨1, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _
  · -- Mask 4: `S = {0, 1, 4, 5, 7}`, cycle `0 -(0)-> 1 -(4)-> 5 -(7)-> 7 -(8)-> 4`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨hb0, hb1, _, hb3, hb4, _, hb6, hb7, _, hb9, hwl0, _, hwr0, _⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 0) =
        ({0, 1, 4, 5, 7} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({0, 1, 4, 5, 7} : Finset (Fin 8)) 0 (by decide) ?_ ?_
        (fun _ => hwl0) (fun h => by simp at h)
        (fun _ => hwr0) (fun h => by simp at h)
      · have hp1 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 1) :=
          adj_bInt_fwd (e₀ := 0) hb0
        have hp5 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 5) :=
          hp1.trans (adj_bInt_fwd (e₀ := 4) hb4)
        have hp7 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 7) :=
          hp5.trans (adj_bInt_fwd (e₀ := 7) hb7)
        have hp4 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 4) :=
          adj_bInt_fwd (e₀ := 3) hb3
        intro v; fin_cases v
        · intro _; exact .refl
        · intro _; exact hp1
        · intro hv; simp at hv
        · intro hv; simp at hv
        · intro _; exact hp4
        · intro _; exact hp5
        · intro hv; simp at hv
        · intro _; exact hp7
      · intro e₀; fin_cases e₀
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb1 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb6 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb9 he₀)
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _

/-- **Unbounded Oddness Lower Bound (`b ≤ oddness (flowSnark b)`)**:
every `2`-factor of `flowSnark b` (`b : ℕ`) contains at least `b` odd connected components. -/
theorem flowSnark_oddness_ge (b : ℕ) : b ≤ oddness (flowSnark b) := by
  refine le_oddness_of_forall_isTwoFactor (flowSnark_exists_isTwoFactor b) fun F hF => ?_
  rcases exists_chain_with_unit_wires hF with ⟨c, hwc⟩
  have hex : ∀ i : Fin b,
      ∃ v₀ : Fin 8,
        Odd (compOf (flowSnark b) F (.block c i v₀)).card ∧
        compOf (flowSnark b) F (.block c i v₀) ⊆ blockVerts b c i :=
    fun i => exists_odd_comp_in_block hF c i (hwc i.castSucc)
  let seed : Fin b → SnarkV b := fun i => .block c i (Classical.choose (hex i))
  have hodd : ∀ i : Fin b, Odd (compOf (flowSnark b) F (seed i)).card :=
    fun i => (Classical.choose_spec (hex i)).1
  have hinj : ∀ i₁ i₂ : Fin b,
      compOf (flowSnark b) F (seed i₁) = compOf (flowSnark b) F (seed i₂) → i₁ = i₂ := by
    intro i₁ i₂ heq
    have hm : seed i₁ ∈ compOf (flowSnark b) F (seed i₂) := by
      rw [← heq]; exact mem_compOf_self _ _ _
    have hbv : seed i₁ ∈ blockVerts b c i₂ :=
      (Classical.choose_spec (hex i₂)).2 hm
    rcases (mem_blockVerts_iff b c i₂ (seed i₁)).mp hbv with ⟨v', hv'⟩
    exact (SnarkV.block.inj hv').2.1
  have hle := card_le_oddComponentCount_of_inj (flowSnark b) F seed hodd hinj
  simpa [Fintype.card_fin] using hle

/-- **Flow-Resistance Phase Transition Theorem (`r_f = 3` Allows Arbitrarily Large Oddness)**:
for every target bound `B : ℕ`, there exists an explicit finite loopless, bridgeless cubic graph
`G` admitting a nowhere-zero integer `5`-flow such that `flowResistance G = 3`,
`weakOddness G ≤ 4`, and `B ≤ oddness G`. Combined with `oddness_le_four_of_flowResistance_le_two`
(`r_f(G) ≤ 2 → ω(G) ≤ 4`), `r_f = 2 → 3` is the sharp phase-transition threshold for
Fiol–Mazzuoccolo–Steffen (2018) Problem 5.9. -/
theorem exists_bridgeless_cubic_flowResistance_three_oddness_ge (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E),
      IsLooplessCubic G ∧
      IsBridgeless G ∧
      HasNowhereZeroIntFlow G 5 ∧
      flowResistance G = 3 ∧
      weakOddness G ≤ 4 ∧
      B ≤ oddness G := by
  let b := max B 5
  refine ⟨SnarkV b, SnarkE b, inferInstance, inferInstance, inferInstance, inferInstance,
    flowSnark b,
    flowSnark_isLooplessCubic b,
    flowSnark_isBridgeless b,
    flowSnark_hasNowhereZeroIntFlow_five b,
    flowSnark_flowResistance_eq_three (Nat.le_max_right B 5),
    flowSnark_weakOddness_le_four b,
    (Nat.le_max_left B 5).trans (flowSnark_oddness_ge b)⟩

end TruthMines.TutteFiveFlowConjecture
