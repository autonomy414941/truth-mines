import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs

/-!
# Gadget Architecture, Exact Incidence Lists, and Loopless Cubic Structure of `flowSnark b`

Defines the `28 + 24 * b`-vertex oriented cubic graph `flowSnark b` from a central hub,
three `9`-vertex subdivided Petersen-fragment corner `5`-poles `C`, and `3 * b` copies of the
`8`-vertex Petersen-fragment `4`-pole `X`, proving `flowSnark_isLooplessCubic`.

## Attribution and Relation to Allie (2019) and Fiol–Mazzuoccolo–Steffen (2018)

The `3`-arm circular Petersen-fragment `4`-pole/`5`-pole architecture meeting at a central degree-`3`
hub follows the construction introduced by **I. Allie**, *Oddness to resistance ratios in cubic
graphs*, Discrete Math. **342** (2019), 387–391, Theorem 3 / Figure 5 (recalled in
`arXiv:2407.09101v1` §3, Figures 1–2) to prove `r(G_b) = 3`, `ω'(G_b) = 4`, and `ω(G_b) → ∞` for
**ordinary edge/vertex resistance** `r(G)`.

Establishing **flow resistance** `r_f(flowSnark b) = 3` (and pinpointing `r_f = 2 → 3` as the
exact oddness collapse threshold, without assuming universal comparability between `r_f` and `ω`
as in Problem 5.9 of M. A. Fiol, G. Mazzuoccolo, and E. Steffen, *SIAM J. Discrete Math.* **32**
(2018), 1180–1204)
requires separate Klein-four circulation analysis: Fiol–Mazzuoccolo–Steffen Conjecture 5.5
(`r_f(G) ≤ r(G)`) is false in general (Allie–Máčajová–Škoviera 2022, 2024;
Mattiolo–Negrini–Pagani `arXiv:2604.22501`, who construct snarks with `ω = 2` and `r_f → ∞`, showing
that `r_f` and `ω` are globally incomparable). On `flowSnark b`, because the three conflict spokes
meet at the single vertex `hub` where `0 + 0 + 0 = 0` satisfies Kirchhoff conservation in
`ZMod 2 × ZMod 2`, `SnarkFlows.lean` constructs an explicit `3`-zero `4`-flow (`r_f ≤ 3`), while our
collapse theorem `oddness_le_four_of_flowResistance_le_two` (`r_f ≤ 2 ⟹ ω ≤ 4`) directly forces
`r_f(flowSnark b) = 3` for all `b ≥ 5` in `SnarkOddness.lean`.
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
lemma fin3_add_one_eq_iff : ∀ c₀ c : Fin 3, c₀ + 1 = c ↔ c₀ = c - 1 := by decide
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

end TruthMines.TutteFiveFlowConjecture
