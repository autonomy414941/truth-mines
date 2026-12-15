import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.SnarkGraph
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow
import TruthMines.TutteFiveFlowConjecture.KleinCubicLocal

/-!
# Superposed Cyclically `6`-Edge-Connected Hub-Claw Snark Family `cycSixFlowSnark b`

Constructs the `(406 + 348 * b)`-vertex loopless cubic multigraph `cycSixFlowSnark b` by
superposing `flowSnark b` along its `(21 + 18 * b)`-edge forest-complement simple circuit `C`
with the `18`-vertex Isaacs flower-snark `6`-pole `Y = J₅ \ {t₀, a₁}` (`LY = [0, 4, 15]`,
`RY = [3, 8, 1]`, following the `(X, Y)` superposition scheme of M. Kochol and
R. Lukot'ka, E. Máčajová, J. Mazák, and M. Škoviera, *Small snarks with large oddness*,
Electron. J. Combin. **22**(1) (2015), #P1.51, `arXiv:1212.3641`, §9).

In this module we establish:
- `cycSixFlowSnark_isLooplessCubic`: loopless `3`-regularity for all `b : ℕ`;
- `cycSnarkKleinFlow_isCirculation` and `zeroEdges_cycSnarkKleinFlow`: explicit Klein-four
  circulation vanishing exclusively on `incidentEdges (cycSixFlowSnark b) (.base .hub)`
  (`{.rem (.spoke 0), .rem (.spoke 1), .rem (.spoke 2)}`);
- `cycSixFlowSnark_exists_hubClaw_intFourFlow` and `cycSixFlowSnark_flowResistance_le_three`:
  lifted hub-claw integer `4`-flow and `flowResistance (cycSixFlowSnark b) ≤ 3`;
- `cycSixFlowSnark_exists_isTwoFactor`: explicit `1`-factor / `2`-factor existence for all `b : ℕ`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### `18`-Vertex `6`-Pole `Y = J₅ \ {t₀, a₁}` and Forest-Complement Circuit Types -/

/-- Source endpoint in `Fin 18` of internal edge `e : Fin 24` of `Y = J₅ \ {t₀, a₁}`. -/
def ySrc : Fin 24 → Fin 18
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 4
  | 6 => 5 | 7 => 6 | 8 => 6 | 9 => 6 | 10 => 7 | 11 => 8
  | 12 => 9 | 13 => 10 | 14 => 10 | 15 => 10 | 16 => 11 | 17 => 12
  | 18 => 13 | 19 => 14 | 20 => 14 | 21 => 14 | 22 => 16 | _ => 17

/-- Destination endpoint in `Fin 18` of internal edge `e : Fin 24` of `Y = J₅ \ {t₀, a₁}`. -/
def yDst : Fin 24 → Fin 18
  | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 5 | 5 => 7
  | 6 => 9 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 11 | 11 => 12
  | 12 => 13 | 13 => 11 | 14 => 12 | 15 => 13 | 16 => 15 | 17 => 16
  | 18 => 17 | 19 => 15 | 20 => 16 | 21 => 17 | 22 => 2 | _ => 1

/-- Left pass-through terminal (`4` or `15`) of `Y` for track `t : Fin 2`. -/
def yLeftPass (t : Fin 2) : Fin 18 := if t = 0 then 4 else 15

/-- Right pass-through terminal (`8` or `1`) of `Y` for track `t : Fin 2`. -/
def yRightPass (t : Fin 2) : Fin 18 := if t = 0 then 8 else 1

/-- Steps (`21 + 18 * b` total) of the global forest-complement directed simple circuit `C` in
`flowSnark b`: `7` steps per corner (`0 → 4 → 6 → 2 → 3 → 7 → 5 → next 0`) and `6` steps per
block (`0 → 4 → 6 → 2 → 1 → 5 → next 0`). -/
inductive CycEdge (b : ℕ) : Type
  | cStep (c : Fin 3) (s : Fin 7) : CycEdge b
  | bStep (c : Fin 3) (i : Fin b) (s : Fin 6) : CycEdge b
  deriving DecidableEq

/-- Forest edges (`21 + 18 * b` total) of `(flowSnark b) \ E(C)`. -/
inductive RemEdge (b : ℕ) : Type
  | spoke (c : Fin 3) : RemEdge b
  | cRem (c : Fin 3) (r : Fin 5) : RemEdge b
  | bRem (c : Fin 3) (i : Fin b) (r : Fin 5) : RemEdge b
  | wire1 (c : Fin 3) (j : Fin (b + 1)) : RemEdge b
  deriving DecidableEq

/-- Vertices of `cycSixFlowSnark b` (`(28 + 24 * b) + 18 * (21 + 18 * b) = 406 + 348 * b`). -/
inductive CycSnarkV (b : ℕ) : Type
  | base (w : SnarkV b) : CycSnarkV b
  | gad (k : CycEdge b) (u : Fin 18) : CycSnarkV b
  deriving DecidableEq

/-- Oriented edges of `cycSixFlowSnark b` (`609 + 522 * b` edges). -/
inductive CycSnarkE (b : ℕ) : Type
  | rem (e : RemEdge b) : CycSnarkE b
  | yInt (k : CycEdge b) (e : Fin 24) : CycSnarkE b
  | mainL (k : CycEdge b) : CycSnarkE b
  | mainR (k : CycEdge b) : CycSnarkE b
  | pass (k : CycEdge b) (t : Fin 2) : CycSnarkE b
  deriving DecidableEq

def cycEdgeEquiv (b : ℕ) : ((Fin 3 × Fin 7) ⊕ (Fin 3 × Fin b × Fin 6)) ≃ CycEdge b where
  toFun
    | .inl (c, s) => .cStep c s
    | .inr (c, i, s) => .bStep c i s
  invFun
    | .cStep c s => .inl (c, s)
    | .bStep c i s => .inr (c, i, s)
  left_inv
    | .inl (_, _) => rfl
    | .inr (_, _, _) => rfl
  right_inv
    | .cStep _ _ => rfl
    | .bStep _ _ _ => rfl

instance instFintypeCycEdge (b : ℕ) : Fintype (CycEdge b) :=
  Fintype.ofEquiv _ (cycEdgeEquiv b)

lemma card_cycEdge (b : ℕ) : Fintype.card (CycEdge b) = 21 + 18 * b := by
  rw [← Fintype.card_congr (cycEdgeEquiv b)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

def remEdgeEquiv (b : ℕ) :
    (Fin 3 ⊕ (Fin 3 × Fin 5) ⊕ (Fin 3 × Fin b × Fin 5) ⊕ (Fin 3 × Fin (b + 1))) ≃ RemEdge b where
  toFun
    | .inl c => .spoke c
    | .inr (.inl (c, r)) => .cRem c r
    | .inr (.inr (.inl (c, i, r))) => .bRem c i r
    | .inr (.inr (.inr (c, j))) => .wire1 c j
  invFun
    | .spoke c => .inl c
    | .cRem c r => .inr (.inl (c, r))
    | .bRem c i r => .inr (.inr (.inl (c, i, r)))
    | .wire1 c j => .inr (.inr (.inr (c, j)))
  left_inv
    | .inl _ => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (.inl (_, _, _))) => rfl
    | .inr (.inr (.inr (_, _))) => rfl
  right_inv
    | .spoke _ => rfl
    | .cRem _ _ => rfl
    | .bRem _ _ _ => rfl
    | .wire1 _ _ => rfl

instance instFintypeRemEdge (b : ℕ) : Fintype (RemEdge b) :=
  Fintype.ofEquiv _ (remEdgeEquiv b)

def cycSnarkVEquiv (b : ℕ) : (SnarkV b ⊕ (CycEdge b × Fin 18)) ≃ CycSnarkV b where
  toFun
    | .inl w => .base w
    | .inr (k, u) => .gad k u
  invFun
    | .base w => .inl w
    | .gad k u => .inr (k, u)
  left_inv
    | .inl _ => rfl
    | .inr (_, _) => rfl
  right_inv
    | .base _ => rfl
    | .gad _ _ => rfl

instance instFintypeCycSnarkV (b : ℕ) : Fintype (CycSnarkV b) :=
  Fintype.ofEquiv _ (cycSnarkVEquiv b)

def cycSnarkEEquiv (b : ℕ) :
    (RemEdge b ⊕ (CycEdge b × Fin 24) ⊕ CycEdge b ⊕ CycEdge b ⊕ (CycEdge b × Fin 2)) ≃
      CycSnarkE b where
  toFun
    | .inl e => .rem e
    | .inr (.inl (k, e)) => .yInt k e
    | .inr (.inr (.inl k)) => .mainL k
    | .inr (.inr (.inr (.inl k))) => .mainR k
    | .inr (.inr (.inr (.inr (k, t)))) => .pass k t
  invFun
    | .rem e => .inl e
    | .yInt k e => .inr (.inl (k, e))
    | .mainL k => .inr (.inr (.inl k))
    | .mainR k => .inr (.inr (.inr (.inl k)))
    | .pass k t => .inr (.inr (.inr (.inr (k, t))))
  left_inv
    | .inl _ => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (.inl _)) => rfl
    | .inr (.inr (.inr (.inl _))) => rfl
    | .inr (.inr (.inr (.inr (_, _)))) => rfl
  right_inv
    | .rem _ => rfl
    | .yInt _ _ => rfl
    | .mainL _ => rfl
    | .mainR _ => rfl
    | .pass _ _ => rfl

instance instFintypeCycSnarkE (b : ℕ) : Fintype (CycSnarkE b) :=
  Fintype.ofEquiv _ (cycSnarkEEquiv b)

/-! ### Cyclic Successor/Predecessor on `C`, Base Forest Endpoints, and Graph Definition -/

/-- Next step along the directed circuit `C` in `flowSnark b`. -/
def cycNext (b : ℕ) : CycEdge b → CycEdge b
  | .cStep c s =>
    if h : (s : ℕ) < 6 then .cStep c ⟨(s : ℕ) + 1, by omega⟩
    else if hb : 0 < b then .bStep c ⟨0, hb⟩ 0
    else .cStep (c + 1) 0
  | .bStep c i s =>
    if h : (s : ℕ) < 5 then .bStep c i ⟨(s : ℕ) + 1, by omega⟩
    else if hi : (i : ℕ) + 1 < b then .bStep c ⟨(i : ℕ) + 1, hi⟩ 0
    else .cStep (c + 1) 0

/-- Previous step along the directed circuit `C` in `flowSnark b`. -/
def cycPrev (b : ℕ) : CycEdge b → CycEdge b
  | .cStep c s =>
    if h : 0 < (s : ℕ) then .cStep c ⟨(s : ℕ) - 1, by omega⟩
    else if hb : 0 < b then .bStep (c - 1) ⟨b - 1, by omega⟩ 5
    else .cStep (c - 1) 6
  | .bStep c i s =>
    if h : 0 < (s : ℕ) then .bStep c i ⟨(s : ℕ) - 1, by omega⟩
    else if hi : 0 < (i : ℕ) then .bStep c ⟨(i : ℕ) - 1, by omega⟩ 5
    else .cStep c 6

private lemma fin3_add_sub_cancel : ∀ c : Fin 3, (c + 1) - 1 = c := by decide
private lemma fin3_sub_add_cancel : ∀ c : Fin 3, (c - 1) + 1 = c := by decide

lemma cycPrev_cycNext (b : ℕ) (k : CycEdge b) : cycPrev b (cycNext b k) = k := by
  cases k with
  | cStep c s =>
    by_cases hs : (s : ℕ) < 6
    · simp only [cycNext, hs, ↓reduceDIte, cycPrev, Nat.succ_pos, Nat.add_sub_cancel]
    · have hs6 : s = 6 := by apply Fin.ext; dsimp; omega
      subst hs6
      by_cases hb : 0 < b
      · simp [cycNext, hb, cycPrev]
      · simp [cycNext, hb, cycPrev]
  | bStep c i s =>
    by_cases hs : (s : ℕ) < 5
    · simp only [cycNext, hs, ↓reduceDIte, cycPrev, Nat.succ_pos, Nat.add_sub_cancel]
    · have hs5 : s = 5 := by apply Fin.ext; dsimp; omega
      subst hs5
      by_cases hi : (i : ℕ) + 1 < b
      · simp only [cycNext, show ¬ ((5 : Fin 6) : ℕ) < 5 by decide, ↓reduceDIte, hi,
          cycPrev, show ¬ (0 < ((0 : Fin 6) : ℕ)) by decide, Nat.succ_pos, Nat.add_sub_cancel]
      · have hib : (i : ℕ) = b - 1 := by omega
        have hb : 0 < b := by have := i.isLt; omega
        simp only [cycNext, show ¬ ((5 : Fin 6) : ℕ) < 5 by decide, ↓reduceDIte, hi,
          cycPrev, show ¬ (0 < ((0 : Fin 7) : ℕ)) by decide, hb, fin3_add_sub_cancel,
          CycEdge.bStep.injEq, true_and, and_true]
        apply Fin.ext; dsimp; omega

lemma cycNext_cycPrev (b : ℕ) (k : CycEdge b) : cycNext b (cycPrev b k) = k := by
  cases k with
  | cStep c s =>
    by_cases hs : 0 < (s : ℕ)
    · have hlt : (s : ℕ) - 1 < 6 := by have := s.isLt; omega
      simp only [cycPrev, hs, ↓reduceDIte, cycNext, hlt, CycEdge.cStep.injEq, true_and]
      apply Fin.ext; dsimp; omega
    · have hs0 : s = 0 := by apply Fin.ext; dsimp; omega
      subst hs0
      by_cases hb : 0 < b
      · have hnot : ¬ (b - 1 + 1 < b) := by omega
        simp [cycPrev, hb, cycNext, hnot]
      · simp [cycPrev, hb, cycNext]
  | bStep c i s =>
    by_cases hs : 0 < (s : ℕ)
    · have hlt : (s : ℕ) - 1 < 5 := by have := s.isLt; omega
      simp only [cycPrev, hs, ↓reduceDIte, cycNext, hlt, CycEdge.bStep.injEq, true_and]
      apply Fin.ext; dsimp; omega
    · have hs0 : s = 0 := by apply Fin.ext; dsimp; omega
      subst hs0
      by_cases hi : 0 < (i : ℕ)
      · have hlt : (i : ℕ) - 1 + 1 < b := by have := i.isLt; omega
        simp only [cycPrev, show ¬ (0 < ((0 : Fin 6) : ℕ)) by decide, ↓reduceDIte, hi,
          cycNext, show ¬ (((5 : Fin 6) : ℕ) < 5) by decide, hlt,
          CycEdge.bStep.injEq, true_and, and_true]
        apply Fin.ext; dsimp; omega
      · have hi0 : (i : ℕ) = 0 := by omega
        have hb : 0 < b := by have := i.isLt; omega
        simp only [cycPrev, show ¬ (0 < ((0 : Fin 6) : ℕ)) by decide, ↓reduceDIte, hi,
          cycNext, show ¬ (((6 : Fin 7) : ℕ) < 6) by decide, hb,
          CycEdge.bStep.injEq, true_and, and_true]
        apply Fin.ext; dsimp; omega

lemma cycNext_eq_iff (b : ℕ) (k₁ k₂ : CycEdge b) :
    cycNext b k₁ = k₂ ↔ k₁ = cycPrev b k₂ :=
  ⟨fun h => by rw [← h, cycPrev_cycNext], fun h => by rw [h, cycNext_cycPrev]⟩

/-- Local corner vertex `[0, 4, 6, 2, 3, 7, 5]` starting corner circuit step `s : Fin 7`. -/
def cCycVert : Fin 7 → Fin 9
  | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 2 | 4 => 3 | 5 => 7 | 6 => 5

/-- Local block vertex `[0, 4, 6, 2, 1, 5]` starting block circuit step `s : Fin 6`. -/
def xCycVert : Fin 6 → Fin 8
  | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 2 | 4 => 1 | 5 => 5

/-- Starting base vertex in `SnarkV b` of circuit step `k : CycEdge b`. -/
def cycStart (b : ℕ) : CycEdge b → SnarkV b
  | .cStep c s => .corner c (cCycVert s)
  | .bStep c i s => .block c i (xCycVert s)

private lemma cCycVert_inj : Function.Injective cCycVert := by
  intro a d h; revert a d h; decide

private lemma xCycVert_inj : Function.Injective xCycVert := by
  intro a d h; revert a d h; decide

lemma cycStart_injective (b : ℕ) : Function.Injective (cycStart b) := by
  intro k₁ k₂ h
  cases k₁ with
  | cStep c₁ s₁ =>
    cases k₂ with
    | cStep c₂ s₂ =>
      rcases SnarkV.corner.inj h with ⟨rfl, hs⟩
      rw [cCycVert_inj hs]
    | bStep _ _ _ => simp [cycStart] at h
  | bStep c₁ i₁ s₁ =>
    cases k₂ with
    | cStep _ _ => simp [cycStart] at h
    | bStep c₂ i₂ s₂ =>
      rcases SnarkV.block.inj h with ⟨rfl, rfl, hs⟩
      rw [xCycVert_inj hs]

def cRemSrc : Fin 5 → Fin 9 | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 1 | 4 => 7
def cRemDst : Fin 5 → Fin 9 | 0 => 1 | 1 => 8 | 2 => 2 | 3 => 5 | 4 => 4
def bRemSrc : Fin 5 → Fin 8 | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5 | 4 => 7
def bRemDst : Fin 5 → Fin 8 | 0 => 1 | 1 => 3 | 2 => 7 | 3 => 7 | 4 => 4

/-- Source vertex in `SnarkV b` of forest edge `e : RemEdge b`. -/
def remSrc (b : ℕ) : RemEdge b → SnarkV b
  | .spoke _ => .hub
  | .cRem c r => .corner c (cRemSrc r)
  | .bRem c i r => .block c i (bRemSrc r)
  | .wire1 c j => wireSrc b c j 1

/-- Destination vertex in `SnarkV b` of forest edge `e : RemEdge b`. -/
def remDst (b : ℕ) : RemEdge b → SnarkV b
  | .spoke c => .corner c 8
  | .cRem c r => .corner c (cRemDst r)
  | .bRem c i r => .block c i (bRemDst r)
  | .wire1 c j => wireDst b c j 1

/-- The superposed `(406 + 348 * b)`-vertex oriented cubic graph `cycSixFlowSnark b`. -/
def cycSixFlowSnark (b : ℕ) : OrientedGraph (CycSnarkV b) (CycSnarkE b) where
  src
    | .rem e => .base (remSrc b e)
    | .yInt k e => .gad k (ySrc e)
    | .mainL k => .base (cycStart b k)
    | .mainR k => .gad k 3
    | .pass k t => .gad k (yRightPass t)
  dst
    | .rem e => .base (remDst b e)
    | .yInt k e => .gad k (yDst e)
    | .mainL k => .gad k 0
    | .mainR k => .base (cycStart b (cycNext b k))
    | .pass k t => .gad (cycNext b k) (yLeftPass t)

/-! ### Exact Incoming, Outgoing, and Incident Edge Lists -/

def cycSnarkInEdges (b : ℕ) : CycSnarkV b → Finset (CycSnarkE b)
  | .base .hub => ∅
  | .base (.corner c v) =>
    match v with
    | ⟨0, _⟩ => {.mainR (cycPrev b (.cStep c 0))}
    | ⟨1, _⟩ => {.rem (.cRem c 0)}
    | ⟨2, _⟩ => {.rem (.cRem c 2), .mainR (.cStep c 2)}
    | ⟨3, _⟩ => {.rem (.wire1 (c - 1) (Fin.last b)), .mainR (.cStep c 3)}
    | ⟨4, _⟩ => {.rem (.cRem c 4), .mainR (.cStep c 0)}
    | ⟨5, _⟩ => {.rem (.cRem c 3), .mainR (.cStep c 5)}
    | ⟨6, _⟩ => {.mainR (.cStep c 1)}
    | ⟨7, _⟩ => {.mainR (.cStep c 4)}
    | ⟨8, _⟩ => {.rem (.cRem c 1), .rem (.spoke c)}
  | .base (.block c i v) =>
    match v with
    | ⟨0, _⟩ => {.mainR (cycPrev b (.bStep c i 0))}
    | ⟨1, _⟩ => {.rem (.bRem c i 0), .mainR (.bStep c i 3)}
    | ⟨2, _⟩ => {.mainR (.bStep c i 2)}
    | ⟨3, _⟩ => {.rem (.bRem c i 1), .rem (.wire1 c i.castSucc)}
    | ⟨4, _⟩ => {.rem (.bRem c i 4), .mainR (.bStep c i 0)}
    | ⟨5, _⟩ => {.mainR (.bStep c i 4)}
    | ⟨6, _⟩ => {.mainR (.bStep c i 1)}
    | ⟨7, _⟩ => {.rem (.bRem c i 2), .rem (.bRem c i 3)}
  | .gad k u =>
    match u.val with
    | 0 => {.mainL k}
    | 1 => {.yInt k 0, .yInt k 23}
    | 2 => {.yInt k 1, .yInt k 22}
    | 3 => ∅
    | 4 => {.yInt k 3, .pass (cycPrev b k) 0}
    | 5 => {.yInt k 2, .yInt k 4}
    | 6 => ∅
    | 7 => {.yInt k 5, .yInt k 7}
    | 8 => {.yInt k 8}
    | 9 => {.yInt k 6, .yInt k 9}
    | 10 => ∅
    | 11 => {.yInt k 10, .yInt k 13}
    | 12 => {.yInt k 11, .yInt k 14}
    | 13 => {.yInt k 12, .yInt k 15}
    | 14 => ∅
    | 15 => {.yInt k 16, .yInt k 19, .pass (cycPrev b k) 1}
    | 16 => {.yInt k 17, .yInt k 20}
    | _ => {.yInt k 18, .yInt k 21}

def cycSnarkOutEdges (b : ℕ) : CycSnarkV b → Finset (CycSnarkE b)
  | .base .hub => {.rem (.spoke 0), .rem (.spoke 1), .rem (.spoke 2)}
  | .base (.corner c v) =>
    match v with
    | ⟨0, _⟩ => {.mainL (.cStep c 0), .rem (.cRem c 0)}
    | ⟨1, _⟩ => {.rem (.cRem c 1), .rem (.cRem c 3)}
    | ⟨2, _⟩ => {.mainL (.cStep c 3)}
    | ⟨3, _⟩ => {.mainL (.cStep c 4)}
    | ⟨4, _⟩ => {.mainL (.cStep c 1)}
    | ⟨5, _⟩ => {.mainL (.cStep c 6)}
    | ⟨6, _⟩ => {.mainL (.cStep c 2), .rem (.wire1 c 0)}
    | ⟨7, _⟩ => {.mainL (.cStep c 5), .rem (.cRem c 4)}
    | ⟨8, _⟩ => {.rem (.cRem c 2)}
  | .base (.block c i v) =>
    match v with
    | ⟨0, _⟩ => {.mainL (.bStep c i 0), .rem (.bRem c i 0)}
    | ⟨1, _⟩ => {.mainL (.bStep c i 4)}
    | ⟨2, _⟩ => {.mainL (.bStep c i 3), .rem (.bRem c i 1)}
    | ⟨3, _⟩ => {.rem (.bRem c i 2)}
    | ⟨4, _⟩ => {.mainL (.bStep c i 1)}
    | ⟨5, _⟩ => {.mainL (.bStep c i 5), .rem (.bRem c i 3)}
    | ⟨6, _⟩ => {.mainL (.bStep c i 2), .rem (.wire1 c i.succ)}
    | ⟨7, _⟩ => {.rem (.bRem c i 4)}
  | .gad k u =>
    match u.val with
    | 0 => {.yInt k 0, .yInt k 1}
    | 1 => {.pass k 1}
    | 2 => {.yInt k 2}
    | 3 => {.yInt k 3, .yInt k 4, .mainR k}
    | 4 => {.yInt k 5}
    | 5 => {.yInt k 6}
    | 6 => {.yInt k 7, .yInt k 8, .yInt k 9}
    | 7 => {.yInt k 10}
    | 8 => {.yInt k 11, .pass k 0}
    | 9 => {.yInt k 12}
    | 10 => {.yInt k 13, .yInt k 14, .yInt k 15}
    | 11 => {.yInt k 16}
    | 12 => {.yInt k 17}
    | 13 => {.yInt k 18}
    | 14 => {.yInt k 19, .yInt k 20, .yInt k 21}
    | 15 => ∅
    | 16 => {.yInt k 22}
    | _ => {.yInt k 23}

private lemma ySrc_ne_yDst : ∀ e : Fin 24, ySrc e ≠ yDst e := by decide
private lemma cRemSrc_ne_cRemDst : ∀ r : Fin 5, cRemSrc r ≠ cRemDst r := by decide
private lemma bRemSrc_ne_bRemDst : ∀ r : Fin 5, bRemSrc r ≠ bRemDst r := by decide

private lemma cRemDst_eq_iff :
    ∀ (r : Fin 5) (v : Fin 9), cRemDst r = v ↔
      (v = 1 ∧ r = 0) ∨ (v = 8 ∧ r = 1) ∨ (v = 2 ∧ r = 2) ∨ (v = 5 ∧ r = 3) ∨ (v = 4 ∧ r = 4) := by
  decide

private lemma cRemSrc_eq_iff :
    ∀ (r : Fin 5) (v : Fin 9), cRemSrc r = v ↔
      (v = 0 ∧ r = 0) ∨ (v = 1 ∧ (r = 1 ∨ r = 3)) ∨ (v = 8 ∧ r = 2) ∨ (v = 7 ∧ r = 4) := by
  decide

private lemma bRemDst_eq_iff :
    ∀ (r : Fin 5) (v : Fin 8), bRemDst r = v ↔
      (v = 1 ∧ r = 0) ∨ (v = 3 ∧ r = 1) ∨ (v = 7 ∧ (r = 2 ∨ r = 3)) ∨ (v = 4 ∧ r = 4) := by
  decide

private lemma bRemSrc_eq_iff :
    ∀ (r : Fin 5) (v : Fin 8), bRemSrc r = v ↔
      (v = 0 ∧ r = 0) ∨ (v = 2 ∧ r = 1) ∨ (v = 3 ∧ r = 2) ∨ (v = 5 ∧ r = 3) ∨ (v = 7 ∧ r = 4) := by
  decide

private lemma cCycVert_eq_iff :
    ∀ (s : Fin 7) (v : Fin 9), cCycVert s = v ↔
      (v = 0 ∧ s = 0) ∨ (v = 4 ∧ s = 1) ∨ (v = 6 ∧ s = 2) ∨ (v = 2 ∧ s = 3) ∨
      (v = 3 ∧ s = 4) ∨ (v = 7 ∧ s = 5) ∨ (v = 5 ∧ s = 6) := by
  decide

private lemma xCycVert_eq_iff :
    ∀ (s : Fin 6) (v : Fin 8), xCycVert s = v ↔
      (v = 0 ∧ s = 0) ∨ (v = 4 ∧ s = 1) ∨ (v = 6 ∧ s = 2) ∨
      (v = 2 ∧ s = 3) ∨ (v = 1 ∧ s = 4) ∨ (v = 5 ∧ s = 5) := by
  decide

private lemma yLeftPass_eq_iff :
    ∀ (t : Fin 2) (u : Fin 18), yLeftPass t = u ↔ (u = 4 ∧ t = 0) ∨ (u = 15 ∧ t = 1) := by
  decide

private lemma yRightPass_eq_iff :
    ∀ (t : Fin 2) (u : Fin 18), yRightPass t = u ↔ (u = 8 ∧ t = 0) ∨ (u = 1 ∧ t = 1) := by
  decide

private lemma cycStart_eq_corner_iff (b : ℕ) (k : CycEdge b) (c : Fin 3) (v : Fin 9) :
    cycStart b k = .corner c v ↔
      (v = 0 ∧ k = .cStep c 0) ∨ (v = 4 ∧ k = .cStep c 1) ∨ (v = 6 ∧ k = .cStep c 2) ∨
      (v = 2 ∧ k = .cStep c 3) ∨ (v = 3 ∧ k = .cStep c 4) ∨ (v = 7 ∧ k = .cStep c 5) ∨
      (v = 5 ∧ k = .cStep c 6) := by
  cases k with
  | cStep c₀ s₀ =>
    simp only [cycStart, SnarkV.corner.injEq, CycEdge.cStep.injEq]
    rw [cCycVert_eq_iff]
    tauto
  | bStep _ _ _ =>
    simp only [cycStart, reduceCtorEq, false_iff]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h

private lemma cycStart_eq_block_iff (b : ℕ) (k : CycEdge b) (c : Fin 3) (i : Fin b) (v : Fin 8) :
    cycStart b k = .block c i v ↔
      (v = 0 ∧ k = .bStep c i 0) ∨ (v = 4 ∧ k = .bStep c i 1) ∨ (v = 6 ∧ k = .bStep c i 2) ∨
      (v = 2 ∧ k = .bStep c i 3) ∨ (v = 1 ∧ k = .bStep c i 4) ∨ (v = 5 ∧ k = .bStep c i 5) := by
  cases k with
  | cStep _ _ =>
    simp only [cycStart, reduceCtorEq, false_iff]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  | bStep c₀ i₀ s₀ =>
    simp only [cycStart, SnarkV.block.injEq, CycEdge.bStep.injEq]
    rw [xCycVert_eq_iff]
    tauto

private lemma cycPrev_cStep_succ (b : ℕ) (c : Fin 3) (s : Fin 6) :
    cycPrev b (.cStep c ⟨(s : ℕ) + 1, by omega⟩) = .cStep c ⟨(s : ℕ), by omega⟩ := by
  simp [cycPrev]

private lemma yDst_eq_iff (e : Fin 24) (u : Fin 18) :
    yDst e = u ↔
      (u = 1 ∧ (e = 0 ∨ e = 23)) ∨ (u = 2 ∧ (e = 1 ∨ e = 22)) ∨
      (u = 4 ∧ e = 3) ∨ (u = 5 ∧ (e = 2 ∨ e = 4)) ∨
      (u = 7 ∧ (e = 5 ∨ e = 7)) ∨ (u = 8 ∧ e = 8) ∨
      (u = 9 ∧ (e = 6 ∨ e = 9)) ∨ (u = 11 ∧ (e = 10 ∨ e = 13)) ∨
      (u = 12 ∧ (e = 11 ∨ e = 14)) ∨ (u = 13 ∧ (e = 12 ∨ e = 15)) ∨
      (u = 15 ∧ (e = 16 ∨ e = 19)) ∨ (u = 16 ∧ (e = 17 ∨ e = 20)) ∨
      (u = 17 ∧ (e = 18 ∨ e = 21)) := by
  fin_cases e <;> revert u <;> decide

private lemma ySrc_eq_iff (e : Fin 24) (u : Fin 18) :
    ySrc e = u ↔
      (u = 0 ∧ (e = 0 ∨ e = 1)) ∨ (u = 2 ∧ e = 2) ∨
      (u = 3 ∧ (e = 3 ∨ e = 4)) ∨ (u = 4 ∧ e = 5) ∨
      (u = 5 ∧ e = 6) ∨ (u = 6 ∧ (e = 7 ∨ e = 8 ∨ e = 9)) ∨
      (u = 7 ∧ e = 10) ∨ (u = 8 ∧ e = 11) ∨ (u = 9 ∧ e = 12) ∨
      (u = 10 ∧ (e = 13 ∨ e = 14 ∨ e = 15)) ∨
      (u = 11 ∧ e = 16) ∨ (u = 12 ∧ e = 17) ∨ (u = 13 ∧ e = 18) ∨
      (u = 14 ∧ (e = 19 ∨ e = 20 ∨ e = 21)) ∨
      (u = 16 ∧ e = 22) ∨ (u = 17 ∧ e = 23) := by
  fin_cases e <;> revert u <;> decide

private lemma wireDst1_eq_corner_iff (b : ℕ) (c₀ c : Fin 3) (j₀ : Fin (b + 1)) (v : Fin 9) :
    wireDst b c₀ j₀ 1 = .corner c v ↔ v = 3 ∧ c₀ = c - 1 ∧ j₀ = Fin.last b := by
  dsimp [wireDst, cLeftTerm]
  by_cases hlt : (j₀ : ℕ) < b
  · simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, _, rfl⟩; simp [Fin.last] at hlt
  · have hj : j₀ = Fin.last b := by apply Fin.ext; dsimp [Fin.last]; omega
    simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, fin3_add_one_eq_iff]
    rw [hj]
    simp [eq_comm]; tauto

private lemma wireDst1_eq_block_iff (b : ℕ) (c₀ c : Fin 3) (j₀ : Fin (b + 1)) (i : Fin b) (v : Fin 8) :
    wireDst b c₀ j₀ 1 = .block c i v ↔ v = 3 ∧ c₀ = c ∧ j₀ = i.castSucc := by
  dsimp [wireDst, xLeftTerm]
  by_cases hlt : (j₀ : ℕ) < b
  · simp only [hlt, ↓reduceDIte, SnarkV.block.injEq]
    constructor
    · rintro ⟨rfl, hij, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      apply Fin.ext; simpa using congrArg Fin.val hij
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  · simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, _, rfl⟩; exact hlt i.isLt

private lemma wireSrc1_eq_corner_iff (b : ℕ) (c₀ c : Fin 3) (j₀ : Fin (b + 1)) (v : Fin 9) :
    wireSrc b c₀ j₀ 1 = .corner c v ↔ v = 6 ∧ c₀ = c ∧ j₀ = 0 := by
  dsimp [wireSrc, cRightTerm]
  by_cases hz : (j₀ : ℕ) = 0
  · have hj : j₀ = 0 := Fin.ext hz
    simp only [hz, ↓reduceDIte, SnarkV.corner.injEq]
    rw [hj]
    simp [eq_comm]; tauto
  · simp only [hz, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, _, rfl⟩; exact hz rfl

private lemma wireSrc1_eq_block_iff (b : ℕ) (c₀ c : Fin 3) (j₀ : Fin (b + 1)) (i : Fin b) (v : Fin 8) :
    wireSrc b c₀ j₀ 1 = .block c i v ↔ v = 6 ∧ c₀ = c ∧ j₀ = i.succ := by
  dsimp [wireSrc, xRightTerm]
  by_cases hz : (j₀ : ℕ) = 0
  · simp only [hz, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, _, rfl⟩; simp at hz
  · simp only [hz, ↓reduceDIte, SnarkV.block.injEq]
    constructor
    · rintro ⟨rfl, hij, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      apply Fin.ext; have hv := congrArg Fin.val hij; dsimp at hv ⊢; omega
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, ?_, rfl⟩
      apply Fin.ext; dsimp

lemma filter_dst_cycSixFlowSnark_eq (b : ℕ) (w : CycSnarkV b) :
    Finset.univ.filter (fun e : CycSnarkE b => (cycSixFlowSnark b).dst e = w) =
      cycSnarkInEdges b w := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases w with
  | base bw =>
    cases bw with
    | hub =>
      cases e with
      | rem re =>
        cases re with
        | spoke _ => simp [cycSixFlowSnark, remDst, cycSnarkInEdges]
        | cRem _ _ => simp [cycSixFlowSnark, remDst, cycSnarkInEdges]
        | bRem _ _ _ => simp [cycSixFlowSnark, remDst, cycSnarkInEdges]
        | wire1 c₀ j₀ =>
          dsimp [cycSixFlowSnark, remDst, wireDst, cycSnarkInEdges]
          by_cases h : (j₀ : ℕ) < b <;> simp [h]
      | yInt _ _ => simp [cycSixFlowSnark, cycSnarkInEdges]
      | mainL _ => simp [cycSixFlowSnark, cycSnarkInEdges]
      | mainR k₀ =>
        dsimp [cycSixFlowSnark, cycSnarkInEdges]
        cases h : cycNext b k₀ <;> simp [cycStart]
      | pass _ _ => simp [cycSixFlowSnark, cycSnarkInEdges]
    | corner c v =>
      cases e with
      | rem re =>
        cases re with
        | spoke c₀ =>
          fin_cases v <;> simp [cycSixFlowSnark, remDst, cycSnarkInEdges, eq_comm]
        | cRem c₀ r₀ =>
          simp only [cycSixFlowSnark, remDst, CycSnarkV.base.injEq, SnarkV.corner.injEq]
          rw [cRemDst_eq_iff]
          fin_cases v <;> simp [cycSnarkInEdges]
        | bRem _ _ _ => fin_cases v <;> simp [cycSixFlowSnark, remDst, cycSnarkInEdges]
        | wire1 c₀ j₀ =>
          simp only [cycSixFlowSnark, remDst, CycSnarkV.base.injEq, wireDst1_eq_corner_iff]
          fin_cases v <;> simp [cycSnarkInEdges]
      | yInt _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkInEdges]
      | mainL _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkInEdges]
      | mainR k₀ =>
        simp only [cycSixFlowSnark, CycSnarkV.base.injEq, cycStart_eq_corner_iff, cycNext_eq_iff]
        have hp1 : cycPrev b (.cStep c 1) = .cStep c 0 := by simp [cycPrev]
        have hp2 : cycPrev b (.cStep c 2) = .cStep c 1 := by simp [cycPrev]
        have hp3 : cycPrev b (.cStep c 3) = .cStep c 2 := by simp [cycPrev]
        have hp4 : cycPrev b (.cStep c 4) = .cStep c 3 := by simp [cycPrev]
        have hp5 : cycPrev b (.cStep c 5) = .cStep c 4 := by simp [cycPrev]
        have hp6 : cycPrev b (.cStep c 6) = .cStep c 5 := by simp [cycPrev]
        fin_cases v <;> simp [cycSnarkInEdges, hp1, hp2, hp3, hp4, hp5, hp6]
      | pass _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkInEdges]
    | block c i v =>
      cases e with
      | rem re =>
        cases re with
        | spoke _ => fin_cases v <;> simp [cycSixFlowSnark, remDst, cycSnarkInEdges]
        | cRem _ _ => fin_cases v <;> simp [cycSixFlowSnark, remDst, cycSnarkInEdges]
        | bRem c₀ i₀ r₀ =>
          simp only [cycSixFlowSnark, remDst, CycSnarkV.base.injEq, SnarkV.block.injEq]
          rw [bRemDst_eq_iff]
          fin_cases v <;> (simp [cycSnarkInEdges]; try tauto)
        | wire1 c₀ j₀ =>
          simp only [cycSixFlowSnark, remDst, CycSnarkV.base.injEq, wireDst1_eq_block_iff]
          fin_cases v <;> simp [cycSnarkInEdges]
      | yInt _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkInEdges]
      | mainL _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkInEdges]
      | mainR k₀ =>
        simp only [cycSixFlowSnark, CycSnarkV.base.injEq, cycStart_eq_block_iff, cycNext_eq_iff]
        have hp1 : cycPrev b (.bStep c i 1) = .bStep c i 0 := by simp [cycPrev]
        have hp2 : cycPrev b (.bStep c i 2) = .bStep c i 1 := by simp [cycPrev]
        have hp3 : cycPrev b (.bStep c i 3) = .bStep c i 2 := by simp [cycPrev]
        have hp4 : cycPrev b (.bStep c i 4) = .bStep c i 3 := by simp [cycPrev]
        have hp5 : cycPrev b (.bStep c i 5) = .bStep c i 4 := by simp [cycPrev]
        fin_cases v <;> simp [cycSnarkInEdges, hp1, hp2, hp3, hp4, hp5]
      | pass _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkInEdges]
  | gad k u =>
    cases e with
    | rem _ => fin_cases u <;> simp [cycSixFlowSnark, cycSnarkInEdges]
    | yInt k₀ e₀ =>
      simp only [cycSixFlowSnark, CycSnarkV.gad.injEq, yDst_eq_iff]
      fin_cases u <;> (simp [cycSnarkInEdges]; try tauto)
    | mainL k₀ =>
      fin_cases u <;> simp [cycSixFlowSnark, cycSnarkInEdges]
    | mainR _ => fin_cases u <;> simp [cycSixFlowSnark, cycSnarkInEdges]
    | pass k₀ t₀ =>
      simp only [cycSixFlowSnark, CycSnarkV.gad.injEq, cycNext_eq_iff, yLeftPass_eq_iff]
      fin_cases u <;> fin_cases t₀ <;> simp [cycSnarkInEdges]

lemma filter_src_cycSixFlowSnark_eq (b : ℕ) (w : CycSnarkV b) :
    Finset.univ.filter (fun e : CycSnarkE b => (cycSixFlowSnark b).src e = w) =
      cycSnarkOutEdges b w := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases w with
  | base bw =>
    cases bw with
    | hub =>
      cases e with
      | rem re =>
        cases re with
        | spoke c₀ => fin_cases c₀ <;> simp [cycSixFlowSnark, remSrc, cycSnarkOutEdges]
        | cRem _ _ => simp [cycSixFlowSnark, remSrc, cycSnarkOutEdges]
        | bRem _ _ _ => simp [cycSixFlowSnark, remSrc, cycSnarkOutEdges]
        | wire1 c₀ j₀ =>
          dsimp [cycSixFlowSnark, remSrc, wireSrc, cycSnarkOutEdges]
          by_cases h : (j₀ : ℕ) = 0 <;> simp [h]
      | yInt _ _ => simp [cycSixFlowSnark, cycSnarkOutEdges]
      | mainL k₀ => cases k₀ <;> simp [cycSixFlowSnark, cycStart, cycSnarkOutEdges]
      | mainR _ => simp [cycSixFlowSnark, cycSnarkOutEdges]
      | pass _ _ => simp [cycSixFlowSnark, cycSnarkOutEdges]
    | corner c v =>
      cases e with
      | rem re =>
        cases re with
        | spoke _ => fin_cases v <;> simp [cycSixFlowSnark, remSrc, cycSnarkOutEdges]
        | cRem c₀ r₀ =>
          simp only [cycSixFlowSnark, remSrc, CycSnarkV.base.injEq, SnarkV.corner.injEq]
          rw [cRemSrc_eq_iff]
          fin_cases v <;> (simp [cycSnarkOutEdges]; try tauto)
        | bRem _ _ _ => fin_cases v <;> simp [cycSixFlowSnark, remSrc, cycSnarkOutEdges]
        | wire1 c₀ j₀ =>
          simp only [cycSixFlowSnark, remSrc, CycSnarkV.base.injEq, wireSrc1_eq_corner_iff]
          fin_cases v <;> simp [cycSnarkOutEdges]
      | yInt _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
      | mainL k₀ =>
        simp only [cycSixFlowSnark, CycSnarkV.base.injEq, cycStart_eq_corner_iff]
        fin_cases v <;> simp [cycSnarkOutEdges]
      | mainR _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
      | pass _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
    | block c i v =>
      cases e with
      | rem re =>
        cases re with
        | spoke _ => fin_cases v <;> simp [cycSixFlowSnark, remSrc, cycSnarkOutEdges]
        | cRem _ _ => fin_cases v <;> simp [cycSixFlowSnark, remSrc, cycSnarkOutEdges]
        | bRem c₀ i₀ r₀ =>
          simp only [cycSixFlowSnark, remSrc, CycSnarkV.base.injEq, SnarkV.block.injEq]
          rw [bRemSrc_eq_iff]
          fin_cases v <;> simp [cycSnarkOutEdges]
        | wire1 c₀ j₀ =>
          simp only [cycSixFlowSnark, remSrc, CycSnarkV.base.injEq, wireSrc1_eq_block_iff]
          fin_cases v <;> simp [cycSnarkOutEdges]
      | yInt _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
      | mainL k₀ =>
        simp only [cycSixFlowSnark, CycSnarkV.base.injEq, cycStart_eq_block_iff]
        fin_cases v <;> simp [cycSnarkOutEdges]
      | mainR _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
      | pass _ _ => fin_cases v <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
  | gad k u =>
    cases e with
    | rem _ => fin_cases u <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
    | yInt k₀ e₀ =>
      simp only [cycSixFlowSnark, CycSnarkV.gad.injEq, ySrc_eq_iff]
      fin_cases u <;> (simp [cycSnarkOutEdges]; try tauto)
    | mainL _ => fin_cases u <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
    | mainR k₀ => fin_cases u <;> simp [cycSixFlowSnark, cycSnarkOutEdges]
    | pass k₀ t₀ =>
      simp only [cycSixFlowSnark, CycSnarkV.gad.injEq, yRightPass_eq_iff]
      fin_cases u <;> fin_cases t₀ <;> simp [cycSnarkOutEdges]

lemma incidentEdges_cycSixFlowSnark_eq (b : ℕ) (w : CycSnarkV b) :
    incidentEdges (cycSixFlowSnark b) w = cycSnarkInEdges b w ∪ cycSnarkOutEdges b w := by
  have hsplit :
      incidentEdges (cycSixFlowSnark b) w =
      Finset.univ.filter (fun e : CycSnarkE b => (cycSixFlowSnark b).dst e = w) ∪
      Finset.univ.filter (fun e : CycSnarkE b => (cycSixFlowSnark b).src e = w) := by
    ext e; simp [incidentEdges]
  rw [hsplit, filter_dst_cycSixFlowSnark_eq, filter_src_cycSixFlowSnark_eq]

/-! ### Loopless Cubic Structure, Hub-Claw Klein-Four Flow, and `2`-Factor Existence -/

lemma cycSixFlowSnark_loopless (b : ℕ) :
    ∀ e : CycSnarkE b, (cycSixFlowSnark b).src e ≠ (cycSixFlowSnark b).dst e := by
  intro e
  cases e with
  | rem re =>
    cases re with
    | spoke _ => simp [cycSixFlowSnark, remSrc, remDst]
    | cRem c r =>
      simp only [cycSixFlowSnark, remSrc, remDst, ne_eq, CycSnarkV.base.injEq,
        SnarkV.corner.injEq, true_and]
      exact cRemSrc_ne_cRemDst r
    | bRem c i r =>
      simp only [cycSixFlowSnark, remSrc, remDst, ne_eq, CycSnarkV.base.injEq,
        SnarkV.block.injEq, true_and]
      exact bRemSrc_ne_bRemDst r
    | wire1 c j =>
      simp only [cycSixFlowSnark, remSrc, remDst, ne_eq, CycSnarkV.base.injEq]
      dsimp [wireSrc, wireDst, cRightTerm, cLeftTerm, xRightTerm, xLeftTerm]
      split_ifs <;> intro h
      · cases h
      · have hv := (SnarkV.corner.inj h).2; revert hv; decide
      · have hv := (SnarkV.block.inj h).2.2; revert hv; decide
      · cases h
  | yInt k e₀ =>
    simp only [cycSixFlowSnark, ne_eq, CycSnarkV.gad.injEq, true_and]
    exact ySrc_ne_yDst e₀
  | mainL _ => simp [cycSixFlowSnark]
  | mainR _ => simp [cycSixFlowSnark]
  | pass k t =>
    simp only [cycSixFlowSnark, ne_eq, CycSnarkV.gad.injEq, not_and]
    intro _
    have : ∀ t' : Fin 2, yRightPass t' ≠ yLeftPass t' := by decide
    exact this t

theorem cycSixFlowSnark_isLooplessCubic (b : ℕ) :
    IsLooplessCubic (cycSixFlowSnark b) := by
  refine ⟨cycSixFlowSnark_loopless b, fun w => ?_⟩
  have htriple : ∀ (e₁ e₂ e₃ : CycSnarkE b),
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      cycSnarkInEdges b w ∪ cycSnarkOutEdges b w = {e₁, e₂, e₃} →
      ∃ a d g : CycSnarkE b, a ≠ d ∧ a ≠ g ∧ d ≠ g ∧
        incidentEdges (cycSixFlowSnark b) w = {a, d, g} := by
    intro e₁ e₂ e₃ h12 h13 h23 heq
    rw [incidentEdges_cycSixFlowSnark_eq, heq]
    exact ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩
  cases w with
  | base bw =>
    cases bw with
    | hub =>
      exact htriple (.rem (.spoke 0)) (.rem (.spoke 1)) (.rem (.spoke 2))
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    | corner c v =>
      fin_cases v
      · exact htriple (.mainR (cycPrev b (.cStep c 0))) (.mainL (.cStep c 0)) (.rem (.cRem c 0))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.rem (.cRem c 0)) (.rem (.cRem c 1)) (.rem (.cRem c 3))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.rem (.cRem c 2)) (.mainR (.cStep c 2)) (.mainL (.cStep c 3))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
      · exact htriple (.rem (.wire1 (c - 1) (Fin.last b))) (.mainR (.cStep c 3)) (.mainL (.cStep c 4))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
      · exact htriple (.rem (.cRem c 4)) (.mainR (.cStep c 0)) (.mainL (.cStep c 1))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
      · exact htriple (.rem (.cRem c 3)) (.mainR (.cStep c 5)) (.mainL (.cStep c 6))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
      · exact htriple (.mainR (.cStep c 1)) (.mainL (.cStep c 2)) (.rem (.wire1 c 0))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.mainR (.cStep c 4)) (.mainL (.cStep c 5)) (.rem (.cRem c 4))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.rem (.cRem c 1)) (.rem (.spoke c)) (.rem (.cRem c 2))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    | block c i v =>
      fin_cases v
      · exact htriple (.mainR (cycPrev b (.bStep c i 0))) (.mainL (.bStep c i 0)) (.rem (.bRem c i 0))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.rem (.bRem c i 0)) (.mainR (.bStep c i 3)) (.mainL (.bStep c i 4))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
      · exact htriple (.mainR (.bStep c i 2)) (.mainL (.bStep c i 3)) (.rem (.bRem c i 1))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.rem (.bRem c i 1)) (.rem (.wire1 c i.castSucc)) (.rem (.bRem c i 2))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
      · exact htriple (.rem (.bRem c i 4)) (.mainR (.bStep c i 0)) (.mainL (.bStep c i 1))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
      · exact htriple (.mainR (.bStep c i 4)) (.mainL (.bStep c i 5)) (.rem (.bRem c i 3))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.mainR (.bStep c i 1)) (.mainL (.bStep c i 2)) (.rem (.wire1 c i.succ))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
      · exact htriple (.rem (.bRem c i 2)) (.rem (.bRem c i 3)) (.rem (.bRem c i 4))
          (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
  | gad k u =>
    have hk_ne : cycPrev b k ≠ k := by
      intro h
      cases k with
      | cStep c s =>
        by_cases hs : 0 < (s : ℕ)
        · simp only [cycPrev, hs, ↓reduceDIte, CycEdge.cStep.injEq, true_and] at h
          have hv := congrArg Fin.val h; dsimp at hv; omega
        · have hs0 : (s : ℕ) = 0 := by omega
          by_cases hb : 0 < b
          · simp [cycPrev, hs, hb] at h
          · simp only [cycPrev, hs, hb, ↓reduceDIte, CycEdge.cStep.injEq] at h
            have hv := congrArg Fin.val h.2; omega
      | bStep c i s =>
        by_cases hs : 0 < (s : ℕ)
        · simp only [cycPrev, hs, ↓reduceDIte, CycEdge.bStep.injEq, true_and] at h
          have hv := congrArg Fin.val h; dsimp at hv; omega
        · have hs0 : (s : ℕ) = 0 := by omega
          by_cases hi : 0 < (i : ℕ)
          · simp only [cycPrev, hs, hi, ↓reduceDIte, CycEdge.bStep.injEq] at h
            have hv := congrArg Fin.val h.2.2; omega
          · simp [cycPrev, hs, hi] at h
    fin_cases u
    · exact htriple (.mainL k) (.yInt k 0) (.yInt k 1)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
    · exact htriple (.yInt k 0) (.yInt k 23) (.pass k 1)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 1) (.yInt k 22) (.yInt k 2)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 3) (.yInt k 4) (.mainR k)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 3) (.pass (cycPrev b k) 0) (.yInt k 5)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 2) (.yInt k 4) (.yInt k 6)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 7) (.yInt k 8) (.yInt k 9)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 5) (.yInt k 7) (.yInt k 10)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 8) (.yInt k 11) (.pass k 0)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges]; tauto)
    · exact htriple (.yInt k 6) (.yInt k 9) (.yInt k 12)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 13) (.yInt k 14) (.yInt k 15)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 10) (.yInt k 13) (.yInt k 16)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 11) (.yInt k 14) (.yInt k 17)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 12) (.yInt k 15) (.yInt k 18)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 19) (.yInt k 20) (.yInt k 21)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 16) (.yInt k 19) (.pass (cycPrev b k) 1)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 17) (.yInt k 20) (.yInt k 22)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])
    · exact htriple (.yInt k 18) (.yInt k 21) (.yInt k 23)
        (by simp) (by simp) (by simp) (by ext e; simp [cycSnarkInEdges, cycSnarkOutEdges])

private def kCol : Fin 4 → ZMod 2 × ZMod 2
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1)

private def yKleinIdx : Fin 3 → Fin 24 → Fin 4
  | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 3
  | 0, 6 => 2 | 0, 7 => 1 | 0, 8 => 2 | 0, 9 => 3 | 0, 10 => 2 | 0, 11 => 3
  | 0, 12 => 1 | 0, 13 => 1 | 0, 14 => 2 | 0, 15 => 3 | 0, 16 => 3 | 0, 17 => 1
  | 0, 18 => 2 | 0, 19 => 2 | 0, 20 => 3 | 0, 21 => 1 | 0, 22 => 2 | 0, _ => 3
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3 | 1, 4 => 1 | 1, 5 => 2
  | 1, 6 => 3 | 1, 7 => 1 | 1, 8 => 3 | 1, 9 => 2 | 1, 10 => 3 | 1, 11 => 2
  | 1, 12 => 1 | 1, 13 => 1 | 1, 14 => 3 | 1, 15 => 2 | 1, 16 => 2 | 1, 17 => 1
  | 1, 18 => 3 | 1, 19 => 3 | 1, 20 => 2 | 1, 21 => 1 | 1, 22 => 3 | 1, _ => 2
  | _, 0 => 2 | _, 1 => 1 | _, 2 => 3 | _, 3 => 2 | _, 4 => 1 | _, 5 => 3
  | _, 6 => 2 | _, 7 => 1 | _, 8 => 2 | _, 9 => 3 | _, 10 => 2 | _, 11 => 3
  | _, 12 => 1 | _, 13 => 1 | _, 14 => 2 | _, 15 => 3 | _, 16 => 3 | _, 17 => 1
  | _, 18 => 2 | _, 19 => 2 | _, 20 => 3 | _, 21 => 1 | _, 22 => 2 | _, _ => 3

private def cStepColorIdx : Fin 7 → Fin 3
  | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 1

private def bStepColorIdx : Fin 6 → Fin 3
  | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1

def cycMainColorIdx (b : ℕ) : CycEdge b → Fin 3
  | .cStep _ s => cStepColorIdx s
  | .bStep _ _ s => bStepColorIdx s

private def mainKleinVal : Fin 3 → ZMod 2 × ZMod 2
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1)

private def cRemKleinVal : Fin 5 → ZMod 2 × ZMod 2
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (0, 1) | 3 => (1, 1) | 4 => (0, 1)

private def bRemKleinVal : Fin 5 → ZMod 2 × ZMod 2
  | 0 => (1, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (1, 0) | 4 => (0, 1)

def remKleinVal (b : ℕ) : RemEdge b → ZMod 2 × ZMod 2
  | .spoke _ => (0, 0)
  | .cRem _ r => cRemKleinVal r
  | .bRem _ _ r => bRemKleinVal r
  | .wire1 _ _ => (0, 1)

/-- Explicit `(ZMod 2 × ZMod 2)`-circulation on `cycSixFlowSnark b` vanishing exclusively on the
three hub spokes `{.rem (.spoke 0), .rem (.spoke 1), .rem (.spoke 2)}`. -/
def cycSnarkKleinFlow (b : ℕ) : CycSnarkE b → ZMod 2 × ZMod 2
  | .rem e => remKleinVal b e
  | .yInt k e => kCol (yKleinIdx (cycMainColorIdx b k) e)
  | .mainL k => mainKleinVal (cycMainColorIdx b k)
  | .mainR k => mainKleinVal (cycMainColorIdx b k)
  | .pass _ _ => (1, 0)

private lemma cycMainColorIdx_cycPrev_cStep_zero (b : ℕ) (c : Fin 3) :
    cycMainColorIdx b (cycPrev b (.cStep c 0)) = 1 := by
  by_cases hb : 0 < b <;> simp [cycPrev, hb, cycMainColorIdx, cStepColorIdx, bStepColorIdx]

private lemma cycMainColorIdx_cycPrev_bStep_zero (b : ℕ) (c : Fin 3) (i : Fin b) :
    cycMainColorIdx b (cycPrev b (.bStep c i 0)) = 1 := by
  by_cases hi : 0 < (i : ℕ) <;> simp [cycPrev, hi, cycMainColorIdx, cStepColorIdx, bStepColorIdx]

lemma cycSnarkKleinFlow_isCirculation (b : ℕ) :
    IsCirculation (cycSixFlowSnark b) (cycSnarkKleinFlow b) := by
  intro w
  rw [filter_dst_cycSixFlowSnark_eq b w, filter_src_cycSixFlowSnark_eq b w]
  cases w with
  | base bw =>
    cases bw with
    | hub =>
      have h01 : (CycSnarkE.rem (.spoke 0) : CycSnarkE b) ∉
          ({.rem (.spoke 1), .rem (.spoke 2)} : Finset (CycSnarkE b)) := by simp
      have h12 : (CycSnarkE.rem (.spoke 1) : CycSnarkE b) ≠ .rem (.spoke 2) := by simp
      simp only [cycSnarkInEdges, cycSnarkOutEdges, Finset.sum_empty,
        Finset.sum_insert h01, Finset.sum_pair h12, cycSnarkKleinFlow, remKleinVal]
      decide
    | corner c v =>
      fin_cases v <;>
        (simp only [cycSnarkInEdges, cycSnarkOutEdges, Finset.sum_singleton,
           cycSnarkKleinFlow, cycMainColorIdx_cycPrev_cStep_zero];
         simp [Finset.sum_insert, Finset.sum_singleton,
           remKleinVal, cRemKleinVal, mainKleinVal, cycMainColorIdx, cStepColorIdx];
         try decide)
    | block c i v =>
      fin_cases v <;>
        (simp only [cycSnarkInEdges, cycSnarkOutEdges, Finset.sum_singleton,
           cycSnarkKleinFlow, cycMainColorIdx_cycPrev_bStep_zero];
         simp [Finset.sum_insert, Finset.sum_singleton,
           remKleinVal, bRemKleinVal, mainKleinVal, cycMainColorIdx, bStepColorIdx];
         try decide)
  | gad k u =>
    generalize hc : cycMainColorIdx b k = cm
    fin_cases u <;> fin_cases cm <;>
      (simp only [cycSnarkInEdges, cycSnarkOutEdges];
       simp [Finset.sum_insert, Finset.sum_singleton, cycSnarkKleinFlow, hc];
       decide)

lemma zeroEdges_cycSnarkKleinFlow (b : ℕ) :
    zeroEdges (cycSnarkKleinFlow b) =
      incidentEdges (cycSixFlowSnark b) (.base .hub) := by
  rw [incidentEdges_cycSixFlowSnark_eq]
  ext e
  simp only [zeroEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    cycSnarkInEdges, cycSnarkOutEdges, Finset.empty_union,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | rem re =>
    cases re with
    | spoke c => fin_cases c <;> simp [cycSnarkKleinFlow, remKleinVal]
    | cRem c r =>
      simp only [CycSnarkE.rem.injEq, reduceCtorEq, or_self, iff_false,
        cycSnarkKleinFlow, remKleinVal]
      have : ∀ r' : Fin 5, cRemKleinVal r' ≠ 0 := by decide
      exact this r
    | bRem c i r =>
      simp only [CycSnarkE.rem.injEq, reduceCtorEq, or_self, iff_false,
        cycSnarkKleinFlow, remKleinVal]
      have : ∀ r' : Fin 5, bRemKleinVal r' ≠ 0 := by decide
      exact this r
    | wire1 _ _ => simp [cycSnarkKleinFlow, remKleinVal]
  | yInt k e₀ =>
    simp only [reduceCtorEq, or_self, iff_false, cycSnarkKleinFlow]
    have : ∀ (cm : Fin 3) (e' : Fin 24), kCol (yKleinIdx cm e') ≠ 0 := by decide
    exact this (cycMainColorIdx b k) e₀
  | mainL k =>
    simp only [reduceCtorEq, or_self, iff_false, cycSnarkKleinFlow]
    have : ∀ cm : Fin 3, mainKleinVal cm ≠ 0 := by decide
    exact this (cycMainColorIdx b k)
  | mainR k =>
    simp only [reduceCtorEq, or_self, iff_false, cycSnarkKleinFlow]
    have : ∀ cm : Fin 3, mainKleinVal cm ≠ 0 := by decide
    exact this (cycMainColorIdx b k)
  | pass _ _ => simp [cycSnarkKleinFlow]

/-- Every `cycSixFlowSnark b` (`b : ℕ`) admits an integer `4`-flow whose zero set is contained in
`incidentEdges (cycSixFlowSnark b) (.base .hub)`. -/
theorem cycSixFlowSnark_exists_hubClaw_intFourFlow (b : ℕ) :
    ∃ f : CycSnarkE b → ℤ,
      IsIntFourFlow (cycSixFlowSnark b) f ∧
      zeroEdges f ⊆ incidentEdges (cycSixFlowSnark b) (.base .hub) :=
  (exists_intFourFlow_zeroSubset_iff_kleinFour (cycSixFlowSnark b)
    (incidentEdges (cycSixFlowSnark b) (.base .hub))).mpr
    ⟨cycSnarkKleinFlow b, cycSnarkKleinFlow_isCirculation b,
      (zeroEdges_cycSnarkKleinFlow b).le⟩

/-- Every `cycSixFlowSnark b` (`b : ℕ`) has flow resistance at most `3`. -/
theorem cycSixFlowSnark_flowResistance_le_three (b : ℕ) :
    flowResistance (cycSixFlowSnark b) ≤ 3 := by
  rw [flowResistance_le_iff, hasFlowResistanceLe_iff_kleinFourZerosLe]
  refine ⟨cycSnarkKleinFlow b, cycSnarkKleinFlow_isCirculation b, ?_⟩
  rw [zeroEdges_cycSnarkKleinFlow b,
      card_incidentEdges_of_isLooplessCubic (cycSixFlowSnark_isLooplessCubic b)]

private def inCycStepM0 {b : ℕ} : CycEdge b → Bool
  | .cStep c s =>
    if c = 0 then decide (s = 0 ∨ s = 2 ∨ s = 4)
    else if c = 1 then decide (s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6)
    else decide (s = 1 ∨ s = 4)
  | .bStep c _ s =>
    if c = 1 then decide (s = 1 ∨ s = 3 ∨ s = 5)
    else decide (s = 0 ∨ s = 2 ∨ s = 4)

private def inRemM0 {b : ℕ} : RemEdge b → Bool
  | .spoke c => decide (c = 0)
  | .cRem c r =>
    if c = 0 then decide (r = 3)
    else if c = 1 then decide (r = 1)
    else decide (r = 2 ∨ r = 3)
  | .bRem _ _ r => decide (r = 2)
  | .wire1 _ _ => false

private def inYIntM0 (active : Bool) (e : Fin 24) : Bool :=
  if active then
    decide (e = 2 ∨ e = 5 ∨ e = 8 ∨ e = 12 ∨ e = 13 ∨ e = 17 ∨ e = 19 ∨ e = 23)
  else
    decide (e = 0 ∨ e = 3 ∨ e = 6 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 18 ∨ e = 19 ∨ e = 22)

private def inCycSnarkM0 {b : ℕ} : CycSnarkE b → Bool
  | .rem e => inRemM0 e
  | .yInt k e => inYIntM0 (inCycStepM0 k) e
  | .mainL k => inCycStepM0 k
  | .mainR k => inCycStepM0 k
  | .pass _ _ => false

private lemma inCycStepM0_cycPrev_cStep_zero (b : ℕ) (c : Fin 3) :
    inCycStepM0 (cycPrev b (.cStep c 0)) = decide (c - 1 = 1) := by
  by_cases hb : 0 < b <;>
  fin_cases c <;>
    simp [cycPrev, hb, inCycStepM0]

private lemma inCycStepM0_cycPrev_bStep_zero (b : ℕ) (c : Fin 3) (i : Fin b) :
    inCycStepM0 (cycPrev b (.bStep c i 0)) = decide (c = 1) := by
  by_cases hi : 0 < (i : ℕ) <;>
  fin_cases c <;>
    simp [cycPrev, hi, inCycStepM0]

lemma cycSixFlowSnark_exists_isTwoFactor (b : ℕ) :
    ∃ F : Finset (CycSnarkE b), IsTwoFactor (cycSixFlowSnark b) F := by
  let M₀ : Finset (CycSnarkE b) := Finset.univ.filter (fun e => inCycSnarkM0 e = true)
  have hM₀ : IsOneFactor (cycSixFlowSnark b) M₀ := by
    intro w
    have hfilt :
        incidentEdges (cycSixFlowSnark b) w ∩ M₀ =
        (cycSnarkInEdges b w ∪ cycSnarkOutEdges b w).filter (fun e => inCycSnarkM0 e = true) := by
      rw [incidentEdges_cycSixFlowSnark_eq]; ext e; simp [M₀]
    rw [hfilt]
    cases w with
    | base bw =>
      cases bw with
      | hub =>
        simp [cycSnarkInEdges, cycSnarkOutEdges, Finset.filter_insert, Finset.filter_singleton,
          inCycSnarkM0, inRemM0]
      | corner c v =>
        have hm1 : (-1 : Fin 3) ≠ 1 := by decide
        fin_cases c <;> fin_cases v <;>
          (simp [cycSnarkInEdges, cycSnarkOutEdges, Finset.insert_union,
             Finset.filter_insert, Finset.filter_singleton,
             inCycSnarkM0, inCycStepM0_cycPrev_cStep_zero, inRemM0, hm1];
           try simp [inCycStepM0])
      | block c i v =>
        fin_cases c <;> fin_cases v <;>
          (simp [cycSnarkInEdges, cycSnarkOutEdges, Finset.insert_union,
             Finset.filter_insert, Finset.filter_singleton,
             inCycSnarkM0, inCycStepM0_cycPrev_bStep_zero, inRemM0];
           try simp [inCycStepM0])
    | gad k u =>
      generalize ha : inCycStepM0 k = act
      fin_cases u <;> cases act <;>
        simp [cycSnarkInEdges, cycSnarkOutEdges, Finset.insert_union,
          Finset.filter_insert, Finset.filter_singleton, inCycSnarkM0, ha, inYIntM0]
  exact ⟨Finset.univ \ M₀, isTwoFactor_compl_of_isOneFactor (cycSixFlowSnark_isLooplessCubic b) hM₀⟩

end TruthMines.TutteFiveFlowConjecture
