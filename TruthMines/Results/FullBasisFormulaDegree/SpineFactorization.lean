module

public import Mathlib.Tactic.FinCases
public import TruthMines.Results.FullBasisFormulaDegree.Defs

/-!
# Spine Multiplicative–Additive Factorization and Heavy-Cut Decomposition of `B₂`-Formulas

Over the De Morgan basis `{AND, OR, NOT}`, every 1-hole formula spine segment `g_x(z)` is monotone
in `z`, taking only the `3` values `{0, 1, id}` whose `{0, 1}`-indicators `1 - P₁, P₀, P₁ - P₀` are
*linear* in `(P₀(x), P₁(x)) = (g_x(0), g_x(1))`.

Over the full binary basis `B₂` (all `16` binary Boolean gates, including `XOR` and `XNOR`), a
1-hole segment `g_x(z)` takes all `4` unary Boolean functions `{0, 1, id, neg}`. Because any
one-hot corner indicator on `{0, 1}²` satisfies `L(0,0) + L(1,1) - L(0,1) - L(1,0) = ±1 ≠ 0`, no
linear combination of `(g_x(0), g_x(1))` over *any* nontrivial commutative ring can represent the
four letter indicators, while naive quadratic products `P₀ · P₁` double the degree and diverge
(`(3/4) · 2 = 3/2 > 1`).

This module overcomes that obstruction via **spine multiplicative–additive factorization**:

1. `B2Formula.prune`: leaf-nonincreasing bottom-up elimination of degenerate binary gates that
   ignore one input (`F.prune.eval = F.eval`, `F.prune.size ≤ F.size`, `F.prune.NonDegen`).
2. `toSpineStep`: exact classification of all `10` non-degenerate binary gates along a spine into
   - **XOR-type** (`xorStep c S`, `2` gates: `XOR`, `XNOR`), which always act bijectively as
     `z ↦ S(x) ⊕ c ⊕ z`, and
   - **AND-type** (`andStep sPass flip cKill S`, `8` gates), which act bijectively with *constant*
     flip `z ↦ flip ⊕ z` when `S(x) = sPass` and collapse to constant `cKill` when `S(x) ≠ sPass`.
3. `segDelta`, `segPhi`, `segBuild`: factorization of any 1-hole `B₂` spine segment `s` of off-spine
   leaf budget `w = segLeaves s` into:
   - `segDelta s` (conjunction of `AND`-type pass literals) of leaf budget `w_and`,
   - `segPhi s` (parity of `XOR`-type side subformulas plus constant spine flips) of leaf budget
     `w_xor`, with **disjoint leaf split `w_and + w_xor = w`**, and
   - `segP0 s = segBuild s false` of leaf budget `≤ w`,
   such that over **every commutative ring `R`**, the four integer polynomials
   `1 - P₀ - Δ(1 - Φ)`, `P₀ - Δ Φ`, `Δ(1 - Φ)`, `Δ Φ` evaluate to the exact `{0, 1}` one-hot
   indicators of `g_x ∈ {0, 1, id, neg}` (`rind4_good`) with degree bounded by
   `max(deg P₀, deg Δ + deg Φ)`.
4. `cutB2` and `cutB2_functions`: heavy-node tree decomposition (`≤ 3 |F| / t` parts of leaf weight
   `< 2t` for probabilistic degree induction, and `≤ 6 |F| / t` subformulas of size `< 2t` for
   super-quadratic depth-3 reduction).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TruthMines.Results.FullBasisFormulaDegree

open MvPolynomial Finset Classical
open TruthMines.Core.Probability.ProbabilisticPolynomials

/-! ### Unary evaluation helpers and degenerate-gate pruning -/

/-- Evaluates either a `B₂`-formula or a constant Boolean literal. -/
def evalS {n : ℕ} : B2Formula n ⊕ Bool → (Fin n → Bool) → Bool
  | .inl G, x => G.eval x
  | .inr b, _ => b

/-- Applies an arbitrary unary Boolean function `u : Bool → Bool` to a `B₂`-formula `S` without
increasing its leaf count. -/
def applyUnary {n : ℕ} (u : Bool → Bool) (S : B2Formula n) : B2Formula n ⊕ Bool :=
  match u false, u true with
  | false, false => .inr false
  | true, true => .inr true
  | false, true => .inl S
  | true, false => .inl S.neg

lemma evalS_applyUnary {n : ℕ} (u : Bool → Bool) (S : B2Formula n) (x : Fin n → Bool) :
    evalS (applyUnary u S) x = u (S.eval x) := by
  unfold applyUnary
  cases h0 : u false <;> cases h1 : u true <;> cases hs : S.eval x <;>
    simp_all [evalS]

lemma size_applyUnary {n : ℕ} (u : Bool → Bool) (S G : B2Formula n)
    (h : applyUnary u S = .inl G) : G.size ≤ S.size := by
  unfold applyUnary at h
  cases h0 : u false <;> cases h1 : u true <;> simp [h0, h1] at h <;> subst h <;> simp

/-- A binary gate `op` is non-degenerate if it depends on both its first and second inputs. -/
def IsNonDegenGate (op : Bool → Bool → Bool) : Prop :=
  (¬ ∀ z, op false z = op true z) ∧ (¬ ∀ s, op s false = op s true)

lemma isNonDegenGate_flip {op : Bool → Bool → Bool} (h : IsNonDegenGate op) :
    IsNonDegenGate (fun s z => op z s) :=
  ⟨h.2, h.1⟩

namespace B2Formula

variable {n : ℕ}

/-- Every internal binary gate of `F` is non-degenerate. -/
def NonDegen : B2Formula n → Prop
  | lit _ _ => True
  | const _ => True
  | gate op F G => IsNonDegenGate op ∧ F.NonDegen ∧ G.NonDegen

/-- Bottom-up elimination of binary gates that ignore one of their two inputs, preserving
semantics and never increasing leaf count. -/
def prune : B2Formula n → B2Formula n
  | lit i pos => lit i pos
  | const b => const b
  | gate op F G =>
    let F' := F.prune
    let G' := G.prune
    if (op false false == op true false) && (op false true == op true true) then
      match op false false, op false true with
      | false, false => const false
      | true, true => const true
      | false, true => G'
      | true, false => G'.neg
    else if (op false false == op false true) && (op true false == op true true) then
      match op false false, op true false with
      | false, false => const false
      | true, true => const true
      | false, true => F'
      | true, false => F'.neg
    else
      gate op F' G'

lemma eval_prune (F : B2Formula n) (x : Fin n → Bool) : F.prune.eval x = F.eval x := by
  induction F with
  | lit i pos => rfl
  | const b => rfl
  | gate op F G ihF ihG =>
    have helper : ∀ (f : Bool → Bool → Bool) (u v : Bool),
        (if (f false false == f true false) && (f false true == f true true) then
          match f false false, f false true with
          | false, false => false
          | true, true => true
          | false, true => v
          | true, false => !v
        else if (f false false == f false true) && (f true false == f true true) then
          match f false false, f true false with
          | false, false => false
          | true, true => true
          | false, true => u
          | true, false => !u
        else f u v) = f u v := by
      intro f u v
      cases h00 : f false false <;> cases h01 : f false true <;>
        cases h10 : f true false <;> cases h11 : f true true <;>
        cases u <;> cases v <;> simp_all
    simp only [prune, eval]
    rw [← ihF, ← ihG, ← helper op (F.prune.eval x) (G.prune.eval x)]
    split_ifs with h1 h2
    · cases op false false <;> cases op false true <;> simp [eval]
    · cases op false false <;> cases op true false <;> simp [eval]
    · rfl

lemma size_prune_le (F : B2Formula n) : F.prune.size ≤ F.size := by
  induction F with
  | lit i pos => exact le_rfl
  | const b => exact le_rfl
  | gate op F G ihF ihG =>
    have hFp : 0 < F.prune.size := F.prune.size_pos
    have hGp : 0 < G.prune.size := G.prune.size_pos
    simp only [prune, size]
    split_ifs with h1 h2
    · cases op false false <;> cases op false true <;> simp [size] <;> omega
    · cases op false false <;> cases op true false <;> simp [size] <;> omega
    · simp only [size]; omega

lemma nonDegen_prune (F : B2Formula n) : F.prune.NonDegen := by
  induction F with
  | lit i pos => trivial
  | const b => trivial
  | gate op F G ihF ihG =>
    simp only [prune]
    have hnegF : ∀ H : B2Formula n, H.NonDegen → H.neg.NonDegen := by
      intro H hH
      cases H with
      | lit => trivial
      | const => trivial
      | gate op' A B =>
        refine ⟨⟨?_, ?_⟩, hH.2.1, hH.2.2⟩
        · intro hall; exact hH.1.1 (fun z => by simpa using hall z)
        · intro hall; exact hH.1.2 (fun s => by simpa using hall s)
    split_ifs with h1 h2
    · cases op false false <;> cases op false true <;>
        simp [NonDegen, ihG, hnegF _ ihG]
    · cases op false false <;> cases op true false <;>
        simp [NonDegen, ihF, hnegF _ ihF]
    · refine ⟨⟨?_, ?_⟩, ihF, ihG⟩
      · intro hall
        apply h1
        rw [hall false, hall true]
        simp
      · intro hall
        apply h2
        rw [hall false, hall true]
        simp

end B2Formula

/-! ### Spine gate classification into `XOR`-type and `AND`-type steps -/

/-- A single non-degenerate gate along a 1-hole spine, with side subformula `S`:
* `xorStep c S` computes `z ↦ (S(x) ⊕ c) ⊕ z` (`XOR` and `XNOR`).
* `andStep sPass flip cKill S` computes `z ↦ flip ⊕ z` when `S(x) = sPass` and `cKill` otherwise
  (all `8` non-degenerate `AND`/`OR`/`NAND`/`NOR`/implication-type binary gates). -/
inductive SpineStep (n : ℕ) : Type
  | xorStep (c : Bool) (S : B2Formula n)
  | andStep (sPass flip cKill : Bool) (S : B2Formula n)

namespace SpineStep

variable {n : ℕ}

/-- Binary truth table of a classified spine step `(side, hole) ↦ out`. -/
def gateOp : SpineStep n → Bool → Bool → Bool
  | xorStep c _, s, z => xor (xor s c) z
  | andStep sPass flip cKill _, s, z => if s == sPass then xor flip z else cKill

/-- Side subformula attached to a spine step. -/
def side : SpineStep n → B2Formula n
  | xorStep _ S => S
  | andStep _ _ _ S => S

/-- Evaluation of a spine step at assignment `x` and hole bit `z`. -/
def eval (st : SpineStep n) (x : Fin n → Bool) (z : Bool) : Bool :=
  st.gateOp (st.side.eval x) z

/-- Leaf budget of the side subformula. -/
def sideSize (st : SpineStep n) : ℕ := st.side.size

end SpineStep

/-- Classifies any non-degenerate binary gate `op` with side subformula `S` into `SpineStep`. -/
def toSpineStep {n : ℕ} (op : Bool → Bool → Bool) (S : B2Formula n) : SpineStep n :=
  if (op false false != op false true) && (op true false != op true true) then
    .xorStep (op false false) S
  else if op false false != op false true then
    .andStep false (op false false) (op true false) S
  else
    .andStep true (op true false) (op false false) S

@[simp]
lemma sideSize_toSpineStep {n : ℕ} (op : Bool → Bool → Bool) (S : B2Formula n) :
    (toSpineStep op S).sideSize = S.size := by
  unfold toSpineStep
  split_ifs <;> rfl

lemma eval_toSpineStep {n : ℕ} (op : Bool → Bool → Bool) (h : IsNonDegenGate op)
    (S : B2Formula n) (x : Fin n → Bool) (z : Bool) :
    (toSpineStep op S).eval x z = op (S.eval x) z := by
  rcases h with ⟨h1, h2⟩
  have h1' : ¬ (op false false = op true false ∧ op false true = op true true) := by
    rintro ⟨e0, e1⟩; apply h1; intro b; cases b <;> assumption
  have h2' : ¬ (op false false = op false true ∧ op true false = op true true) := by
    rintro ⟨e0, e1⟩; apply h2; intro b; cases b <;> assumption
  generalize hs : S.eval x = s
  have hstep : (toSpineStep op S).eval x z =
      (if (op false false != op false true) && (op true false != op true true) then
        xor (xor (S.eval x) (op false false)) z
      else if op false false != op false true then
        if S.eval x == false then xor (op false false) z else op true false
      else
        if S.eval x == true then xor (op true false) z else op false false) := by
    unfold toSpineStep SpineStep.eval SpineStep.gateOp SpineStep.side
    split_ifs <;> simp_all
  rw [hstep, hs]
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases s <;> cases z <;>
    simp_all

/-! ### 1-hole spine segments and multiplicative–additive factorization -/

/-- A 1-hole spine segment (top-first list of classified spine steps). -/
abbrev Seg (n : ℕ) := List (SpineStep n)

section SegmentFactorization

variable {n : ℕ}

/-- Evaluates a 1-hole spine segment `s` at assignment `x` and hole bit `z`. -/
def segEval : Seg n → (Fin n → Bool) → Bool → Bool
  | [], _, z => z
  | st :: s, x, z => st.eval x (segEval s x z)

/-- Total off-spine leaf count of a 1-hole segment `s`. -/
def segLeaves : Seg n → ℕ
  | [] => 0
  | st :: s => st.sideSize + segLeaves s

/-- Specializes a 1-hole segment `s` at a fixed constant hole bit `z ∈ {false, true}`,
eliminating constant leaves without increasing leaf count. -/
def segBuild : Seg n → Bool → B2Formula n ⊕ Bool
  | [], z => .inr z
  | st :: s, z =>
    match segBuild s z with
    | .inr b => applyUnary (fun sideBit => st.gateOp sideBit b) st.side
    | .inl G => .inl (.gate st.gateOp st.side G)

lemma evalS_segBuild (s : Seg n) (z : Bool) (x : Fin n → Bool) :
    evalS (segBuild s z) x = segEval s x z := by
  induction s with
  | nil => rfl
  | cons st s ih =>
    simp only [segBuild, segEval]
    rcases h : segBuild s z with G | b
    · rw [h] at ih
      simp only [evalS, B2Formula.eval, SpineStep.eval] at ih ⊢
      rw [ih]
    · rw [h] at ih
      simp only [evalS] at ih
      rw [evalS_applyUnary, SpineStep.eval, ← ih]

lemma size_segBuild (s : Seg n) (z : Bool) (G : B2Formula n) (h : segBuild s z = .inl G) :
    G.size ≤ segLeaves s := by
  induction s generalizing G with
  | nil => simp [segBuild] at h
  | cons st s ih =>
    simp only [segBuild] at h
    rcases h' : segBuild s z with G' | b
    · rw [h'] at h
      simp only [Sum.inl.injEq] at h
      subst h
      have hG' := ih G' h'
      simp only [B2Formula.size, segLeaves, SpineStep.sideSize]
      omega
    · rw [h'] at h
      have hu := size_applyUnary (fun sideBit => st.gateOp sideBit b) st.side G h
      simp only [segLeaves, SpineStep.sideSize]
      omega

/-- Folds a list of `B₂`-formulas with binary `AND` (`const true` when empty). -/
def foldAnd : List (B2Formula n) → B2Formula n ⊕ Bool
  | [] => .inr true
  | A :: rest =>
    match foldAnd rest with
    | .inr b => if b then .inl A else .inr false
    | .inl G => .inl (.gate and A G)

lemma evalS_foldAnd (L : List (B2Formula n)) (x : Fin n → Bool) :
    evalS (foldAnd L) x = L.all (fun A => A.eval x) := by
  induction L with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldAnd, List.all_cons]
    rcases h : foldAnd rest with G | b
    · rw [h] at ih
      simp only [evalS, B2Formula.eval] at ih ⊢
      rw [ih]
    · rw [h] at ih
      cases b <;> simp_all [evalS]

lemma size_foldAnd (L : List (B2Formula n)) (G : B2Formula n) (h : foldAnd L = .inl G) :
    G.size ≤ (L.map B2Formula.size).sum := by
  induction L generalizing G with
  | nil => simp [foldAnd] at h
  | cons A rest ih =>
    simp only [foldAnd] at h
    rcases h' : foldAnd rest with G' | b
    · rw [h'] at h
      simp only [Sum.inl.injEq] at h
      subst h
      have hG' := ih G' h'
      simp only [B2Formula.size, List.map_cons, List.sum_cons]
      omega
    · rw [h'] at h
      cases b <;> simp at h
      subst h
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Folds a list of `B₂`-formulas with binary `XOR` and constant parity bit `par`, absorbing
`par = true` via leaf-preserving negation `.neg` (`const par` when empty). -/
def foldXor (par : Bool) : List (B2Formula n) → B2Formula n ⊕ Bool
  | [] => .inr par
  | A :: rest =>
    match foldXor par rest with
    | .inr b => .inl (if b then A.neg else A)
    | .inl G => .inl (.gate xor A G)

lemma evalS_foldXor (par : Bool) (L : List (B2Formula n)) (x : Fin n → Bool) :
    evalS (foldXor par L) x = L.foldr (fun A acc => xor (A.eval x) acc) par := by
  induction L with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldXor, List.foldr_cons]
    rcases h : foldXor par rest with G | b
    · rw [h] at ih
      simp only [evalS, B2Formula.eval] at ih ⊢
      rw [ih]
    · rw [h] at ih
      simp only [evalS] at ih ⊢
      rw [← ih]
      generalize ha : A.eval x = a
      cases b <;> cases a <;> simp [ha]

lemma size_foldXor (par : Bool) (L : List (B2Formula n)) (G : B2Formula n)
    (h : foldXor par L = .inl G) : G.size ≤ (L.map B2Formula.size).sum := by
  induction L generalizing G with
  | nil => simp [foldXor] at h
  | cons A rest ih =>
    simp only [foldXor] at h
    rcases h' : foldXor par rest with G' | b
    · rw [h'] at h
      simp only [Sum.inl.injEq] at h
      subst h
      have hG' := ih G' h'
      simp only [B2Formula.size, List.map_cons, List.sum_cons]
      omega
    · rw [h'] at h
      simp only [Sum.inl.injEq] at h
      subst h
      have hb : (if b then A.neg else A).size = A.size := by cases b <;> simp
      rw [hb]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Pass-literal subformulas from all `AND`-type gates on the spine `s`. -/
def segAndList : Seg n → List (B2Formula n)
  | [] => []
  | .xorStep _ _ :: s => segAndList s
  | .andStep sPass _ _ S :: s => (if sPass then S else S.neg) :: segAndList s

/-- Side subformulas from all `XOR`-type gates on the spine `s`. -/
def segXorList : Seg n → List (B2Formula n)
  | [] => []
  | .xorStep _ S :: s => S :: segXorList s
  | .andStep _ _ _ _ :: s => segXorList s

/-- Constant parity offset accumulated along the spine `s` when all `AND`-type gates pass. -/
def segXorConst : Seg n → Bool
  | [] => false
  | .xorStep c _ :: s => xor c (segXorConst s)
  | .andStep _ flip _ _ :: s => xor flip (segXorConst s)

/-- Exact leaf-budget partition: `AND`-type leaves plus `XOR`-type leaves equal `segLeaves s`. -/
lemma segAndLeaves_add_segXorLeaves (s : Seg n) :
    ((segAndList s).map B2Formula.size).sum + ((segXorList s).map B2Formula.size).sum =
      segLeaves s := by
  induction s with
  | nil => rfl
  | cons st s ih =>
    cases st with
    | xorStep c S =>
      simp only [segAndList, segXorList, List.map_cons, List.sum_cons, segLeaves,
        SpineStep.sideSize, SpineStep.side]
      omega
    | andStep sPass flip cKill S =>
      have hsize : (if sPass then S else S.neg).size = S.size := by cases sPass <;> simp
      simp only [segAndList, segXorList, List.map_cons, List.sum_cons, hsize, segLeaves,
        SpineStep.sideSize, SpineStep.side]
      omega

/-- Multiplicative bijectivity indicator `Δ(x)` of a 1-hole `B₂` segment. -/
def segDelta (s : Seg n) : B2Formula n ⊕ Bool :=
  foldAnd (segAndList s)

/-- Additive orientation parity `Φ(x)` of a 1-hole `B₂` segment. -/
def segPhi (s : Seg n) : B2Formula n ⊕ Bool :=
  foldXor (segXorConst s) (segXorList s)

/-- **Fundamental Spine Factorization Identity**:
* When `Δ(x) = false`, `segEval s x z` is constant in `z` (`segEval s x true = segEval s x false`).
* When `Δ(x) = true`, `segEval s x z = Φ(x) ⊕ z` for both `z ∈ {false, true}`. -/
theorem segEval_factorization (s : Seg n) (x : Fin n → Bool) :
    if evalS (segDelta s) x then
      (segEval s x false = evalS (segPhi s) x ∧ segEval s x true = !(evalS (segPhi s) x))
    else
      segEval s x true = segEval s x false := by
  simp only [segDelta, segPhi, evalS_foldAnd, evalS_foldXor]
  induction s with
  | nil => simp [segAndList, segXorList, segXorConst, segEval]
  | cons st s ih =>
    cases st with
    | xorStep c S =>
      change if (segAndList s).all (fun A => A.eval x) = true then
        (xor (xor (S.eval x) c) (segEval s x false) =
          xor (S.eval x) ((segXorList s).foldr (fun A acc => xor (A.eval x) acc) (xor c (segXorConst s))) ∧
         xor (xor (S.eval x) c) (segEval s x true) =
          !(xor (S.eval x) ((segXorList s).foldr (fun A acc => xor (A.eval x) acc) (xor c (segXorConst s)))))
      else
        xor (xor (S.eval x) c) (segEval s x true) = xor (xor (S.eval x) c) (segEval s x false)
      have hpar : ∀ (l : List (B2Formula n)) (b0 : Bool),
          l.foldr (fun A acc => xor (A.eval x) acc) (xor c b0) =
            xor c (l.foldr (fun A acc => xor (A.eval x) acc) b0) := by
        intro l b0
        induction l with
        | nil => rfl
        | cons B l ihl =>
          simp only [List.foldr_cons, ihl]
          generalize B.eval x = b1
          generalize l.foldr (fun A acc => xor (A.eval x) acc) b0 = b2
          cases c <;> cases b1 <;> cases b2 <;> rfl
      rw [hpar]
      split_ifs at ih ⊢ with hd
      · rcases ih with ⟨ih0, ih1⟩
        rw [ih0, ih1]
        generalize S.eval x = sv
        generalize (segXorList s).foldr (fun A acc => xor (A.eval x) acc) (segXorConst s) = pv
        cases sv <;> cases c <;> cases pv <;> decide
      · rw [ih]
    | andStep sPass flip cKill S =>
      have hpass : (if sPass then S else S.neg).eval x = (S.eval x == sPass) := by
        generalize hs : S.eval x = sv
        cases sPass <;> cases sv <;> simp [hs]
      have hpar : ∀ (l : List (B2Formula n)) (b0 : Bool),
          l.foldr (fun A acc => xor (A.eval x) acc) (xor flip b0) =
            xor flip (l.foldr (fun A acc => xor (A.eval x) acc) b0) := by
        intro l b0
        induction l with
        | nil => rfl
        | cons B l ihl =>
          simp only [List.foldr_cons, ihl]
          generalize B.eval x = b1
          generalize l.foldr (fun A acc => xor (A.eval x) acc) b0 = b2
          cases flip <;> cases b1 <;> cases b2 <;> rfl
      change if ((if sPass then S else S.neg).eval x && (segAndList s).all (fun A => A.eval x)) = true then
        ((if (S.eval x == sPass) = true then xor flip (segEval s x false) else cKill) =
          (segXorList s).foldr (fun A acc => xor (A.eval x) acc) (xor flip (segXorConst s)) ∧
         (if (S.eval x == sPass) = true then xor flip (segEval s x true) else cKill) =
          !((segXorList s).foldr (fun A acc => xor (A.eval x) acc) (xor flip (segXorConst s))))
      else
        (if (S.eval x == sPass) = true then xor flip (segEval s x true) else cKill) =
        (if (S.eval x == sPass) = true then xor flip (segEval s x false) else cKill)
      rw [hpass, hpar]
      generalize hp : (S.eval x == sPass) = pbit
      generalize hd : (segAndList s).all (fun A => A.eval x) = dbit
      rw [hd] at ih
      cases pbit <;> cases dbit
      · simp
      · simp
      · simp at ih ⊢; rw [ih]
      · simp at ih ⊢
        rcases ih with ⟨ih0, ih1⟩
        rw [ih0, ih1]
        generalize (segXorList s).foldr (fun A acc => xor (A.eval x) acc) (segXorConst s) = pv
        cases flip <;> cases pv <;> decide

end SegmentFactorization

/-! ### Unified `B₂`-formula parts and heavy-cut tree decomposition -/

/-- A part produced by heavy-node decomposition of a `B₂`-formula, unifying 0-hole full
subformulas (`fDelta = .inr false`) and 1-hole spine segments (`wAnd + wXor ≤ w`). -/
structure B2Part (n : ℕ) where
  f0 : B2Formula n ⊕ Bool
  f1 : B2Formula n ⊕ Bool
  fDelta : B2Formula n ⊕ Bool
  fPhi : B2Formula n ⊕ Bool
  w : ℕ
  wAnd : ℕ
  wXor : ℕ

section CutDecomposition

variable {n : ℕ}

/-- Structural and size invariants of a `B2Part` at cut threshold `t`. -/
def B2Part.Good (t : ℝ) (p : B2Part n) : Prop :=
  (∀ G, p.f0 = .inl G → G.size ≤ p.w) ∧
  (∀ G, p.f1 = .inl G → G.size ≤ p.w) ∧
  (∀ G, p.fDelta = .inl G → G.size ≤ p.wAnd) ∧
  (∀ G, p.fPhi = .inl G → G.size ≤ p.wXor) ∧
  p.wAnd + p.wXor ≤ p.w ∧
  (p.w : ℝ) < 2 * t ∧
  (∀ x, if evalS p.fDelta x then
      (evalS p.f0 x = evalS p.fPhi x ∧ evalS p.f1 x = !(evalS p.fPhi x))
    else
      evalS p.f1 x = evalS p.f0 x)

/-- Two-bit summary `(g_x(0), g_x(1))` of a part at input `x`. -/
def B2Part.val (p : B2Part n) (x : Fin n → Bool) : Bool × Bool :=
  (evalS p.f0 x, evalS p.f1 x)

/-- Builds a `B2Part` from a 1-hole spine segment `s`. -/
def segB2Part (s : Seg n) : B2Part n where
  f0 := segBuild s false
  f1 := segBuild s true
  fDelta := segDelta s
  fPhi := segPhi s
  w := segLeaves s
  wAnd := ((segAndList s).map B2Formula.size).sum
  wXor := ((segXorList s).map B2Formula.size).sum

/-- Builds a `B2Part` from a 0-hole full subformula `F`. -/
def fullB2Part (F : B2Formula n) : B2Part n where
  f0 := .inl F
  f1 := .inl F
  fDelta := .inr false
  fPhi := .inr false
  w := F.size
  wAnd := 0
  wXor := 0

lemma segB2Part_good {t : ℝ} (s : Seg n) (h : (segLeaves s : ℝ) < 2 * t) :
    (segB2Part s).Good t := by
  refine ⟨fun G hG => size_segBuild s false G hG,
    fun G hG => size_segBuild s true G hG,
    fun G hG => size_foldAnd (segAndList s) G hG,
    fun G hG => size_foldXor (segXorConst s) (segXorList s) G hG,
    (segAndLeaves_add_segXorLeaves s).le, h, ?_⟩
  intro x
  have hfact := segEval_factorization s x
  simp only [segB2Part, evalS_segBuild]
  exact hfact

lemma fullB2Part_good {t : ℝ} (F : B2Formula n) (h : (F.size : ℝ) < 2 * t) :
    (fullB2Part F).Good t := by
  refine ⟨?_, ?_, ?_, ?_, by simp [fullB2Part], h, ?_⟩
  · intro G hG; simp [fullB2Part] at hG; subst hG; exact le_rfl
  · intro G hG; simp [fullB2Part] at hG; subst hG; exact le_rfl
  · intro G hG; simp [fullB2Part] at hG
  · intro G hG; simp [fullB2Part] at hG
  · intro x; simp [fullB2Part, evalS]

lemma segEval_congr_b2 (s : Seg n) {x x' : Fin n → Bool}
    (h : (segB2Part s).val x = (segB2Part s).val x') (b : Bool) :
    segEval s x b = segEval s x' b := by
  simp only [B2Part.val, segB2Part, evalS_segBuild, Prod.mk.injEq] at h
  cases b
  · exact h.1
  · exact h.2

/-- Number of heavy parts (`w ≥ t`) in `L`. -/
noncomputable def heavyCountB2 (t : ℝ) (L : List (B2Part n)) : ℕ :=
  L.countP (fun p => decide (t ≤ p.w))

lemma heavyCountB2_append (t : ℝ) (L L' : List (B2Part n)) :
    heavyCountB2 t (L ++ L') = heavyCountB2 t L + heavyCountB2 t L' :=
  List.countP_append ..

lemma heavyCountB2_mul_le (t : ℝ) (_ht : 0 ≤ t) (L : List (B2Part n)) :
    (heavyCountB2 t L : ℝ) * t ≤ ((L.map B2Part.w).sum : ℕ) := by
  induction L with
  | nil => simp [heavyCountB2]
  | cons p L ih =>
    simp only [heavyCountB2, List.countP_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.cast_add, Nat.cast_add]
    have hw : (0 : ℝ) ≤ p.w := Nat.cast_nonneg _
    by_cases hp : t ≤ (p.w : ℝ)
    · simp only [hp, decide_true, ↓reduceIte, Nat.cast_one]; nlinarith
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]; nlinarith

/-- Recursive decomposition invariant for a heavy non-degenerate `B₂`-subformula. -/
def DecompOKB2 (t : ℝ) (F : B2Formula n) (L : List (B2Part n)) (pend : Seg n)
    (g : (Fin n → Bool) → Bool) : Prop :=
  (∀ p ∈ L, p.Good t) ∧
  (L.map B2Part.w).sum + segLeaves pend = F.size ∧
  (segLeaves pend : ℝ) < t ∧
  L.length + 2 ≤ 3 * heavyCountB2 t L ∧
  (∀ x, F.eval x = segEval pend x (g x)) ∧
  (∀ x x', (∀ p ∈ L, p.val x = p.val x') → g x = g x')

private lemma decompB2_full (t : ℝ) (ht : 0 < t) (F : B2Formula n) (h1 : t ≤ F.size)
    (h2 : (F.size : ℝ) < 2 * t) :
    ∃ L pend g, DecompOKB2 t F L pend g := by
  refine ⟨[fullB2Part F], [], F.eval, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; exact fullB2Part_good F h2
  · simp [segLeaves, fullB2Part]
  · simp [segLeaves]; exact ht
  · simp [heavyCountB2, fullB2Part, h1]
  · intro x; simp [segEval]
  · intro x x' h
    have hp := h (fullB2Part F) (by simp)
    simp only [B2Part.val, fullB2Part, evalS, Prod.mk.injEq] at hp
    exact hp.1

private lemma decompB2_extend (t : ℝ) (F G S : B2Formula n) (op : Bool → Bool → Bool)
    (hop : IsNonDegenGate op) (hS : (S.size : ℝ) < t) (hsize : F.size = S.size + G.size)
    (heval : ∀ x, F.eval x = op (S.eval x) (G.eval x))
    (L : List (B2Part n)) (pend : Seg n) (g : (Fin n → Bool) → Bool) (hG : DecompOKB2 t G L pend g) :
    ∃ L pend g, DecompOKB2 t F L pend g := by
  obtain ⟨hgood, hsum, hpend, hcnt, hev, hdet⟩ := hG
  set st : SpineStep n := toSpineStep op S
  set s' : Seg n := st :: pend
  have hs'l : segLeaves s' = S.size + segLeaves pend := by
    simp [s', st, segLeaves, sideSize_toSpineStep]
  have hev' : ∀ x, F.eval x = segEval s' x (g x) := by
    intro x
    rw [heval, hev]
    simp only [s', segEval, st, eval_toSpineStep op hop]
  by_cases hclose : t ≤ (segLeaves s' : ℝ)
  · refine ⟨L ++ [segB2Part s'], [], F.eval, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | hp
      · exact hgood p hp
      · subst hp; apply segB2Part_good; rw [hs'l]; push_cast; linarith
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, segLeaves, segB2Part]
      rw [hs'l]; omega
    · simp [segLeaves]; linarith
    · rw [heavyCountB2_append]
      simp only [List.length_append, List.length_singleton]
      have h1 : heavyCountB2 t [segB2Part s'] = 1 := by
        simp [heavyCountB2, segB2Part, hclose]
      omega
    · intro x; simp [segEval]
    · intro x x' h
      have h1 : g x = g x' := hdet x x' (fun p hp => h p (by simp [hp]))
      have h2 := h (segB2Part s') (by simp)
      rw [hev' x, hev' x', h1]
      exact segEval_congr_b2 s' h2 (g x')
  · refine ⟨L, s', g, hgood, ?_, ?_, hcnt, hev', hdet⟩
    · rw [hs'l]; omega
    · exact lt_of_not_ge hclose

private lemma decompB2_branch (t : ℝ) (F G H : B2Formula n) (op : Bool → Bool → Bool)
    (hsize : F.size = G.size + H.size)
    (heval : ∀ x, F.eval x = op (G.eval x) (H.eval x))
    (L1 : List (B2Part n)) (p1 : Seg n) (g1 : (Fin n → Bool) → Bool) (hG : DecompOKB2 t G L1 p1 g1)
    (L2 : List (B2Part n)) (p2 : Seg n) (g2 : (Fin n → Bool) → Bool) (hH : DecompOKB2 t H L2 p2 g2)
    (ht : 0 < t) :
    ∃ L pend g, DecompOKB2 t F L pend g := by
  obtain ⟨hgood1, hsum1, hpend1, hcnt1, hev1, hdet1⟩ := hG
  obtain ⟨hgood2, hsum2, hpend2, hcnt2, hev2, hdet2⟩ := hH
  refine ⟨L1 ++ L2 ++ [segB2Part p1, segB2Part p2], [], F.eval, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hp
    rcases hp with (hp | hp) | hp | hp
    · exact hgood1 p hp
    · exact hgood2 p hp
    · subst hp; apply segB2Part_good; linarith
    · subst hp; apply segB2Part_good; linarith
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, segLeaves, segB2Part]
    omega
  · simp [segLeaves]; exact ht
  · rw [heavyCountB2_append, heavyCountB2_append]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro x; simp [segEval]
  · intro x x' h
    have hGe : G.eval x = G.eval x' := by
      rw [hev1 x, hev1 x', hdet1 x x' (fun p hp => h p (by simp [hp]))]
      exact segEval_congr_b2 p1 (h (segB2Part p1) (by simp)) _
    have hHe : H.eval x = H.eval x' := by
      rw [hev2 x, hev2 x', hdet2 x x' (fun p hp => h p (by simp [hp]))]
      exact segEval_congr_b2 p2 (h (segB2Part p2) (by simp)) _
    rw [heval, heval, hGe, hHe]

theorem decompB2 (t : ℝ) (ht : 1 / 2 < t) :
    ∀ F : B2Formula n, F.NonDegen → t ≤ F.size → ∃ L pend g, DecompOKB2 t F L pend g := by
  have ht0 : 0 < t := by linarith
  intro F
  induction F with
  | lit i pos =>
    intro _ h; apply decompB2_full t ht0 _ h; simp [B2Formula.size]; linarith
  | const b =>
    intro _ h; apply decompB2_full t ht0 _ h; simp [B2Formula.size]; linarith
  | gate op G H ihG ihH =>
    intro hnd h
    rcases hnd with ⟨hop, hndG, hndH⟩
    have hs : (B2Formula.gate op G H).size = G.size + H.size := rfl
    by_cases hG : t ≤ G.size <;> by_cases hH : t ≤ H.size
    · obtain ⟨L1, p1, g1, h1⟩ := ihG hndG hG
      obtain ⟨L2, p2, g2, h2⟩ := ihH hndH hH
      exact decompB2_branch t _ G H op hs (fun _ => rfl) L1 p1 g1 h1 L2 p2 g2 h2 ht0
    · obtain ⟨L1, p1, g1, h1⟩ := ihG hndG hG
      exact decompB2_extend t _ G H (fun s z => op z s) (isNonDegenGate_flip hop)
        (by linarith) (by rw [hs]; ring) (fun _ => rfl) L1 p1 g1 h1
    · obtain ⟨L2, p2, g2, h2⟩ := ihH hndH hH
      exact decompB2_extend t _ H G op hop (by linarith) hs (fun _ => rfl) L2 p2 g2 h2
    · apply decompB2_full t ht0 _ h
      rw [hs]; push_cast; linarith

/-- **Heavy-Cut Decomposition Theorem for Non-Degenerate `B₂`-Formulas**:
cuts any non-degenerate `B₂`-formula `F` with `t ≤ F.size` (`t > 1/2`) into `L.length ≤ 3|F|/t`
parts of leaf weight `< 2t`, each admitting spine multiplicative–additive factorization. -/
theorem cutB2 (t : ℝ) (ht : 1 / 2 < t) (F : B2Formula n) (hnd : F.NonDegen) (hF : t ≤ F.size) :
    ∃ L : List (B2Part n), (∀ p ∈ L, p.Good t) ∧ (L.map B2Part.w).sum = F.size ∧
      (L.length : ℝ) * t ≤ 3 * F.size ∧
      (∀ x x', (∀ p ∈ L, p.val x = p.val x') → F.eval x = F.eval x') := by
  have ht0 : 0 < t := by linarith
  obtain ⟨L, pend, g, hgood, hsum, hpend, hcnt, hev, hdet⟩ := decompB2 t ht F hnd hF
  refine ⟨L ++ [segB2Part pend], ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | hp
    · exact hgood p hp
    · subst hp; apply segB2Part_good; linarith
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, segB2Part]
    omega
  · have h1 := heavyCountB2_mul_le t ht0.le L
    have h2 : ((L.map B2Part.w).sum : ℝ) ≤ F.size := by
      have hle : (L.map B2Part.w).sum ≤ F.size := by omega
      exact_mod_cast hle
    have h3 : ((L.length : ℕ) : ℝ) + 2 ≤ 3 * (heavyCountB2 t L : ℝ) := by exact_mod_cast hcnt
    simp only [List.length_append, List.length_singleton]
    push_cast
    nlinarith
  · intro x x' h
    rw [hev x, hev x', hdet x x' (fun p hp => h p (by simp [hp]))]
    exact segEval_congr_b2 pend (h (segB2Part pend) (by simp)) _

/-- **General `B₂`-Formula Top–Bottom Functional Cut**:
for every `B₂`-formula `F` (possibly containing degenerate gates) and threshold `1/2 < t ≤ F.size`,
`F` factors as `F(x) = H(h₀(x), …, h_{K-1}(x))` over `K` bottom `B₂`-subformulas (or constants) of
leaf size `< 2t` with `1 ≤ K` and `K · t ≤ 6 · F.size`. -/
theorem cutB2_functions (t : ℝ) (ht : 1 / 2 < t) (F : B2Formula n) (hF : t ≤ F.size) :
    ∃ (K : ℕ) (sub : Fin K → B2Formula n ⊕ Bool) (H : (Fin K → Bool) → Bool),
      0 < K ∧ (K : ℝ) * t ≤ 6 * F.size ∧
      (∀ r : Fin K, ∀ G, sub r = .inl G → (G.size : ℝ) < 2 * t) ∧
      (∀ x : Fin n → Bool, F.eval x = H (fun r => evalS (sub r) x)) := by
  set F' := F.prune
  have hF'size : F'.size ≤ F.size := F.size_prune_le
  have hF'sizeR : (F'.size : ℝ) ≤ F.size := by exact_mod_cast hF'size
  have hF'eval : ∀ x, F'.eval x = F.eval x := F.eval_prune
  have hF'nd : F'.NonDegen := F.nonDegen_prune
  by_cases hlt : (F'.size : ℝ) < t
  · refine ⟨1, fun _ => .inl F', fun y => y 0, by omega, ?_, ?_, ?_⟩
    · have ht0 : 0 < t := by linarith
      have hFpos : (0 : ℝ) ≤ F.size := Nat.cast_nonneg _
      push_cast
      nlinarith
    · intro r G hG
      simp only [Sum.inl.injEq] at hG
      subst hG
      linarith
    · intro x
      rw [← hF'eval x]
      rfl
  · have hge : t ≤ (F'.size : ℝ) := le_of_not_gt hlt
    obtain ⟨L, hgood, hsum, hcount, hdet⟩ := cutB2 t ht F' hF'nd hge
    have hLpos : 0 < L.length := by
      rcases Nat.eq_zero_or_pos L.length with h0 | hp
      · exfalso
        have hnil : L = [] := List.length_eq_zero_iff.mp h0
        rw [hnil] at hsum
        simp at hsum
        have := F'.size_pos
        omega
      · exact hp
    set K := 2 * L.length
    let sub : Fin K → B2Formula n ⊕ Bool := fun r =>
      let p := L[r.1 / 2]'(by have hr := r.2; omega)
      if r.1 % 2 = 0 then p.f0 else p.f1
    let H : (Fin K → Bool) → Bool := fun y =>
      if h : ∃ x : Fin n → Bool, (fun r => evalS (sub r) x) = y then
        F.eval (Classical.choose h)
      else
        false
    refine ⟨K, sub, H, by omega, ?_, ?_, ?_⟩
    · have hKt : (K : ℝ) * t = 2 * ((L.length : ℝ) * t) := by
        simp only [K]; push_cast; ring
      linarith
    · intro r G hG
      have hidx : r.1 / 2 < L.length := by have hr := r.2; omega
      have hpGood := hgood L[r.1 / 2] (List.getElem_mem hidx)
      dsimp only [sub] at hG
      split_ifs at hG with hmod
      · have hle := hpGood.1 G hG
        exact lt_of_le_of_lt (by exact_mod_cast hle) hpGood.2.2.2.2.2.1
      · have hle := hpGood.2.1 G hG
        exact lt_of_le_of_lt (by exact_mod_cast hle) hpGood.2.2.2.2.2.1
    · intro x
      have hex : ∃ x' : Fin n → Bool, (fun r => evalS (sub r) x') = (fun r => evalS (sub r) x) :=
        ⟨x, rfl⟩
      dsimp only [H]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      set x' := Classical.choose hex
      have hx' : (fun r => evalS (sub r) x') = (fun r => evalS (sub r) x) :=
        Classical.choose_spec hex
      rw [← hF'eval x, ← hF'eval x']
      apply hdet
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have h0 := congrFun hx' ⟨2 * i, by omega⟩
      have h1 := congrFun hx' ⟨2 * i + 1, by omega⟩
      have hd0 : (2 * i) / 2 = i := Nat.mul_div_right i (by omega)
      have hd1 : (2 * i + 1) / 2 = i := by omega
      have hm0 : (2 * i) % 2 = 0 := by omega
      have hm1 : (2 * i + 1) % 2 ≠ 0 := by omega
      dsimp only [sub] at h0 h1
      simp only [hd0, hm0, ↓reduceIte] at h0
      simp only [hd1, hm1, ↓reduceIte] at h1
      simp only [B2Part.val, Prod.mk.injEq]
      exact ⟨h0.symm, h1.symm⟩

end CutDecomposition

/-! ### Four-letter random indicator polynomials from `(P₀, Δ, Φ)` -/

/-- Bijection between `(b₀, b₁) ∈ Bool × Bool` and `Fin 4`:
* `(false, false) ↦ 0` (constant `0`)
* `(true, true)   ↦ 1` (constant `1`)
* `(false, true)  ↦ 2` (identity `id`)
* `(true, false)  ↦ 3` (negation `neg`). -/
def code4 (b0 b1 : Bool) : Fin 4 :=
  match b0, b1 with
  | false, false => 0
  | true, true => 1
  | false, true => 2
  | true, false => 3

lemma code4_inj {a0 a1 b0 b1 : Bool} (h : code4 a0 a1 = code4 b0 b1) :
    a0 = b0 ∧ a1 = b1 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp_all [code4]

/-- Four-letter indicator polynomials over `K` from `(p₀, d, ph)`. -/
def ind4Poly {K : Type} [CommRing K] (p0 d ph : K) : Fin 4 → K
  | ⟨0, _⟩ => 1 - p0 - d * (1 - ph)
  | ⟨1, _⟩ => p0 - d * ph
  | ⟨2, _⟩ => d * (1 - ph)
  | ⟨_ + 3, _⟩ => d * ph

/-- Random `Fin 4` indicator family built from independent probabilistic polynomials
`P0`, `PDelta`, `PPhi` for `g_x(0)`, `Δ(x)`, and `Φ(x)`:
`1 - P₀ - Δ(1 - Φ)`, `P₀ - Δ Φ`, `Δ(1 - Φ)`, `Δ Φ`. -/
noncomputable def rind4 {R : Type} [CommRing R] {n : ℕ}
    (P0 PDelta PPhi : ProbPoly R n) : RInd R n (Fin 4) where
  Ω := P0.Ω × PDelta.Ω × PPhi.Ω
  Y := fun ω => ind4Poly (P0.poly ω.1) (PDelta.poly ω.2.1) (PPhi.poly ω.2.2)

/-- Correctness, error (`3ε`), and degree (`max(W₀, W_Δ + W_Φ) ≤ W`) of `rind4` over every
commutative ring `R`. -/
lemma rind4_good {R : Type} [CommRing R] {n : ℕ}
    (P0 PDelta PPhi : ProbPoly R n) (g0 g1 gDelta gPhi : (Fin n → Bool) → Bool)
    (hfact : ∀ x, if gDelta x then (g0 x = gPhi x ∧ g1 x = !(gPhi x)) else g1 x = g0 x)
    (ε W WDelta WPhi : ℝ)
    (h0 : P0.Computes g0 ε) (hD : PDelta.Computes gDelta ε) (hP : PPhi.Computes gPhi ε)
    (hd0 : (P0.degree : ℝ) ≤ W)
    (hdD : (PDelta.degree : ℝ) ≤ WDelta) (hdP : (PPhi.degree : ℝ) ≤ WPhi)
    (hsumW : WDelta + WPhi ≤ W) (hW0 : 0 ≤ W) (_hWD0 : 0 ≤ WDelta) (hWP0 : 0 ≤ WPhi) :
    (rind4 P0 PDelta PPhi).Good (fun x => code4 (g0 x) (g1 x)) (3 * ε) W := by
  constructor
  · intro x
    set B0 : Finset P0.Ω := univ.filter (fun ω =>
      MvPolynomial.eval (fun i => bit R (x i)) (P0.poly ω) ≠ bit R (g0 x)) with hB0
    set BD : Finset PDelta.Ω := univ.filter (fun ω =>
      MvPolynomial.eval (fun i => bit R (x i)) (PDelta.poly ω) ≠ bit R (gDelta x)) with hBD
    set BP : Finset PPhi.Ω := univ.filter (fun ω =>
      MvPolynomial.eval (fun i => bit R (x i)) (PPhi.poly ω) ≠ bit R (gPhi x)) with hBP
    set U0 : Finset (P0.Ω × PDelta.Ω × PPhi.Ω) :=
      B0 ×ˢ ((univ : Finset PDelta.Ω) ×ˢ (univ : Finset PPhi.Ω))
    set UD : Finset (P0.Ω × PDelta.Ω × PPhi.Ω) :=
      (univ : Finset P0.Ω) ×ˢ (BD ×ˢ (univ : Finset PPhi.Ω))
    set UP : Finset (P0.Ω × PDelta.Ω × PPhi.Ω) :=
      (univ : Finset P0.Ω) ×ˢ ((univ : Finset PDelta.Ω) ×ˢ BP)
    have hUcard : (U0 ∪ (UD ∪ UP)).card ≤
        B0.card * (Fintype.card PDelta.Ω * Fintype.card PPhi.Ω) +
        (Fintype.card P0.Ω * (BD.card * Fintype.card PPhi.Ω) +
         Fintype.card P0.Ω * (Fintype.card PDelta.Ω * BP.card)) := by
      have hu1 := Finset.card_union_le U0 (UD ∪ UP)
      have hu2 := Finset.card_union_le UD UP
      have hc0 : U0.card = B0.card * (Fintype.card PDelta.Ω * Fintype.card PPhi.Ω) := by
        simp [U0, card_product]
      have hcD : UD.card = Fintype.card P0.Ω * (BD.card * Fintype.card PPhi.Ω) := by
        simp [UD, card_product]
      have hcP : UP.card = Fintype.card P0.Ω * (Fintype.card PDelta.Ω * BP.card) := by
        simp [UP, card_product]
      omega
    have hsub : univ.filter (fun ω : P0.Ω × PDelta.Ω × PPhi.Ω => ∃ a,
        MvPolynomial.eval (fun i => bit R (x i))
          (ind4Poly (P0.poly ω.1) (PDelta.poly ω.2.1) (PPhi.poly ω.2.2) a) ≠
        bit R (@decide (code4 (g0 x) (g1 x) = a) (Classical.propDecidable _))) ⊆
        U0 ∪ (UD ∪ UP) := by
      intro ω hω
      rw [mem_filter] at hω
      have hω2 := hω.2
      rcases ω with ⟨ω0, ωD, ωP⟩
      by_cases e0 : MvPolynomial.eval (fun i => bit R (x i)) (P0.poly ω0) = bit R (g0 x)
      · by_cases eD : MvPolynomial.eval (fun i => bit R (x i)) (PDelta.poly ωD) = bit R (gDelta x)
        · by_cases eP : MvPolynomial.eval (fun i => bit R (x i)) (PPhi.poly ωP) = bit R (gPhi x)
          · exfalso
            obtain ⟨a, ha⟩ := hω2
            apply ha
            have hf := hfact x
            fin_cases a <;>
              simp only [ind4Poly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                map_sub, map_mul, map_one, e0, eD, eP] <;>
              cases hgD : gDelta x <;> cases hg0 : g0 x <;>
              cases hg1 : g1 x <;> cases hgP : gPhi x <;>
              simp_all [code4, bit]
          · exact mem_union_right _ (mem_union_right _
              (mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, by simp [hBP, eP]⟩⟩))
        · exact mem_union_right _ (mem_union_left _
            (mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨by simp [hBD, eD], mem_univ _⟩⟩))
      · exact mem_union_left _
          (mem_product.mpr ⟨by simp [hB0, e0], mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩)
    have hc : ((rind4 P0 PDelta PPhi).bad (fun x => code4 (g0 x) (g1 x)) x).card ≤
        B0.card * (Fintype.card PDelta.Ω * Fintype.card PPhi.Ω) +
        (Fintype.card P0.Ω * (BD.card * Fintype.card PPhi.Ω) +
         Fintype.card P0.Ω * (Fintype.card PDelta.Ω * BP.card)) := by
      dsimp only [RInd.bad, rind4]
      convert (Finset.card_le_card hsub).trans hUcard
    have hb0 : (B0.card : ℝ) ≤ ε * Fintype.card P0.Ω := h0 x
    have hbD : (BD.card : ℝ) ≤ ε * Fintype.card PDelta.Ω := hD x
    have hbP : (BP.card : ℝ) ≤ ε * Fintype.card PPhi.Ω := hP x
    have hcard_nat : Fintype.card (rind4 P0 PDelta PPhi).Ω =
        Fintype.card P0.Ω * (Fintype.card PDelta.Ω * Fintype.card PPhi.Ω) :=
      (Fintype.card_prod P0.Ω (PDelta.Ω × PPhi.Ω)).trans
        (congrArg (Fintype.card P0.Ω * ·) (Fintype.card_prod PDelta.Ω PPhi.Ω))
    have hcard : (Fintype.card (rind4 P0 PDelta PPhi).Ω : ℝ) =
        (Fintype.card P0.Ω : ℝ) * ((Fintype.card PDelta.Ω : ℝ) * (Fintype.card PPhi.Ω : ℝ)) := by
      exact_mod_cast hcard_nat
    rw [hcard]
    calc (((rind4 P0 PDelta PPhi).bad (fun x => code4 (g0 x) (g1 x)) x).card : ℝ)
        ≤ (B0.card : ℝ) * ((Fintype.card PDelta.Ω : ℝ) * Fintype.card PPhi.Ω) +
          ((Fintype.card P0.Ω : ℝ) * ((BD.card : ℝ) * Fintype.card PPhi.Ω) +
           (Fintype.card P0.Ω : ℝ) * ((Fintype.card PDelta.Ω : ℝ) * BP.card)) := by
          exact_mod_cast hc
      _ ≤ (ε * Fintype.card P0.Ω) * ((Fintype.card PDelta.Ω : ℝ) * Fintype.card PPhi.Ω) +
          ((Fintype.card P0.Ω : ℝ) * ((ε * Fintype.card PDelta.Ω) * Fintype.card PPhi.Ω) +
           (Fintype.card P0.Ω : ℝ) * ((Fintype.card PDelta.Ω : ℝ) * (ε * Fintype.card PPhi.Ω))) := by
          gcongr
      _ = 3 * ε * ((Fintype.card P0.Ω : ℝ) *
          ((Fintype.card PDelta.Ω : ℝ) * (Fintype.card PPhi.Ω : ℝ))) := by
          ring
  · intro ω a
    set p0 := P0.poly ω.1
    set d := PDelta.poly ω.2.1
    set ph := PPhi.poly ω.2.2
    have dp0 : (p0.totalDegree : ℝ) ≤ W :=
      le_trans (by exact_mod_cast P0.totalDegree_le_degree ω.1) hd0
    have dd : (d.totalDegree : ℝ) ≤ WDelta :=
      le_trans (by exact_mod_cast PDelta.totalDegree_le_degree ω.2.1) hdD
    have dph : (ph.totalDegree : ℝ) ≤ WPhi :=
      le_trans (by exact_mod_cast PPhi.totalDegree_le_degree ω.2.2) hdP
    have d1ph : ((1 - ph).totalDegree : ℝ) ≤ WPhi := by
      have hsub := totalDegree_sub (1 : MvPolynomial (Fin n) R) ph
      rw [totalDegree_one] at hsub
      have hcast : ((1 - ph).totalDegree : ℝ) ≤ max 0 (ph.totalDegree : ℝ) := by
        exact_mod_cast hsub
      exact hcast.trans (max_le hWP0 dph)
    have dd1ph : ((d * (1 - ph)).totalDegree : ℝ) ≤ W := by
      have hmul : ((d * (1 - ph)).totalDegree : ℝ) ≤ (d.totalDegree : ℝ) + (1 - ph).totalDegree := by
        exact_mod_cast totalDegree_mul d (1 - ph)
      linarith
    have ddph : ((d * ph).totalDegree : ℝ) ≤ W := by
      have hmul : ((d * ph).totalDegree : ℝ) ≤ (d.totalDegree : ℝ) + ph.totalDegree := by
        exact_mod_cast totalDegree_mul d ph
      linarith
    change ((ind4Poly p0 d ph a).totalDegree : ℝ) ≤ W
    fin_cases a
    · simp only [Fin.zero_eta, ind4Poly]
      have hs1 : ((1 - p0 - d * (1 - ph)).totalDegree : ℝ) ≤
          max ((1 - p0).totalDegree : ℝ) ((d * (1 - ph)).totalDegree : ℝ) := by
        exact_mod_cast totalDegree_sub (1 - p0) (d * (1 - ph))
      have hs0 : ((1 - p0).totalDegree : ℝ) ≤ W := by
        have hsub := totalDegree_sub (1 : MvPolynomial (Fin n) R) p0
        rw [totalDegree_one] at hsub
        have hcast : ((1 - p0).totalDegree : ℝ) ≤ max 0 (p0.totalDegree : ℝ) := by
          exact_mod_cast hsub
        exact hcast.trans (max_le hW0 dp0)
      exact hs1.trans (max_le hs0 dd1ph)
    · simp only [Fin.mk_one, ind4Poly]
      have hs1 : ((p0 - d * ph).totalDegree : ℝ) ≤
          max (p0.totalDegree : ℝ) ((d * ph).totalDegree : ℝ) := by
        exact_mod_cast totalDegree_sub p0 (d * ph)
      exact hs1.trans (max_le dp0 ddph)
    · simpa [ind4Poly] using dd1ph
    · simpa [ind4Poly] using ddph

end TruthMines.Results.FullBasisFormulaDegree
