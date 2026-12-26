/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset

/-!
# Statements for Three-Agent `(12 / 13)`-Maximin-Share Fair Division

Declares the additive indivisible-goods MMS model, the 27-atom symmetry-broken
counterexample space (`IsSymHardTensor27Goods`), the exact integer Motzkin
proof-tree verifier (`ProofNode`, `checkRootProof`), and the four main claims.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.ThreeAgentMMS

/-- An ordered `n`-partition of the finite item set `M` into `n` pairwise disjoint bundles whose
union is all of `M`. -/
def IsPartition {M : Type*} [Fintype M] [DecidableEq M] (n : ℕ) (P : Fin n → Finset M) : Prop :=
  (∀ i j : Fin n, i ≠ j → Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = Finset.univ

instance instDecidableIsPartition {M : Type*} [Fintype M] [DecidableEq M]
    (n : ℕ) (P : Fin n → Finset M) : Decidable (IsPartition n P) := by
  unfold IsPartition
  infer_instance

/-- The trivial `n`-partition (`n > 0`) placing all items in bundle `0` and `∅` elsewhere. -/
def trivialPartition {M : Type*} [Fintype M] {n : ℕ} (hn : 0 < n) : Fin n → Finset M :=
  fun i => if i = ⟨0, hn⟩ then Finset.univ else ∅

lemma isPartition_trivialPartition {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 0 < n) : IsPartition n (trivialPartition (M := M) hn) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · simp only [trivialPartition]
    split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, trivialPartition]
    exact ⟨⟨0, hn⟩, by simp⟩

/-- The finite set of all `n`-partitions of `M`. -/
def partitionsFinset (M : Type*) [Fintype M] [DecidableEq M] (n : ℕ) :
    Finset (Fin n → Finset M) :=
  Finset.univ.filter (IsPartition n)

@[simp]
lemma mem_partitionsFinset {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} {P : Fin n → Finset M} :
    P ∈ partitionsFinset M n ↔ IsPartition n P := by
  simp [partitionsFinset]

lemma partitionsFinset_nonempty (M : Type*) [Fintype M] [DecidableEq M]
    {n : ℕ} (hn : 0 < n) : (partitionsFinset M n).Nonempty :=
  ⟨trivialPartition hn, mem_partitionsFinset.mpr (isPartition_trivialPartition hn)⟩

/-- Additive valuation of bundle `S ⊆ M` under `v : M → ℝ`. -/
def bundleVal {M : Type*} (v : M → ℝ) (S : Finset M) : ℝ :=
  ∑ e ∈ S, v e

/-- Minimum bundle value in an `n`-partition `P` (`n > 0`). -/
def minBundleVal {M : Type*} (v : M → ℝ) {n : ℕ} (hn : 0 < n) (P : Fin n → Finset M) : ℝ :=
  (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun k => bundleVal v (P k))

/-- Budish's (2011) maximin share of valuation `v` among `n` equal-entitlement agents. -/
def maximinShare {M : Type*} [Fintype M] [DecidableEq M] (n : ℕ) (v : M → ℝ) : ℝ :=
  if hn : 0 < n then
    (partitionsFinset M n).sup' (partitionsFinset_nonempty M hn) (minBundleVal v hn)
  else 0

/-- An allocation `A` achieves simultaneous `α`-MMS for `n` agents. -/
def IsAlphaMMSGoods {M : Type*} [Fintype M] [DecidableEq M]
    {n : ℕ} (α : ℝ) (v : Fin n → M → ℝ) (A : Fin n → Finset M) : Prop :=
  IsPartition n A ∧ ∀ i : Fin n, α * maximinShare n (v i) ≤ bundleVal (v i) (A i)

/-- Universal existence of `α`-maximin-share (`α`-MMS) allocations for three agents with
nonnegative additive valuations over every finite set of indivisible goods `M`. -/
def ThreeAgentAdditiveGoodsMMS (α : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M] (v : Fin 3 → M → ℝ),
    (∀ (i : Fin 3) (e : M), 0 ≤ v i e) →
    ∃ A : Fin 3 → Finset M, IsAlphaMMSGoods α v A

abbrev Atom27 : Type := Fin 3 × Fin 3 × Fin 3

/-- Agent `i`'s coordinate projection `(r, c, l) ↦ r` (`i = 0`), `c` (`i = 1`), or `l` (`i = 2`). -/
def atomCoord (i : Fin 3) (idx : Atom27) : Fin 3 :=
  match i with
  | 0 => idx.1
  | 1 => idx.2.1
  | 2 => idx.2.2

def atomSlice (i : Fin 3) (k : Fin 3) : Finset Atom27 :=
  Finset.univ.filter (fun idx => atomCoord i idx = k)

def IsUnitSliceTensor27 (w : Fin 3 → Atom27 → ℝ) : Prop :=
  (∀ (i : Fin 3) (idx : Atom27), 0 ≤ w i idx) ∧
  (∀ (i k : Fin 3), bundleVal (w i) (atomSlice i k) = 1)

structure IsSymHardTensor27Goods (α : ℝ) (w : Fin 3 → Atom27 → ℝ) : Prop where
  unitSlice : IsUnitSliceTensor27 w
  singleton_lt : ∀ (i : Fin 3) (idx : Atom27), w i idx < α
  hardSlice_lt : ∀ (d j : Fin 3), d ≠ j →
    bundleVal (w j) (atomSlice d 1) < α ∧ bundleVal (w j) (atomSlice d 2) < α
  apex_01 : w 1 (0, 0, 0) ≤ w 0 (0, 0, 0)
  apex_12 : w 2 (0, 0, 0) ≤ w 1 (0, 0, 0)
  slice_sym0 : bundleVal (w 1) (atomSlice 0 2) ≤ bundleVal (w 1) (atomSlice 0 1)
  slice_sym1 : bundleVal (w 2) (atomSlice 1 2) ≤ bundleVal (w 2) (atomSlice 1 1)
  slice_sym2 : bundleVal (w 0) (atomSlice 2 2) ≤ bundleVal (w 0) (atomSlice 2 1)
  no_partition : ¬ ∃ Q : Fin 3 → Finset Atom27,
    IsPartition 3 Q ∧ ∀ i : Fin 3, α ≤ bundleVal (w i) (Q i)

def atomToFin27 (idx : Atom27) : Fin 27 :=
  ⟨9 * idx.1.val + 3 * idx.2.1.val + idx.2.2.val, by omega⟩

def fin27ToAtom (a : Fin 27) : Atom27 :=
  (⟨a.val / 9, by omega⟩, ⟨(a.val / 3) % 3, by omega⟩, ⟨a.val % 3, by omega⟩)

def varToFin81 (p : Fin 3 × Atom27) : Fin 81 :=
  ⟨27 * p.1.val + (atomToFin27 p.2).val, by omega⟩

def fin81ToVar (k : Fin 81) : Fin 3 × Atom27 :=
  (⟨k.val / 27, by omega⟩, fin27ToAtom ⟨k.val % 27, by omega⟩)

structure ExactRow where
  coeff : Fin 81 → ℤ
  rhsNum : ℤ
  isStrict : Bool

def singletonRow (k : Fin 81) (rhs : ℤ) (strict : Bool) : ExactRow where
  coeff x := if x = k then 1 else 0
  rhsNum := rhs
  isStrict := strict

def diffVarRow (kPos kNeg : Fin 81) : ExactRow where
  coeff x := (if x = kPos then 1 else 0) - (if x = kNeg then 1 else 0)
  rhsNum := 0
  isStrict := false

def bundleRow (i : Fin 3) (S : Finset Atom27) (sign rhs : ℤ) (strict : Bool) : ExactRow where
  coeff k := if (fin81ToVar k).1 = i ∧ (fin81ToVar k).2 ∈ S then sign else 0
  rhsNum := rhs
  isStrict := strict

def diffSliceRow (d j : Fin 3) : ExactRow where
  coeff k :=
    (if (fin81ToVar k).1 = j ∧ (fin81ToVar k).2 ∈ atomSlice d 2 then 1 else 0) -
    (if (fin81ToVar k).1 = j ∧ (fin81ToVar k).2 ∈ atomSlice d 1 then 1 else 0)
  rhsNum := 0
  isStrict := false

def buildRootRows (num den : ℕ) : List ExactRow :=
  let rSingle := (List.finRange 81).map (fun k => singletonRow k (num : ℤ) true)
  let rSlices := ([(0 : Fin 3), 1, 2]).flatMap (fun i =>
    ([(0 : Fin 3), 1, 2]).flatMap (fun s =>
      [bundleRow i (atomSlice i s) 1 (den : ℤ) false,
       bundleRow i (atomSlice i s) (-1) (-(den : ℤ)) false]))
  let rHard := ([(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] : List (Fin 3 × Fin 3)).flatMap
    (fun p => ([(1 : Fin 3), 2]).map (fun s => bundleRow p.2 (atomSlice p.1 s) 1 (num : ℤ) true))
  let rSym := [
    diffVarRow ⟨27, by decide⟩ ⟨0, by decide⟩,
    diffVarRow ⟨54, by decide⟩ ⟨27, by decide⟩,
    diffSliceRow 0 1,
    diffSliceRow 1 2,
    diffSliceRow 2 0
  ]
  rSingle ++ rSlices ++ rHard ++ rSym

def maskFinset (mask : ℕ) : Finset Atom27 :=
  Finset.univ.filter (fun idx => mask.testBit (atomToFin27 idx).val)

def otherAgents (i1 : Fin 3) : Fin 3 × Fin 3 :=
  match i1 with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

def checkCnCMask (i1 sk : Fin 3) (mask : ℕ) : Bool :=
  (0 < mask) && (mask < 2 ^ 27) &&
    (List.finRange 27).all (fun a => !mask.testBit a.val || decide (atomCoord i1 (fin27ToAtom a) = sk))

def checkPartMasks (q0 q1 q2 : ℕ) : Bool :=
  (q0 < 2 ^ 27) && (q1 < 2 ^ 27) && (q2 < 2 ^ 27) &&
    (List.finRange 27).all (fun a =>
      decide (((if q0.testBit a.val then 1 else 0) +
               (if q1.testBit a.val then 1 else 0) +
               (if q2.testBit a.val then 1 else 0) : ℕ) = 1))

inductive ProofNode where
  | leaf (terms : List (ℕ × ℕ))
  | splitCnC (i1 sk : Fin 3) (mask : ℕ) (childL childH : ProofNode)
  | splitPart (q0 q1 q2 : ℕ) (c0 c1 c2 : ProofNode)

def prevLt (prevOpt : Option ℕ) (rIdx : ℕ) : Bool :=
  match prevOpt with
  | none => true
  | some prev => decide (prev < rIdx)

def resolveTerms (rows : List ExactRow) : Option ℕ → List (ℕ × ℕ) → Option (List (ExactRow × ℕ))
  | _, [] => some []
  | prevOpt, (rIdx, mult) :: tl =>
      if mult = 0 then none
      else if !(prevLt prevOpt rIdx) then none
      else
        match rows[rIdx]? with
        | none => none
        | some row =>
            match resolveTerms rows (some rIdx) tl with
            | none => none
            | some rest => some ((row, mult) :: rest)

def rhsSum : List (ExactRow × ℕ) → ℤ
  | [] => 0
  | (row, mult) :: tl => (mult : ℤ) * row.rhsNum + rhsSum tl

def colSum (k : Fin 81) : List (ExactRow × ℕ) → ℤ
  | [] => 0
  | (row, mult) :: tl => (mult : ℤ) * row.coeff k + colSum k tl

def checkLeaf (rows : List ExactRow) (terms : List (ℕ × ℕ)) : Bool :=
  if terms.isEmpty then false
  else
    match resolveTerms rows none terms with
    | none => false
    | some resolved =>
        resolved.any (fun p => p.1.isStrict) &&
        decide (rhsSum resolved ≤ 0) &&
        (List.finRange 81).all (fun k => decide (0 ≤ colSum k resolved))

def checkProofNode (num den : ℕ) : List ExactRow → ProofNode → Bool
  | rows, ProofNode.leaf terms =>
      checkLeaf rows terms
  | rows, ProofNode.splitCnC i1 sk mask childL childH =>
      let j1 := (otherAgents i1).1
      let j2 := (otherAgents i1).2
      let S := maskFinset mask
      let hiNum : ℤ := 3 * (den : ℤ) - 2 * (num : ℤ)
      let rowsL := rows ++ [bundleRow j1 S 1 (num : ℤ) true, bundleRow j2 S 1 (num : ℤ) true]
      let rowsH := rows ++ [bundleRow j1 S (-1) (-hiNum) true, bundleRow j2 S (-1) (-hiNum) true]
      checkCnCMask i1 sk mask &&
      checkProofNode num den rowsL childL &&
      checkProofNode num den rowsH childH
  | rows, ProofNode.splitPart q0 q1 q2 c0 c1 c2 =>
      checkPartMasks q0 q1 q2 &&
      checkProofNode num den (rows ++ [bundleRow 0 (maskFinset q0) 1 (num : ℤ) true]) c0 &&
      checkProofNode num den (rows ++ [bundleRow 1 (maskFinset q1) 1 (num : ℤ) true]) c1 &&
      checkProofNode num den (rows ++ [bundleRow 2 (maskFinset q2) 1 (num : ℤ) true]) c2

def checkRootProof (num den : ℕ) (tree : ProofNode) : Bool :=
  decide (0 < num) && decide (num ≤ den) && checkProofNode num den (buildRootRows num den) tree

def Claim.checkRootProof_sound : Prop :=
  ∀ {num den : ℕ} {tree : ProofNode},
    checkRootProof num den tree = true →
    ¬ ∃ w : Fin 3 → Atom27 → ℝ, IsSymHardTensor27Goods ((num : ℝ) / (den : ℝ)) w

def Claim.threeAgentAdditiveGoodsMMS_of_certifiedProofTree : Prop :=
  ∀ {num den : ℕ},
    (∃ tree : ProofNode, checkRootProof num den tree = true) →
    ThreeAgentAdditiveGoodsMMS ((num : ℝ) / (den : ℝ))

def Claim.threeAgentAdditiveGoodsMMS_twelve_thirteenths : Prop :=
  (∃ tree : ProofNode, checkRootProof 12 13 tree = true) →
    ThreeAgentAdditiveGoodsMMS ((12 : ℝ) / 13)

def Claim.eleven_twelfths_lt_twelve_thirteenths : Prop :=
  ((11 : ℝ) / 12) < (12 : ℝ) / 13

end TruthMines.Results.ThreeAgentMMS
