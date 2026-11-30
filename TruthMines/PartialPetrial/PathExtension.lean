import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corank coefficients of a subcubic tree and its path extensions

The two-state polynomial recurrence comes from diagonal perturbations over
GF(2). The accompanying research note proves its connection to matrix corank.
-/

namespace TruthMines.PartialPetrial

inductive BinaryTree where
  | leaf
  | unary (child : BinaryTree)
  | fork (left right : BinaryTree)

namespace BinaryTree

def order : BinaryTree → ℕ
  | .leaf => 1
  | .unary t => t.order + 1
  | .fork t u => t.order + u.order + 1

def extend : ℕ → BinaryTree → BinaryTree
  | 0, t => t
  | n + 1, t => extend n (.unary t)

theorem order_extend (n : ℕ) (t : BinaryTree) : (extend n t).order = t.order + n := by
  induction n generalizing t with
  | zero => simp [extend]
  | succ n ih => rw [extend, ih, order]; omega

end BinaryTree

open TruthMines.PartialPetrial.BinaryTree

private def coeff (p : List ℕ) (k : ℕ) : ℕ := p[k]?.getD 0

@[simp] private theorem coeff_nil (k : ℕ) : coeff [] k = 0 := by
  cases k <;> rfl

@[simp] private theorem coeff_zero (a : ℕ) (p : List ℕ) :
    coeff (a :: p) 0 = a := rfl

@[simp] private theorem coeff_succ (a : ℕ) (p : List ℕ) (k : ℕ) :
    coeff (a :: p) (k + 1) = coeff p k := rfl

private def add : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

private def scale (a : ℕ) (p : List ℕ) : List ℕ := p.map (a * ·)

private def mul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

private theorem coeff_add (p q : List ℕ) (k : ℕ) :
    coeff (add p q) k = coeff p k + coeff q k := by
  induction p generalizing q k with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => cases k <;> simp [add, ih]

private theorem coeff_scale (a : ℕ) (p : List ℕ) (k : ℕ) :
    coeff (scale a p) k = a * coeff p k := by
  induction p generalizing k with
  | nil => simp [scale]
  | cons b p ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

/-- The first polynomial counts perturbations whose kernel vanishes at the root.
The second counts the other perturbations with one fewer power of the variable. -/
private def states : BinaryTree → List ℕ × List ℕ
  | .leaf => ([1], [1])
  | .unary t =>
    let (n, h) := states t
    (add n (scale 2 h), n)
  | .fork t u =>
    let (n, h) := states t
    let (m, j) := states u
    let inactive := mul n m
    let active := add (add (mul n j) (mul h m)) (0 :: mul h j)
    (add inactive (scale 2 active), inactive)

/-- Coefficient of corank k as computed by the two-state recurrence. -/
def corankCoeff (t : BinaryTree) (k : ℕ) : ℕ :=
  let (n, h) := states t
  coeff (add n (0 :: h)) k

theorem corankCoeff_two_leaves (t : BinaryTree) (k : ℕ) :
    corankCoeff (.unary (.unary t)) k =
      corankCoeff (.unary t) k + 2 * corankCoeff t k := by
  unfold corankCoeff
  simp only [states]
  cases states t
  cases k <;> simp [coeff_add, coeff_scale]
  all_goals ring

private def pathWeights : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := pathWeights n
    (a + b, 2 * a)

private theorem pathWeights_bounds (n : ℕ) :
    0 < (pathWeights n).1 ∧ (pathWeights n).2 ≤ 2 * (pathWeights n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases h : pathWeights n with
    | mk a b =>
      simp only [pathWeights, h] at ih ⊢
      omega

private theorem corankCoeff_extend (n : ℕ) (t : BinaryTree) (k : ℕ) :
    corankCoeff (extend n (.unary t)) k =
      (pathWeights n).1 * corankCoeff (.unary t) k +
        (pathWeights n).2 * corankCoeff t k := by
  induction n generalizing t with
  | zero => simp [extend, pathWeights]
  | succ n ih =>
    rw [extend, ih, corankCoeff_two_leaves]
    cases h : pathWeights n
    simp only [pathWeights, h]
    ring

private def edge : BinaryTree := .unary .leaf

/-- AFTD's tree after deleting vertices 26, 27, and 33, then rooting at 19.
The root is attached by a single edge to this 32-vertex tree. -/
def witnessWithoutLeaf : BinaryTree :=
  let at0 := fork (fork (fork edge edge) leaf) edge
  let at4 := fork edge (fork (fork edge edge) leaf)
  let at6 := fork leaf (fork edge leaf)
  let at2 := fork (fork at0 at4) at6
  fork (fork at2 leaf) leaf

def witness : BinaryTree := .unary witnessWithoutLeaf

theorem witness_extension_order (n : ℕ) : (extend n witness).order = 33 + n := by
  rw [BinaryTree.order_extend]
  rfl

theorem witness_coefficients :
    corankCoeff witness 6 = 1844736 ∧ corankCoeff witness 7 = 15104 ∧
      corankCoeff witness 8 = 128 := by decide

theorem witness_without_leaf_coefficients :
    corankCoeff witnessWithoutLeaf 6 = 346176 ∧ corankCoeff witnessWithoutLeaf 7 = 704 ∧
      corankCoeff witnessWithoutLeaf 8 = 0 := by decide

private theorem weighted_coefficients_fail (a b : ℕ) (ha : 0 < a) (hb : b ≤ 2 * a) :
    (a * 15104 + b * 704)^2 < (a * 1844736 + b * 346176) * (a * 128) := by
  have hbb : b * b ≤ 2 * (a * b) := calc
    _ ≤ (2 * a) * b := Nat.mul_le_mul_right b hb
    _ = _ := by ring
  have haa : 0 < a * a := Nat.mul_pos ha ha
  nlinarith only [hbb, haa, Nat.zero_le (a * b)]

theorem witness_extension_not_log_concave (n : ℕ) :
    corankCoeff (extend n witness) 7 ^ 2 <
      corankCoeff (extend n witness) 6 * corankCoeff (extend n witness) 8 := by
  obtain ⟨ha, hb⟩ := pathWeights_bounds n
  have h (k : ℕ) := corankCoeff_extend n witnessWithoutLeaf k
  change corankCoeff (extend n (.unary witnessWithoutLeaf)) 7 ^ 2 <
    corankCoeff (extend n (.unary witnessWithoutLeaf)) 6 *
      corankCoeff (extend n (.unary witnessWithoutLeaf)) 8
  rw [h 7, h 6, h 8]
  obtain ⟨h6, h7, h8⟩ := witness_coefficients
  obtain ⟨h6', h7', h8'⟩ := witness_without_leaf_coefficients
  rw [← witness, h6, h7, h8, h6', h7', h8']
  simpa using weighted_coefficients_fail _ _ ha hb

private def symmetricBranch : BinaryTree := fork edge (fork leaf (fork edge edge))

private def symmetricWitnessWithoutLeaf : BinaryTree :=
  unary (fork edge (fork leaf (fork edge (fork symmetricBranch symmetricBranch))))

/-- Three identical ten-vertex branches joined at a center, rooted at a terminal leaf. -/
def symmetricWitness : BinaryTree := unary symmetricWitnessWithoutLeaf

theorem symmetric_witness_extension_order (n : ℕ) :
    (extend n symmetricWitness).order = 31 + n := by
  rw [BinaryTree.order_extend]
  rfl

private theorem symmetric_witness_coefficients :
    corankCoeff symmetricWitness 5 = 1274976 ∧ corankCoeff symmetricWitness 6 = 8416 ∧
      corankCoeff symmetricWitness 7 = 64 := by decide

private theorem symmetric_witness_without_leaf_coefficients :
    corankCoeff symmetricWitnessWithoutLeaf 5 = 742144 ∧
      corankCoeff symmetricWitnessWithoutLeaf 6 = 7136 ∧
      corankCoeff symmetricWitnessWithoutLeaf 7 = 64 := by decide

private theorem symmetric_weighted_coefficients_fail (a b : ℕ) (ha : 0 < a)
    (hb : b ≤ 2 * a) :
    (a * 8416 + b * 7136)^2 <
      (a * 1274976 + b * 742144) * (a * 64 + b * 64) := by
  have hbb : b * b ≤ 2 * (a * b) := calc
    _ ≤ (2 * a) * b := Nat.mul_le_mul_right b hb
    _ = _ := by ring
  have haa : 0 < a * a := Nat.mul_pos ha ha
  nlinarith only [hbb, haa, Nat.zero_le (a * b)]

theorem symmetric_witness_extension_not_log_concave (n : ℕ) :
    corankCoeff (extend n symmetricWitness) 6 ^ 2 <
      corankCoeff (extend n symmetricWitness) 5 * corankCoeff (extend n symmetricWitness) 7 := by
  obtain ⟨ha, hb⟩ := pathWeights_bounds n
  have h (k : ℕ) := corankCoeff_extend n symmetricWitnessWithoutLeaf k
  change corankCoeff (extend n (.unary symmetricWitnessWithoutLeaf)) 6 ^ 2 <
    corankCoeff (extend n (.unary symmetricWitnessWithoutLeaf)) 5 *
      corankCoeff (extend n (.unary symmetricWitnessWithoutLeaf)) 7
  rw [h 6, h 5, h 7]
  obtain ⟨h5, h6, h7⟩ := symmetric_witness_coefficients
  obtain ⟨h5', h6', h7'⟩ := symmetric_witness_without_leaf_coefficients
  rw [← symmetricWitness, h5, h6, h7, h5', h6', h7']
  exact symmetric_weighted_coefficients_fail _ _ ha hb

end TruthMines.PartialPetrial
