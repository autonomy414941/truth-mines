/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 OpenAI; Truth Mines contributors

Adapted from `OAI/Optimization/LinearProgramming/{RAM/Code,RAM/Array,Compression/{PowerBits,ProjectionVertex,ProjectionSmallPoint,ProjectionOutputBits},Geometry/{MatrixBits,GramEncoding,UniformGramLayout,UniformTable,UniformGramInput,UniformProduct,UniformGramProducts,UniformCopy,UniformCopyTable,UniformCofactor,UniformInverse,GramAlgorithm},Elimination/{UniformAccess,UniformFlag,UniformInitialize,UniformTabulate,UniformChoose,Mask,UniformMaskCell,UniformMaskTable,UniformDecision,UniformProbe,UniformBasisLayout,UniformScan,UniformRowBasis,UniformInverseLayout,UniformRebuild,UniformVectorMask,UniformInverseVector,MaskSolve,Augmented,SolveEquiv,UniformValues,UniformSolve,UniformSolveBits}}.lean`
in `https://github.com/openai/math` (commit `0a7d702ba75db81ba09de7600adeefcd637588c1`,
Apache-2.0).
-/
module

public import Init.Data.Vector.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import TruthMines.Core.Optimization.OrderedFieldRAM
public import TruthMines.Core.Optimization.FarkasAndSlackDuality
public import TruthMines.Core.Optimization.StructuredRAMCompiler
public import TruthMines.Core.Optimization.EliminationAndCircuitRecovery
public import TruthMines.Core.Optimization.UniformDeterminantRAM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field RAM Rectangular Linear-System Solver and Polyhedral Witness Bit Bounds

Provides a single fixed, dimension-independent `OrderedFieldRAM.Program`
(`TruthMines.Core.Optimization.Elimination.uniformSolveProgram`) that solves arbitrary rectangular
`m × d` linear systems `A *ᵥ x = b` over every ordered field `K : Type`:

1. **Dense Array Dot-Product Subroutine (`StructuredRAM.Dense`)**:
   Uniform register-RAM inner-product loop (`dotBlock`, `dotBlock_correct`).
2. **Uniform Rectangular Table, Gram Product, and Bird-Cofactor Inverse Subroutines
   (`UniformLinearSolver.Geometry`)**:
   Dimension-independent table traversal (`uniformTableBlock`), matrix-transpose multiplication
   (`uniformRowProductBlock`), Gram layout allocation (`uniformGramInputBlock`), and nonsingular
   Gram matrix inversion via `r² + 1` uniform Bird determinant calls (`uniformGramInversePhase`,
   `gramInverse`, `gram_inverse_bits`).
3. **Uniform Masked-Gram Rank Scan and Rectangular Linear-System Solver (`Elimination`)**:
   Fixed-order masked Gram determinant independence tests (`maskGram`, `uniformMaskedDecision`),
   descending greedy column/row basis extraction (`uniformBasisScan`, `uniformRowBasisProgram`),
   augmented consistency & canonical solution recovery (`augmented_basis`, `augmented_recovery`,
   `fixedSolve_eq_solve`), and the single top-level solver `uniformSolveProgram` with:
   - `uniformSolveProgram_orderedField` / `uniformSolveProgram_orderedField_polyBound`:
     halts in `≤ solveTime d m ≤ polyBound 772000 9 (d + m)` steps over every ordered field
     `K : Type` and outputs `Elimination.solve A b`;
   - `uniformSolveProgram_stronglyPolynomial` / `uniformSolveProgram_stronglyPolynomial_polyBound`:
     over `ℚ`, additionally maintains `scalarBound (solveLengthBits (totalBits input))`
     (`≤ polyBound 560 6 (totalBits input)`) at every trace state.
4. **Ordered-Field Polyhedral Vertices and Polynomial Bit-Length Rational Witnesses
   (`PolyhedralWitnessBits`)**:
   Orthant-cut tight vertex extraction over arbitrary ordered fields (`exists_orthant_tight_submatrix`),
   ordered-field-to-`ℚ` feasibility descent with Cramer height bounds (`exists_small_rat_feasible`,
   `exists_small_rat_feasible_with_fixed`), and polynomial bit-length primal/Farkas witnesses
   (`exists_lp_point_polynomial_bits`, `exists_short_normalized_certificate`,
   `exists_short_feasibility_output`).
-/

@[expose] public section

namespace TruthMines.Core.Optimization

namespace StructuredRAM
open OrderedFieldRAM
open scoped BigOperators

/-- Assemble a structured block followed by a `halt tag` instruction; the resulting halted trace
has `k + 1` steps and preserves `safe` at every visited state. -/
theorem Block.Eval.halted_trace {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {safe : Memory K → Prop} {b : Block} {m n : Memory K} {k : Nat} {tag : Nat}
    (h : Block.Eval safe b m k n) :
    let p := b.compile 0 ++ [.halt tag]
    ∃ t : Fin ((k + 1) + 1) → State K, Trace p (m.atPC 0) (k + 1) t ∧
      (t (Fin.last (k + 1))).output = some tag ∧ (t (Fin.last (k + 1))).memory = n ∧
      ∀ i, safe (t i).memory := by
  let p := b.compile 0 ++ [.halt tag]
  have whole : CodeAt p 0 (b.compile 0 ++ [.halt tag]) := CodeAt.whole _
  have code := h.compile_correct whole.left
  have stop := whole.right.head
  rw [Block.length_compile, Nat.zero_add] at stop
  let last : State K := { n.atPC (0 + b.size) with output := some tag }
  have finish : Execution p (fun s => safe s.memory) (n.atPC (0 + b.size)) 1 last :=
    .one h.safe_end (by simp [step, Memory.atPC, stop, execInstr, last]) h.safe_end
  obtain ⟨t, ht, hend, hsafe⟩ := (code.append finish).to_trace
  exact ⟨t, ht, hend ▸ rfl, hend ▸ rfl, hsafe⟩

namespace Dense

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A scan advances both non-aliasing input pointers and the loop index on every step.
Scalar registers 20–23 are temporary. The two array ranges may overlap each other. -/
def dotBody : Block := Block.straight
  [.load 21 20, .load 22 21, .mul 23 21 22, .add 20 20 23,
   .incr 20 20, .incr 21 21, .incr 22 22]

/-- Entry protocol: address registers 20 and 21 point at the first elements of the
two arrays and 23 gives their common length. Scalar register 20 receives the result. -/
def dotBlock : Block :=
  .seq (.op (.const 20 0)) (.seq (.op (.addrConst 22 0)) (.loop (.addrLT 22 23) dotBody))

def dotTerm (m : Memory K) (j : ℕ) : K :=
  m.data (m.index 20 + j) * m.data (m.index 21 + j)

def dotPrefix (m : Memory K) (p : ℕ) : K := ∑ j ∈ Finset.range p, dotTerm m j

/-- Complete visible effects of processing a prefix of the arrays. -/
structure DotAt (m : Memory K) (p : ℕ) (s : Memory K) : Prop where
  sum : s.data 20 = dotPrefix m p
  left : s.index 20 = m.index 20 + p
  right : s.index 21 = m.index 21 + p
  cursor : s.index 22 = p
  dataFrame : ∀ j, j < 20 ∨ 23 < j → s.data j = m.data j
  indexFrame : ∀ j, j < 20 ∨ 22 < j → s.index j = m.index j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dot_start (m : Memory K) :
    DotAt m 0 ((m.putData 20 0).putIndex 22 0) := by
  constructor
  · simp [Memory.putData, Memory.putIndex, dotPrefix]
  · simp [Memory.putData, Memory.putIndex]
  · simp [Memory.putData, Memory.putIndex]
  · simp [Memory.putData, Memory.putIndex]
  · intro j hj
    simp [Memory.putData, Memory.putIndex, Function.update_of_ne (by omega : j ≠ 20)]
  · intro j hj
    simp [Memory.putData, Memory.putIndex, Function.update_of_ne (by omega : j ≠ 22)]

private theorem dot_step {P : K → Prop} {m s : Memory K} {j : ℕ} (h : DotAt m j s)
    (hs : s.AllData P) (hl : 23 < m.index 20) (hr : 23 < m.index 21)
    (ht : P (dotTerm m j)) (ha : P (dotPrefix m (j+1))) :
    ∃ t, Block.Eval (Memory.AllData P) dotBody s 7 t ∧ DotAt m (j+1) t := by
  let a := s.data (s.index 20)
  let b := s.data (s.index 21)
  have hL : 23 < s.index 20 := by rw [h.left]; omega
  have hR : 23 < s.index 21 := by rw [h.right]; omega
  have hab : a*b = dotTerm m j := by
    dsimp [a,b,dotTerm]
    rw [h.dataFrame _ (Or.inr hL), h.dataFrame _ (Or.inr hR), h.left, h.right]
  have hadd : s.data 20 + a*b = dotPrefix m (j+1) := by
    rw [h.sum, hab, dotPrefix, dotPrefix, Finset.sum_range_succ]
  let s1 := s.putData 21 a
  let s2 := s1.putData 22 b
  let s3 := s2.putData 23 (a*b)
  let s4 := s3.putData 20 (s.data 20 + a*b)
  let s5 := s4.putIndex 20 (s.index 20+1)
  let s6 := s5.putIndex 21 (s.index 21+1)
  let t := s6.putIndex 22 (s.index 22+1)
  have h1 : s1.AllData P := hs.putData 21 (hs _)
  have h2 : s2.AllData P := h1.putData 22 (hs _)
  have h3 : s3.AllData P := h2.putData 23 (by rwa [hab])
  have h4 : s4.AllData P := h3.putData 20 (by rwa [hadd])
  have h5 : s5.AllData P := h4
  have h6 : s6.AllData P := h5
  have h7 : t.AllData P := h6
  have e1 : Block.Eval (Memory.AllData P) (.op (.load 21 20)) s 1 s1 :=
    Block.Eval.op_load _ _ _ hs h1
  have e2 : Block.Eval (Memory.AllData P) (.op (.load 22 21)) s1 1 s2 := by
    have heq : s1.data (s1.index 21) = b := by
      simp [s1, b, Memory.putData, Function.update_of_ne (by omega : s.index 21 ≠ 21)]
    simpa only [heq] using Block.Eval.op_load s1 22 21 h1 (by simpa only [heq] using h2)
  have e3 : Block.Eval (Memory.AllData P) (.op (.mul 23 21 22)) s2 1 s3 := by
    have eq : s2.data 21 * s2.data 22 = a*b := by simp [s2,s1,Memory.putData]
    simpa only [eq] using Block.Eval.op_mul s2 23 21 22 h2 (by simpa only [eq] using h3)
  have e4 : Block.Eval (Memory.AllData P) (.op (.add 20 20 23)) s3 1 s4 := by
    have eq : s3.data 20 + s3.data 23 = s.data 20 + a*b := by simp [s3,s2,s1,Memory.putData]
    simpa only [eq] using Block.Eval.op_add s3 20 20 23 h3 (by simpa only [eq] using h4)
  have e5 : Block.Eval (Memory.AllData P) (.op (.incr 20 20)) s4 1 s5 :=
    Block.Eval.op_incr _ _ _ h4 h5
  have e6 : Block.Eval (Memory.AllData P) (.op (.incr 21 21)) s5 1 s6 := by
    have eq : s5.index 21 = s.index 21 := by simp [s5,s4,s3,s2,s1,Memory.putIndex,Memory.putData]
    simpa only [eq] using Block.Eval.op_incr s5 21 21 h5 (by simpa only [eq] using h6)
  have e7 : Block.Eval (Memory.AllData P) (.op (.incr 22 22)) s6 1 t := by
    have eq : s6.index 22 = s.index 22 := by simp [s6,s5,s4,s3,s2,s1,Memory.putIndex,Memory.putData]
    simpa only [eq] using Block.Eval.op_incr s6 22 22 h6 (by simpa only [eq] using h7)
  refine ⟨t, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.skip h7))))))), ?_⟩
  constructor
  · simpa [t,s6,s5,s4,Memory.putIndex,Memory.putData] using hadd
  · simp [t,s6,s5,Memory.putIndex,h.left,Nat.add_assoc]
  · simp [t,s6,s5,Memory.putIndex,h.right,Nat.add_assoc]
  · simp [t,Memory.putIndex,h.cursor]
  · intro k hk
    have h20 : k ≠ 20 := by omega
    have h21 : k ≠ 21 := by omega
    have h22 : k ≠ 22 := by omega
    have h23 : k ≠ 23 := by omega
    simpa [t,s6,s5,s4,s3,s2,s1,Memory.putIndex,Memory.putData,Function.update_of_ne,
      h20,h21,h22,h23] using h.dataFrame k hk
  · intro k hk
    have h20 : k ≠ 20 := by omega
    have h21 : k ≠ 21 := by omega
    have h22 : k ≠ 22 := by omega
    simpa [t,s6,s5,s4,s3,s2,s1,Memory.putIndex,Memory.putData,Function.update_of_ne,
      h20,h21,h22] using h.indexFrame k hk

/-- Exact instructions, working scalar invariant and frame of the fixed dot-product program.
To obtain a bit bound it suffices to check each product and partial sum of the original inputs. -/
theorem dotBlock_correct (P : K → Prop) (m : Memory K) (n : ℕ)
    (hm : m.AllData P) (hl : 23 < m.index 20) (hr : 23 < m.index 21) (hn : m.index 23=n)
    (hterm : ∀ j< n, P (dotTerm m j)) (hsums : ∀ j≤ n, P (dotPrefix m j)) :
    ∃ t, Block.Eval (Memory.AllData P) dotBlock m (9*n+3) t ∧ DotAt m n t := by
  let m1 := m.putData 20 0
  let m2 := m1.putIndex 22 0
  have h₀ : P 0 := by simpa [dotPrefix] using hsums 0 (Nat.zero_le _)
  have h1 : m1.AllData P := hm.putData _ h₀
  have h2 : m2.AllData P := h1
  obtain ⟨t, et, ht⟩ := Block.Eval.loop_invariant_exact
    (c := .addrLT 22 23) (body := dotBody) (safe := Memory.AllData P)
    (fun j s => s.AllData P ∧ DotAt m j s) m2 n 7 ⟨h2,dot_start m⟩
    (fun j hj s ⟨hs,h⟩ => by
      obtain ⟨z,ez,hz⟩ := dot_step h hs hl hr (hterm j hj) (hsums (j+1) hj)
      exact ⟨by simpa [Cond.test,h.cursor,h.indexFrame 23 (by omega),hn] using hj,
        z,ez,ez.safe_end,hz⟩)
    (fun s ⟨hs,h⟩ => ⟨by simp [Cond.test,h.cursor,h.indexFrame 23 (by omega),hn],hs⟩)
  refine ⟨t, ?_, ht.2⟩
  have e0 : Block.Eval (Memory.AllData P) (.op (.const 20 0)) m 1 m1 := by
    simpa using Block.Eval.op_const m 20 0 hm (by simpa using h1)
  have einit := e0.seq ((Block.Eval.op_addrConst m1 22 0 h1 h2).seq et)
  rw [show 9*n+3 = 1+(1+(n*(7+2)+1)) by ring]
  exact einit

end Dense

end StructuredRAM


namespace UniformLinearSolver
open OrderedFieldRAM

private theorem log2_le_of_le_mul {z x y : ℕ} (h : z ≤ x * y) :
    z.log2 ≤ x.log2 + y.log2 + 1 := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt hz.ne').2
  calc
    z ≤ x * y := h
    _ < 2 ^ (x.log2 + 1) * 2 ^ (y.log2 + 1) :=
      (Nat.mul_le_mul_right y (Nat.lt_log2_self (n := x)).le).trans_lt
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := y)) (by positivity))
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Encoding length of a rational product is at most the sum of its input encoding lengths. -/
theorem ratBits_mul_le_add (q r : ℚ) : ratBits (q * r) ≤ ratBits q + ratBits r := by
  have hn : (q * r).num.natAbs ≤ q.num.natAbs * r.num.natAbs := by
    rw [Rat.mul_num, ← Int.natAbs_mul]
    apply Int.natAbs_ediv_le_natAbs
  have hd : (q * r).den ≤ q.den * r.den :=
    Nat.le_of_dvd (Nat.mul_pos q.pos r.pos) (Rat.mul_den_dvd q r)
  have hn' := log2_le_of_le_mul hn
  have hd' := log2_le_of_le_mul hd
  unfold ratBits
  omega

@[simp] theorem ratBits_inv_eq (q : ℚ) : ratBits q⁻¹ = ratBits q := by
  by_cases h : q.num = 0
  · rw [Rat.zero_of_num_zero h, inv_zero]
  · simp [ratBits, Rat.den_inv, h, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero h,
      Nat.add_comm, Nat.add_left_comm]

@[simp] theorem ratBits_one_value : ratBits 1 = 3 := rfl


/-! Uniform encoding bounds for rectangular rational matrix multiplication. -/




namespace Geometry

open Matrix
open scoped BigOperators Matrix

/-- A common bit bound for every partial dot product of length at most k
from two sets of rational inputs bounded by a and b bits. -/
def dotBitBound (k a b : ℕ) : ℕ := 3 + 2 * k * (a + b + 1)

theorem dotProduct_partial_bits {k a b : ℕ} (x y : Fin k → ℚ)
    (hx : ∀ i, OrderedFieldRAM.ratBits (x i) ≤ a) (hy : ∀ i, OrderedFieldRAM.ratBits (y i) ≤ b)
    (s : Finset (Fin k)) :
    OrderedFieldRAM.ratBits (∑ i ∈ s, x i * y i) ≤ dotBitBound k a b := by
  apply (StructuredRAM.ratBits_partial_dot_le s x y).trans
  have hsum : (∑ i ∈ s, (OrderedFieldRAM.ratBits (x i) + OrderedFieldRAM.ratBits (y i) + 1)) ≤
      k * (a + b + 1) := by
    calc
      _ ≤ ∑ _ ∈ s, (a + b + 1) := Finset.sum_le_sum fun i _ => Nat.add_le_add_right (Nat.add_le_add (hx i) (hy i)) 1
      _ = s.card * (a + b + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using s.card_le_univ)
  unfold dotBitBound
  simpa only [Nat.mul_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsum) 3

/-- Encoding bound for each entry of the materialized matrix product. -/
theorem matrix_product_bits {m k n a b : ℕ} (A : Matrix (Fin m) (Fin k) ℚ)
    (B : Matrix (Fin k) (Fin n) ℚ) (hA : ∀ i j, OrderedFieldRAM.ratBits (A i j) ≤ a)
    (hB : ∀ i j, OrderedFieldRAM.ratBits (B i j) ≤ b) (i : Fin m) (j : Fin n) :
    OrderedFieldRAM.ratBits ((A * B) i j) ≤ dotBitBound k a b := by
  exact dotProduct_partial_bits (A i) (B.col j) (hA i) (fun t => hB t j) Finset.univ

end Geometry

/-! The ordinary row-major scalar tape for a rectangular matrix. -/



namespace Geometry

def gramInputMatrix {K : Type} [Zero K] (r n : ℕ) (input : List K) :
    Matrix (Fin r) (Fin n) K := fun i j => input[i.val*n+j.val]?.getD 0

def encodedGramInput {K : Type} {r n : ℕ} (D : Matrix (Fin r) (Fin n) K) : List K :=
  List.ofFn (fun q : Fin (r*n) => D (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)

@[simp] theorem length_encodedGramInput {K : Type} {r n : ℕ} (D : Matrix (Fin r) (Fin n) K) :
    (encodedGramInput D).length = r*n := by simp [encodedGramInput]

@[simp] theorem gramInputMatrix_encoded {K : Type} [Zero K] {r n : ℕ} (D : Matrix (Fin r) (Fin n) K) :
    gramInputMatrix r n (encodedGramInput D) = D := by
  ext i j
  let q := finProdFinEquiv (i,j)
  have hv : q.val=i.val*n+j.val := by change j.val+n*i.val = _; ring
  change ((List.ofFn (fun q : Fin (r*n) => D (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2))[i.val*n+j.val]?).getD 0 = _
  rw [← hv, List.getElem?_ofFn, dite_eq_left q.isLt]
  change D (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = _
  simp only [q,Equiv.symm_apply_apply]

end Geometry

/-! Address-bank initialization and the memory layout of the uniform Gram projector. -/




namespace Geometry

open OrderedFieldRAM StructuredRAM

/-- Copy address-register pairs in order, leaving the scalar bank untouched. -/
def indexMoves (xs : List (ℕ × ℕ)) : Block :=
  .straight (xs.map fun ij => .addrCopy ij.1 ij.2)

def movedIndices {K : Type*} (s : Memory K) : List (ℕ × ℕ) → Memory K
  | [] => s
  | (d,i)::xs => movedIndices (s.putIndex d (s.index i)) xs

@[simp] theorem movedIndices_data {K : Type*} (s : Memory K) (xs : List (ℕ × ℕ)) :
    (movedIndices s xs).data = s.data := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => exact ih _

theorem movedIndices_other {K : Type*} (s : Memory K) (xs : List (ℕ × ℕ)) (p : ℕ)
    (h : ∀ ij ∈ xs, p≠ij.1) : (movedIndices s xs).index p = s.index p := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨d,i⟩
    exact (ih _ (fun z hz => h z (List.mem_cons_of_mem _ hz))).trans
      (Memory.putIndex_ne _ (h (_,_) List.mem_cons_self) _)

theorem indexMoves_eval {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (hs : s.AllData P) (xs : List (ℕ × ℕ)) :
    Block.Eval (Memory.AllData P) (indexMoves xs) s xs.length (movedIndices s xs) := by
  induction xs generalizing s with
  | nil => exact .skip hs
  | cons a as ih =>
    rcases a with ⟨d,i⟩
    have h := (Block.Eval.op_addrCopy (safe := Memory.AllData P) s d i hs hs).seq
      (ih (s.putIndex d (s.index i)) hs)
    simpa only [indexMoves, List.map_cons, Block.straight,
      movedIndices, List.length_cons, Nat.add_comm] using h

/-- All tables are consecutive or separated by gaps. The working determinant
matrices may be reused between independent cofactor calls. -/
structure GramLayout (r n : ℕ) where
  d : ℕ
  tr : ℕ
  g : ℕ
  inv : ℕ
  left : ℕ
  out : ℕ
  sub : ℕ
  workA : ℕ
  workB : ℕ
  minimum : 64 ≤ d
  d_tr : d + r*n ≤ tr
  tr_g : tr + n*r ≤ g
  g_inv : g + r*r ≤ inv
  inv_left : inv + r*r ≤ left
  left_out : left + n*r ≤ out
  out_sub : out + n*n ≤ sub
  sub_workA : sub + r*r ≤ workA
  workA_workB : workA + r*r ≤ workB

/-- Canonical buffer bases after the ordinary input tape. -/
def packedGramLayout (r n : ℕ) : GramLayout r n :=
  let d := 64 + r*n
  let tr := d + r*n
  let g := tr + n*r
  let inv := g + r*r
  let left := inv + r*r
  let out := left + n*r
  let sub := out + n*n
  let a := sub + r*r
  { d := d, tr := tr, g := g, inv := inv, left := left, out := out, sub := sub, workA := a,
    workB := a+r*r, minimum := Nat.le_add_right _ _, d_tr := le_rfl, tr_g := le_rfl,
    g_inv := le_rfl, inv_left := le_rfl, left_out := le_rfl, out_sub := le_rfl,
    sub_workA := le_rfl, workA_workB := le_rfl }

/-- Stable header values for the fixed Gram block. Register 14 holds zero for
the determinant. Registers 50–60 carry the dimensions and bases. -/
structure GramHeader {K : Type*} {r n : ℕ} (l : GramLayout r n) (s : Memory K) : Prop where
  zero : s.index 14 = 0
  rows : s.index 50 = r
  cols : s.index 51 = n
  d : s.index 52 = l.d
  tr : s.index 53 = l.tr
  g : s.index 54 = l.g
  inv : s.index 55 = l.inv
  left : s.index 56 = l.left
  out : s.index 57 = l.out
  sub : s.index 58 = l.sub
  a : s.index 59 = l.workA
  b : s.index 60 = l.workB

theorem GramHeader.of_frame {K : Type*} {r n : ℕ} {l : GramLayout r n} {s t : Memory K}
    (h : GramHeader l s) (frame : ∀ q, q=14 ∨ 50≤ q ∧ q≤60 → t.index q=s.index q) :
    GramHeader l t where
  zero := (frame 14 (by decide)).trans h.zero
  rows := (frame 50 (by decide)).trans h.rows
  cols := (frame 51 (by decide)).trans h.cols
  d := (frame 52 (by decide)).trans h.d
  tr := (frame 53 (by decide)).trans h.tr
  g := (frame 54 (by decide)).trans h.g
  inv := (frame 55 (by decide)).trans h.inv
  left := (frame 56 (by decide)).trans h.left
  out := (frame 57 (by decide)).trans h.out
  sub := (frame 58 (by decide)).trans h.sub
  a := (frame 59 (by decide)).trans h.a
  b := (frame 60 (by decide)).trans h.b

end Geometry

/-! A fixed rectangular table emitter. The callback supplies scalar 6, while
the emitter handles the loop variables, the row-major write and its cost. -/




namespace Geometry

open OrderedFieldRAM StructuredRAM UniformDeterminant

def TableControl (p : ℕ) : Prop := p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 35
def TableParameter (p : ℕ) : Prop := p = 31 ∨ p = 33 ∨ p = 35
def TableScratch (p : ℕ) : Prop := p = 30 ∨ p = 32 ∨ p = 34 ∨ p = 36 ∨ p = 37
instance (p : ℕ) : Decidable (TableControl p) := by unfold TableControl; infer_instance
instance (p : ℕ) : Decidable (TableParameter p) := by unfold TableParameter; infer_instance
instance (p : ℕ) : Decidable (TableScratch p) := by unfold TableScratch; infer_instance

/-- The host may give the callback its own temporary arrays. The predicate
care selects the external scalar cells that survive the callback, including
the output area. Keep selects additional protected address registers. -/
def TableCallbackSpec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cell : Block) (P : K → Prop) (care keep : ℕ → Prop) (start : Memory K)
    (rows cols out : ℕ) (target : Matrix (Fin rows) (Fin cols) K) (bound : ℕ) : Prop :=
  ∀ (i : Fin rows) (j : Fin cols) (s : Memory K), s.AllData P →
    s.index 30 = i.val → s.index 32 = j.val →
    (∀ p, TableParameter p ∨ keep p → s.index p = start.index p) →
    (∀ p, care p → (p < out ∨ out + rows*cols ≤ p) → s.data p = start.data p) →
    ∃ t k, k ≤ bound ∧ Block.Eval (Memory.AllData P) cell s k t ∧
      t.data 6 = target i j ∧ (∀ p, care p → t.data p = s.data p) ∧
      ∀ p, TableControl p ∨ keep p → t.index p = s.index p

def uniformTableWrite (cell : Block) : Block :=
  .seq cell (.seq (cellAddress 34 36 37 35 33 30 32) (.op (.store 34 6)))

def uniformTableBlock (cell : Block) : Block := .forRowsCols 30 31 32 33 (uniformTableWrite cell)

def uniformEntryTime (rows cols bound : ℕ) := bound + rows*(4*cols+5) + 4*cols+6

def uniformTableTime (rows cols bound : ℕ) := rows*(cols*(uniformEntryTime rows cols bound+3)+5)+2

/-- View a rectangular array of actual scalar registers in row-major order. -/
def uniformRect {K : Type*} (rows cols base : ℕ) (m : Memory K) : Matrix (Fin rows) (Fin cols) K :=
  fun i j => m.data (base + i.val*cols + j.val)

/-- Relative address of a rectangle cell is in bounds. -/
theorem rectOffset_lt {m n : ℕ} (i : Fin m) (j : Fin n) : i.val*n+j.val < m*n := by
  simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt

private theorem rectOffset_injective {m n : ℕ} {i i' : Fin m} {j j' : Fin n}
    (h : i.val*n+j.val = i'.val*n+j'.val) : i=i' ∧ j=j' := by
  have h' : finProdFinEquiv (i,j) = finProdFinEquiv (i',j') := by
    apply Fin.ext
    simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h
  exact Prod.mk.inj (finProdFinEquiv.injective h')

structure TableFrame {K : Type} (P : K → Prop) (care keep : ℕ → Prop) {m n : ℕ}
    (out filled : ℕ) (V : Matrix (Fin m) (Fin n) K) (start now : Memory K) : Prop where
  safe : now.AllData P
  idx : ∀ p, TableParameter p ∨ keep p → now.index p = start.index p
  done : ∀ i j, i.val*n+j.val < filled → now.data (out+i.val*n+j.val) = V i j
  other : ∀ p, care p → (p < out ∨ out+filled ≤ p) → now.data p = start.data p

private theorem TableFrame.putCursor {K : Type} {P : K → Prop} {care keep : ℕ→Prop}
    {m n out filled : ℕ} {V : Matrix (Fin m) (Fin n) K} {start now : Memory K}
    (h : TableFrame P care keep out filled V start now) {a val : ℕ} (ha : a=30 ∨ a=32)
    (hkeep : ∀ p, keep p → ¬ TableScratch p) : TableFrame P care keep out filled V start (now.putIndex a val) := by
  refine ⟨h.safe, ?_, h.done, h.other⟩
  intro p hp
  have hpa : p ≠ a := by
    rcases hp with hp | hp
    · unfold TableParameter at hp; omega
    · have := hkeep _ hp; unfold TableScratch at this; omega
  simpa [hpa] using h.idx p hp

private theorem uniformTableWrite_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {cell : Block} {P : K → Prop} {care keep : ℕ→Prop} {start : Memory K} {m n out B : ℕ}
    {V : Matrix (Fin m) (Fin n) K} (hc : TableCallbackSpec cell P care keep start m n out V B)
    (hkeep : ∀ p, keep p → ¬ TableScratch p) (hN : start.index 33 = n) (hOut : start.index 35 = out)
    (i : Fin m) (j : Fin n) (s : Memory K) (h : TableFrame P care keep out (i.val*n+j.val) V start s)
    (hi : s.index 30 = i.val) (hj : s.index 32 = j.val) :
    ∃ t k, k ≤ uniformEntryTime m n B ∧ Block.Eval (Memory.AllData P) (uniformTableWrite cell) s k t ∧
      t.data (out+i.val*n+j.val) = V i j ∧
      (∀ p, care p → p ≠ out+i.val*n+j.val → t.data p = s.data p) ∧
      ∀ p, TableControl p ∨ keep p → t.index p = s.index p := by
  obtain ⟨u,k,hk,ec,hv,hf,hu⟩ := hc i j s h.safe hi hj h.idx
    (fun p hp hr => h.other p hp (by have := rectOffset_lt i j; omega))
  let aq := cellAddress 34 36 37 35 33 30 32
  obtain ⟨z,ez,zd,zi,za⟩ := cellAddress_spec (fun data => ∀ p, P (data p)) u ec.safe_end
    34 36 37 35 33 30 32 (by simp [CellScratchOK])
  have h30 := (hu 30 (Or.inl (by decide))).trans hi
  have h32 := (hu 32 (Or.inl (by decide))).trans hj
  have h33 := (hu 33 (Or.inl (by decide))).trans ((h.idx 33 (Or.inl (by decide))).trans hN)
  have h35 := (hu 35 (Or.inl (by decide))).trans ((h.idx 35 (Or.inl (by decide))).trans hOut)
  rw [h35,h30,h33,h32] at za
  rw [h30,h33,h32] at ez
  let w := z.putData (z.index 34) (z.data 6)
  have ew : Block.Eval (Memory.AllData P) (.op (.store 34 6)) z 1 w :=
    Block.Eval.op_store _ _ _ ez.safe_end (Memory.AllData.putData ez.safe_end _ (ez.safe_end 6))
  have htime : k+(i.val*(4*n+5)+4*j.val+5+1) ≤ uniformEntryTime m n B := by
    have hrow := Nat.mul_le_mul_right (4*n+5) i.isLt.le
    have hcol := Nat.mul_le_mul_left 4 j.isLt.le
    unfold uniformEntryTime; omega
  refine ⟨w,_,htime,ec.seq (ez.seq ew), ?_, ?_, ?_⟩
  · change Function.update z.data (z.index 34) (z.data 6) _ = _
    rw [za, Function.update_self, zd, hv]
  · intro p hp hne
    change Function.update z.data (z.index 34) _ p = _
    rw [za, Function.update_of_ne hne, zd, hf p hp]
  · intro p hp
    change z.index p = s.index p
    have hn : p ≠ 34 ∧ p ≠ 36 ∧ p ≠ 37 := by
      rcases hp with p' | p'
      · unfold TableControl at p'; omega
      · have := hkeep _ p'; unfold TableScratch at this; omega
    exact (zi p hn.1 hn.2.1 hn.2.2).trans (hu p hp)

/-- Traverse a rectangular table using a single program independent of both
dimensions. The time includes all loop, address-generation and write costs. -/
theorem uniformTableBlock_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cell : Block) (P : K → Prop) (care keep : ℕ → Prop) (s : Memory K) (m n out : ℕ)
    (V : Matrix (Fin m) (Fin n) K) (B : ℕ) (hc : TableCallbackSpec cell P care keep s m n out V B)
    (hkeep : ∀ p, keep p → ¬ TableScratch p)
    (hcare : ∀ i : Fin m, ∀ j : Fin n, care (out+i.val*n+j.val))
    (hm : s.index 31=m) (hn : s.index 33=n) (ho : s.index 35=out) (hs : s.AllData P) :
    ∃ t k, k ≤ uniformTableTime m n B ∧ Block.Eval (Memory.AllData P) (uniformTableBlock cell) s k t ∧
      uniformRect m n out t = V ∧
      (∀ p, care p → (p < out ∨ out+m*n ≤ p) → t.data p = s.data p) ∧
      ∀ p, TableParameter p ∨ keep p → t.index p = s.index p := by
  let frame (filled : ℕ) := TableFrame P care keep out filled V s
  let R (a : ℕ) (u : Memory K) := frame (a*n) u ∧ u.index 30 = a
  let C (a b : ℕ) (u : Memory K) := frame (a*n+b) u ∧ u.index 30=a ∧ u.index 32=b
  have initial : R 0 (s.putIndex 30 0) := by
    have h : frame 0 s := ⟨hs,fun _ _ => rfl,by simp,fun _ _ _ => rfl⟩
    exact ⟨by simpa using h.putCursor (val:=0) (Or.inl rfl) hkeep,by simp⟩
  have startRow (a : ℕ) (_ : a < m) (u : Memory K) (h : R a u) : C a 0 (u.putIndex 32 0) :=
    ⟨by simpa using h.1.putCursor (val:=0) (Or.inr rfl) hkeep,by simpa using h.2,by simp⟩
  have endRow (a : ℕ) (_ : a< m) (u : Memory K) (h : C a n u) :
      R (a+1) (u.putIndex 30 (u.index 30+1)) :=
    ⟨by simpa [Nat.succ_mul] using h.1.putCursor (val:=u.index 30+1) (Or.inl rfl) hkeep,
      by simp [h.2.1]⟩
  have step (a : ℕ) (ha : a< m) (b : ℕ) (hb : b< n) (u : Memory K) (h : C a b u) :
      ∃ t k, k ≤ uniformEntryTime m n B ∧ Block.Eval (Memory.AllData P) (uniformTableWrite cell) u k t ∧
        C a (b+1) (t.putIndex 32 (t.index 32+1)) := by
    let i : Fin m := ⟨a,ha⟩
    let j : Fin n := ⟨b,hb⟩
    obtain ⟨t,k,hk,he,hv,hf,hi'⟩ := uniformTableWrite_spec hc hkeep hn ho i j u h.1 h.2.1 h.2.2
    have hf' : frame (a*n+(b+1)) t := by
      refine ⟨he.safe_end,fun p hp => (hi' p ?_).trans (h.1.idx p hp),?_,?_⟩
      · rcases hp with hp | hp
        · exact Or.inl (by dsimp [TableControl,TableParameter] at *; omega)
        · exact Or.inr hp
      · intro i' j' hlt
        by_cases old : i'.val*n+j'.val < a*n+b
        · have hne : out+i'.val*n+j'.val ≠ out+i.val*n+j.val := by dsimp [i,j]; omega
          exact (hf _ (hcare i' j') hne).trans (h.1.done _ _ old)
        · have same : i'.val*n+j'.val = i.val*n+j.val := by dsimp [i,j]; omega
          obtain ⟨rfl,rfl⟩ := rectOffset_injective same
          exact hv
      · intro p hp range
        have ne : p ≠ out+i.val*n+j.val := by dsimp [i,j]; omega
        exact (hf p hp ne).trans (h.1.other _ hp (by omega))
    exact ⟨t,k,hk,he,hf'.putCursor (Or.inr rfl) hkeep,
      by simpa using (hi' 30 (Or.inl (by decide))).trans h.2.1,
      by simp [hi' 32 (Or.inl (by decide)),h.2.2]⟩
  obtain ⟨t,k,hk,he,h⟩ := Block.Eval.forRowsCols_invariant (body:=uniformTableWrite cell)
    30 31 32 33 m n (uniformEntryTime m n B) R C s hs initial
    (fun _ _ h => ⟨h.1.safe,h.2,(h.1.idx 31 (Or.inl (by decide))).trans hm⟩) startRow
    (fun _ _ _ h => ⟨h.1.safe,h.2.2,(h.1.idx 33 (Or.inl (by decide))).trans hn⟩) step endRow
  exact ⟨t,k,hk,he,by ext i j; exact h.1.done i j (rectOffset_lt i j),h.1.other,h.1.idx⟩

end Geometry

/-! Prepare the Gram projector's disjoint arrays from ordinary runtime dimensions
and an unmodified scalar input tape. Allocation touches only the address bank. -/




namespace Geometry

open OrderedFieldRAM StructuredRAM UniformDeterminant

inductive GramAllocOp
  | copy (dst src : ℕ)
  | set (dst value : ℕ)
  | reserve (dst base rows cols : ℕ)
  deriving DecidableEq

namespace GramAllocOp

def code : GramAllocOp → Block
  | .copy dst src => .op (.addrCopy dst src)
  | .set dst n => .op (.addrConst dst n)
  | .reserve dst base rows cols => cellAddress dst 8 9 base cols rows 14

def indexAfter (h : ℕ → ℕ) : GramAllocOp → ℕ → ℕ
  | .copy d s => Function.update h d (h s)
  | .set d n => Function.update h d n
  | .reserve d base rows cols => Function.update h d (h base+h rows*h cols+h 14)

def cost (h : ℕ → ℕ) : GramAllocOp → ℕ
  | .copy _ _ | .set _ _ => 1
  | .reserve _ _ rows cols => h rows*(4*h cols+5)+4*h 14+5

def allowed : GramAllocOp → Prop
  | .copy _ s => s≠8 ∧ s≠9
  | .set _ _ => True
  | .reserve d b r c => CellScratchOK d 8 9 c r 14 ∧ b≠8 ∧ b≠9 ∧ r≠8 ∧ r≠9 ∧ c≠8 ∧ c≠9

end GramAllocOp

def gramAllocCode : List GramAllocOp → Block
  | [] => .skip
  | op::ops => .seq op.code (gramAllocCode ops)

def gramAllocIndex (h : ℕ → ℕ) : List GramAllocOp → ℕ → ℕ
  | [] => h
  | op::ops => gramAllocIndex (op.indexAfter h) ops

def gramAllocCost (h : ℕ → ℕ) : List GramAllocOp → ℕ
  | [] => 0
  | op::ops => op.cost h + gramAllocCost (op.indexAfter h) ops

private theorem gramAllocOp_eval {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (h : ℕ→ℕ) (a : GramAllocOp) (ha : a.allowed)
    (hs : m.AllData P) (hi : ∀ j, j≠8 → j≠9 → m.index j=h j) :
    ∃ t, Block.Eval (Memory.AllData P) a.code m (a.cost h) t ∧ t.data=m.data ∧
      ∀ j, j≠8 → j≠9 → t.index j=a.indexAfter h j := by
  cases a with
  | copy dst src =>
    let t := m.putIndex dst (m.index src)
    refine ⟨t, Block.Eval.op_addrCopy _ _ _ hs hs,rfl,?_⟩
    intro j j8 j9
    by_cases hj : j=dst
    · subst j; simpa [t,GramAllocOp.indexAfter] using hi src ha.1 ha.2
    · simpa [t,GramAllocOp.indexAfter,hj] using hi j j8 j9
  | set dst n =>
    refine ⟨m.putIndex dst n,Block.Eval.op_addrConst _ _ _ hs hs,rfl,?_⟩
    intro j j8 j9
    by_cases hj : j=dst
    · subst j; simp [GramAllocOp.indexAfter]
    · simpa [GramAllocOp.indexAfter,hj] using hi j j8 j9
  | reserve dst b r c =>
    obtain ⟨hh,b8,b9,r8,r9,c8,c9⟩ := ha
    obtain ⟨t,e,hd,hf,hv⟩ := cellAddress_spec (fun v => ∀ p, P (v p)) m hs dst 8 9 b c r 14 hh
    have eb := hi b b8 b9
    have er := hi r r8 r9
    have ec := hi c c8 c9
    have ez := hi 14 (by decide) (by decide)
    rw [er,ec,ez] at e
    refine ⟨t,e,hd,?_⟩
    intro j j8 j9
    by_cases hj : j=dst
    · subst j; simpa [GramAllocOp.indexAfter,eb,er,ec,ez] using hv
    · simpa [GramAllocOp.indexAfter,hj] using (hf j hj j8 j9).trans (hi j j8 j9)

private theorem gramAlloc_eval {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (h : ℕ→ℕ) (ops : List GramAllocOp)
    (ha : ∀ a∈ops, a.allowed) (hs : m.AllData P) (hi : ∀ j, j≠8 → j≠9 → m.index j=h j) :
    ∃ t, Block.Eval (Memory.AllData P) (gramAllocCode ops) m (gramAllocCost h ops) t ∧
      t.data=m.data ∧ ∀ j, j≠8 → j≠9 → t.index j=gramAllocIndex h ops j := by
  induction ops generalizing m h with
  | nil => exact ⟨m,.skip hs,rfl,hi⟩
  | cons a rest ih =>
    obtain ⟨u,e,ud,ui⟩ := gramAllocOp_eval P m h a (ha _ List.mem_cons_self) hs hi
    obtain ⟨t,et,td,ti⟩ := ih u (a.indexAfter h) (fun q hq => ha q (List.mem_cons_of_mem _ hq)) e.safe_end ui
    exact ⟨t,e.seq et,td.trans ud,ti⟩

/-- Run the represented address program without changing scalar memory. -/
alias gramAllocCode_eval := gramAlloc_eval

/-- Fixed address arithmetic. The final two moves satisfy the forward
copy subroutine's source/destination cursor convention. -/
def gramAllocSteps : List GramAllocOp :=
  [.copy 50 0, .copy 51 1, .set 14 0, .set 15 64,
   .reserve 52 15 50 51, .reserve 53 52 50 51, .reserve 54 53 51 50,
   .reserve 55 54 50 50, .reserve 56 55 50 50, .reserve 57 56 51 50,
   .reserve 58 57 51 51, .reserve 59 58 50 50, .reserve 60 59 50 50,
   .copy 1 52, .copy 11 53]

def uniformGramInputBlock : Block := .seq (gramAllocCode gramAllocSteps) birdCopyInput

private theorem gramAllocSteps_allowed : ∀ a∈gramAllocSteps, a.allowed := by
  simp [gramAllocSteps,GramAllocOp.allowed,CellScratchOK]

def gramInputTime (r n : ℕ) : ℕ :=
  gramAllocCost (fun j => ([r,n] : List ℕ)[j]?.getD 0) gramAllocSteps + (6*(r*n)+3)

private theorem gramInputTime_le (r n : ℕ) : gramInputTime r n ≤ 200*(r+n+1)^2 := by
  simp [gramInputTime,gramAllocSteps,gramAllocCost, GramAllocOp.cost,GramAllocOp.indexAfter]
  nlinarith [Nat.zero_le (r^2),Nat.zero_le (n^2),Nat.zero_le (r*n)]

/-- Bootstrap one fixed Gram projector from the dimensions and coefficient tape.
The original data are copied forward using scalar register 0 only after entry 0 is consumed. -/
theorem uniformGramInputBlock_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (r n : ℕ) (input : List K) (hs : ∀ j : ℕ, P (input[j]?.getD 0)) :
    let s := (start [r,n] input).memory
    let l := packedGramLayout r n
    ∃ t k, k ≤ 200*(r+n+1)^2 ∧ Block.Eval (Memory.AllData P) uniformGramInputBlock s k t ∧
      GramHeader l t ∧ uniformRect r n l.d t = (fun i j => input[i.val*n+j.val]?.getD 0) := by
  let s := (start [r,n] input).memory
  let l := packedGramLayout r n
  obtain ⟨u,e,ud,hf⟩ := gramAlloc_eval P s s.index gramAllocSteps gramAllocSteps_allowed hs
    (fun _ _ _ => rfl)
  have fields : GramHeader l u := by
    constructor <;> rw [hf _ (by decide) (by decide)] <;>
      simp [l,packedGramLayout,gramAllocIndex,gramAllocSteps,GramAllocOp.indexAfter,s,start,State.memory]
  have hb : u.index 1=l.d := by
    rw [hf _ (by decide) (by decide)]
    simp [l,packedGramLayout,gramAllocIndex,gramAllocSteps,GramAllocOp.indexAfter,s,start,State.memory]
  have he : u.index 11=l.d + r*n := by
    rw [hf _ (by decide) (by decide)]
    simp [l,packedGramLayout,gramAllocIndex,gramAllocSteps,GramAllocOp.indexAfter,s,start,State.memory]
  obtain ⟨t,et,copied,keep⟩ := birdCopyInput_spec P u l.d (r*n) hb he
    (by dsimp [l,packedGramLayout]; omega) e.safe_end
  refine ⟨t,_,gramInputTime_le r n,e.seq et,fields.of_frame (fun q hq =>
    keep q (by omega) (by omega)),?_⟩
  ext i j
  have h := copied (i.val*n+j.val) (rectOffset_lt i j)
  change t.data (l.d + i.val*n + j.val) = s.data (i.val*n + j.val)
  simpa only [Nat.add_assoc, ud] using h

end Geometry

/-! Uniform multiplication of one row matrix by the transpose of another.
The same fixed dot-product loop serves all dimensions. -/




namespace Geometry

open OrderedFieldRAM StructuredRAM UniformDeterminant
open scoped Matrix BigOperators

def RowDotIndexScratch (q : ℕ) : Prop := q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=38 ∨ q=39 ∨ q=43
instance (q : ℕ) : Decidable (RowDotIndexScratch q) := by unfold RowDotIndexScratch; infer_instance

/-- Input row table bases in indexes 40 and 41 and common row length in index 42.
Outer table cursors 30 and 32 select the two rows. Scalar 6 receives their dot product. -/
def uniformRowDotCell : Block :=
  .seq (.op (.addrConst 43 0))
    (.seq (cellAddress 20 38 39 40 42 30 43)
      (.seq (cellAddress 21 38 39 41 42 32 43)
        (.seq (.op (.addrCopy 23 42)) (.seq Dense.dotBlock (.op (.copy 6 20))))))

def uniformRowDotCost (m p k : ℕ) := (m+p)*(4*k+5)+9*k+18

private theorem finRangeDot {K : Type} [CommRing K] (k t : ℕ) (ht : t ≤ k) (f : ℕ → K) :
    (∑ a ∈ Finset.range t, f a) = ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val < t), f i.val := by
  rw [Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then f i else 0)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext a
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

theorem uniformRowDotCell_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (m p k a b : ℕ) (i : Fin m) (j : Fin p)
    (hs : s.AllData P) (h30 : s.index 30=i.val) (h32 : s.index 32=j.val)
    (h40 : s.index 40=a) (h41 : s.index 41=b) (h42 : s.index 42=k)
    (ha : 23< a) (hb : 23< b)
    (hpartial : ∀ u : Finset (Fin k),
      P (∑ v ∈ u, uniformRect m k a s i v * uniformRect p k b s j v)) :
    ∃ t cost, cost ≤ uniformRowDotCost m p k ∧ Block.Eval (Memory.AllData P) uniformRowDotCell s cost t ∧
      t.data 6 = (uniformRect m k a s * (uniformRect p k b s)ᵀ) i j ∧
      (∀ q, q ≠ 6 → 23< q → t.data q=s.data q) ∧
      ∀ q, ¬ RowDotIndexScratch q → t.index q=s.index q := by
  let s₀ := s.putIndex 43 0
  have e₀ : Block.Eval (Memory.AllData P) (.op (.addrConst 43 0)) s 1 s₀ :=
    Block.Eval.op_addrConst _ _ _ hs hs
  obtain ⟨s₁,e₁,d₁,f₁,h₁⟩ := cellAddress_spec (fun v => ∀ u, P (v u)) s₀ hs
    20 38 39 40 42 30 43 (by simp [CellScratchOK])
  have hs₁ : s₁.AllData P := e₁.safe_end
  have i₁ (q : ℕ) (h20 : q≠20) (h38 : q≠38) (h39 : q≠39) (h43 : q≠43) :
      s₁.index q = s.index q := by simpa [s₀,h43] using f₁ q h20 h38 h39
  have first : s₁.index 20 = a+i.val*k := by simpa [s₀,h40,h30,h42] using h₁
  have z₁ : s₁.index 43 = 0 := by simpa [s₀] using f₁ 43 (by decide) (by decide) (by decide)
  have c₁ : s₁.index 32 = j.val := (i₁ 32 (by decide) (by decide) (by decide) (by decide)).trans h32
  have len₁ : s₁.index 42 = k := (i₁ 42 (by decide) (by decide) (by decide) (by decide)).trans h42
  have base₁ : s₁.index 41 = b := (i₁ 41 (by decide) (by decide) (by decide) (by decide)).trans h41
  obtain ⟨s₂,e₂,d₂,f₂,h₂⟩ := cellAddress_spec (fun v => ∀ u, P (v u)) s₁ hs₁
    21 38 39 41 42 32 43 (by simp [CellScratchOK])
  have second : s₂.index 21 = b+j.val*k := by simpa [base₁,c₁,len₁,z₁] using h₂
  have first₂ : s₂.index 20 = a+i.val*k :=
    (f₂ 20 (by decide) (by decide) (by decide)).trans first
  have len₂ : s₂.index 42 = k :=
    (f₂ 42 (by decide) (by decide) (by decide)).trans len₁
  let s₃ := s₂.putIndex 23 (s₂.index 42)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.addrCopy 23 42)) s₂ 1 s₃ :=
    Block.Eval.op_addrCopy _ _ _ e₂.safe_end e₂.safe_end
  have d₃ : s₃.data = s.data := d₂.trans d₁
  have xa : s₃.index 20 = a+i.val*k := by simp [s₃,first₂]
  have xb : s₃.index 21 = b+j.val*k := by simp [s₃,second]
  have hterm (v : ℕ) (hv : v < k) : P (Dense.dotTerm s₃ v) := by
    simpa [Dense.dotTerm, xa, xb, d₃, uniformRect] using hpartial {⟨v,hv⟩}
  have hsum (t : ℕ) (ht : t≤ k) : P (Dense.dotPrefix s₃ t) := by
    simp only [Dense.dotPrefix, Dense.dotTerm, xa, xb, d₃]
    rw [finRangeDot k t ht]
    exact hpartial _
  obtain ⟨s₄,e₄,dot⟩ := Dense.dotBlock_correct P s₃ k e₃.safe_end (xa ▸ by omega)
    (xb ▸ by omega) (by simp [s₃,len₂]) hterm hsum
  let t := s₄.putData 6 (s₄.data 20)
  have e₅ : Block.Eval (Memory.AllData P) (.op (.copy 6 20)) s₄ 1 t :=
    Block.Eval.op_copy _ _ _ e₄.safe_end (e₄.safe_end.putData _ (e₄.safe_end 20))
  have cost₁ : s₀.index 30*(4*s₀.index 42+5)+4*s₀.index 43+5 = i.val*(4*k+5)+5 := by
    simp [s₀,h30,h42]
  rw [cost₁] at e₁
  rw [c₁,len₁,z₁] at e₂
  have boundI := Nat.mul_le_mul_right (4*k+5) i.isLt.le
  have boundJ := Nat.mul_le_mul_right (4*k+5) j.isLt.le
  refine ⟨t,_,?_,e₀.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))),?_,?_,?_⟩
  · unfold uniformRowDotCost
    rw [Nat.add_mul]
    omega
  · rw [show t.data 6 = s₄.data 20 from by simp [t], dot.sum]
    simp only [Dense.dotPrefix, Dense.dotTerm, xa, xb, d₃, Matrix.mul_apply, Matrix.transpose_apply,
      uniformRect]
    exact (Fin.sum_univ_eq_sum_range _ k).symm
  · intro q h6 h23
    calc
      t.data q = s₄.data q := Memory.putData_ne _ h6 _
      _ = s₃.data q := dot.dataFrame q (Or.inr h23)
      _ = s.data q := congrFun d₃ q
  · intro q hq
    have ha' : q≠21 ∧ q≠38 ∧ q≠39 ∧ q≠23 ∧ q≠20 ∧ q≠43 := by
      unfold RowDotIndexScratch at hq; omega
    have hend := dot.indexFrame q (by unfold RowDotIndexScratch at hq; omega)
    change s₄.index q = _
    rw [hend]
    change Function.update s₂.index 23 _ q = _
    rw [Function.update_of_ne ha'.2.2.2.1, f₂ q ha'.1 ha'.2.1 ha'.2.2.1]
    exact i₁ q ha'.2.2.2.2.1 ha'.2.1 ha'.2.2.1 ha'.2.2.2.2.2

/-- Materialize A Bᵀ for two row-contiguous matrices of any runtime dimensions. -/
def uniformRowProductBlock : Block := uniformTableBlock uniformRowDotCell

/-- Unit-cost runtime, memory frame, exact result, and arbitrary scalar-value
invariant for the fixed rectangular matrix multiplication code. The source
arrays may coincide, as in the construction of a Gram matrix. -/
theorem uniformRowProductBlock_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (m p k a b out : ℕ)
    (hm : s.index 31 = m) (hp : s.index 33 = p) (ho : s.index 35 = out)
    (hA : s.index 40 = a) (hB : s.index 41 = b) (hK : s.index 42 = k)
    (ha : 23 < a) (hb : 23 < b) (hout : 23 < out)
    (hdisA : a + m*k ≤ out ∨ out + m*p ≤ a)
    (hdisB : b + p*k ≤ out ∨ out + m*p ≤ b)
    (hs : s.AllData P)
    (hpartial : ∀ (i : Fin m) (j : Fin p) (u : Finset (Fin k)),
      P (∑ v ∈ u, uniformRect m k a s i v * uniformRect p k b s j v)) :
    ∃ t cost, cost ≤ uniformTableTime m p (uniformRowDotCost m p k) ∧
      Block.Eval (Memory.AllData P) uniformRowProductBlock s cost t ∧
      uniformRect m p out t = uniformRect m k a s * (uniformRect p k b s)ᵀ ∧
      (∀ q, 23 < q → (q < out ∨ out + m*p ≤ q) → t.data q = s.data q) ∧
      ∀ q, ¬TableScratch q → ¬RowDotIndexScratch q → t.index q = s.index q := by
  let keep := fun q => ¬ TableScratch q ∧ ¬ RowDotIndexScratch q
  let A := uniformRect m k a s
  let B := uniformRect p k b s
  have callback : TableCallbackSpec uniformRowDotCell P (fun q => 23< q) keep s m p out (A*Bᵀ)
      (uniformRowDotCost m p k) := by
    intro i j z hz hrow hcol hidx hmem
    have ea : uniformRect m k a z = A := by
      ext u v
      have off := rectOffset_lt u v
      exact hmem _ (by omega) (by rcases hdisA with H|H <;> omega)
    have eb : uniformRect p k b z = B := by
      ext u v
      have off := rectOffset_lt u v
      exact hmem _ (by omega) (by rcases hdisB with H|H <;> omega)
    obtain ⟨t,c,hc,he,hv,hf,hi⟩ := uniformRowDotCell_spec P z m p k a b i j hz hrow hcol
      ((hidx 40 (Or.inr (by decide : ¬ TableScratch 40 ∧ ¬ RowDotIndexScratch 40))).trans hA)
      ((hidx 41 (Or.inr (by decide : ¬ TableScratch 41 ∧ ¬ RowDotIndexScratch 41))).trans hB)
      ((hidx 42 (Or.inr (by decide : ¬ TableScratch 42 ∧ ¬ RowDotIndexScratch 42))).trans hK)
      ha hb (by rw [ea,eb]; exact hpartial i j)
    rw [ea,eb] at hv
    refine ⟨t,c,hc,he,hv,fun q hq => hf q (by omega) hq,?_⟩
    intro q hq
    apply hi q
    rcases hq with hq | hq
    · unfold TableControl at hq; unfold RowDotIndexScratch; omega
    · exact hq.2
  obtain ⟨t,c,hc,he,hv,hf,hi⟩ := uniformTableBlock_spec uniformRowDotCell P (fun q => 23 < q)
    keep s m p out (A*Bᵀ) _ callback (fun _ h => h.1) (fun i j => by omega) hm hp ho hs
  exact ⟨t,c,hc,he,hv,hf,fun q h₁ h₂ => hi q (Or.inr ⟨h₁,h₂⟩)⟩

end Geometry

/-! The common fixed product phase for the Gram matrix, Dᵀ G⁻¹, and the output. -/




namespace Geometry

open OrderedFieldRAM StructuredRAM
open scoped Matrix BigOperators

inductive ProjectionProductStage
  | gram | left | result

structure GramProductCall where
  rows : ℕ
  cols : ℕ
  shared : ℕ
  a : ℕ
  b : ℕ
  dst : ℕ

def GramLayout.productCall {r n : ℕ} (l : GramLayout r n) : ProjectionProductStage → GramProductCall
  | .gram => ⟨r,r,n,l.d,l.d,l.g⟩
  | .left => ⟨n,r,r,l.tr,l.inv,l.left⟩
  | .result => ⟨n,n,r,l.left,l.tr,l.out⟩

def gramProductSettings : ProjectionProductStage → List (ℕ × ℕ)
  | .gram => [(31,50),(33,50),(42,51),(40,52),(41,52),(35,54)]
  | .left => [(31,51),(33,50),(42,50),(40,53),(41,55),(35,56)]
  | .result => [(31,51),(33,51),(42,50),(40,56),(41,53),(35,57)]

theorem gramProductSettings_length (t : ProjectionProductStage) : (gramProductSettings t).length = 6 := by
  cases t <;> rfl

def gramProductPhase (stage : ProjectionProductStage) : Block :=
  .seq (indexMoves (gramProductSettings stage)) uniformRowProductBlock

/-- Array and address frames common to all the phases. Only the current
output area, the preallocated scratch band, and low scalar scratch may change. -/
structure GramPhaseFrame {K : Type} {r n : ℕ} (l : GramLayout r n) (dst count : ℕ)
    (s t : Memory K) : Prop where
  data : ∀ q, 64≤ q → (q< dst ∨ dst+count≤ q) → (q< l.sub ∨ l.workB+r*r≤ q) →
    t.data q=s.data q
  index : ∀ q, q=14 ∨ 50≤ q → t.index q=s.index q

theorem GramPhaseFrame.header {K : Type} {r n d k : ℕ} {l : GramLayout r n} {s t : Memory K}
    (h : GramPhaseFrame l d k s t) (hs : GramHeader l s) : GramHeader l t :=
  hs.of_frame (fun p hp => h.index p (hp.imp_right And.left))

theorem GramPhaseFrame.read {K : Type} {r n d count m p src : ℕ} {l : GramLayout r n}
    {s t : Memory K} (h : GramPhaseFrame l d count s t) (hsrc : 64≤ src)
    (hdis : src+m*p ≤ d ∨ d+count ≤ src) (hbelow : src+m*p ≤ l.sub) :
    uniformRect m p src t = uniformRect m p src s := by
  ext i j
  have hi := rectOffset_lt i j
  exact h.data _ (by omega) (by rcases hdis with h | h <;> omega) (Or.inl (by omega))

theorem gramProductPhase_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r n : ℕ} (l : GramLayout r n) (stage : ProjectionProductStage) (P : K → Prop)
    (s : Memory K) (hh : GramHeader l s) (hs : s.AllData P)
    (hparts : ∀ (i : Fin (l.productCall stage).rows) (j : Fin (l.productCall stage).cols)
      (u : Finset (Fin (l.productCall stage).shared)),
      let v := l.productCall stage
      P (∑ z ∈ u, uniformRect v.rows v.shared v.a s i z * uniformRect v.cols v.shared v.b s j z)) :
    let v := l.productCall stage
    ∃ t k, k≤6 + uniformTableTime v.rows v.cols (uniformRowDotCost v.rows v.cols v.shared) ∧
      Block.Eval (Memory.AllData P) (gramProductPhase stage) s k t ∧
      uniformRect v.rows v.cols v.dst t =
        uniformRect v.rows v.shared v.a s * (uniformRect v.cols v.shared v.b s)ᵀ ∧
      GramPhaseFrame l v.dst (v.rows*v.cols) s t := by
  let v := l.productCall stage
  let u := movedIndices s (gramProductSettings stage)
  have he : Block.Eval (Memory.AllData P) (indexMoves (gramProductSettings stage)) s 6 u :=
    gramProductSettings_length stage ▸ indexMoves_eval P s hs (gramProductSettings stage)
  have params : u.index 31=v.rows ∧ u.index 33=v.cols ∧ u.index 35=v.dst ∧
      u.index 40=v.a ∧ u.index 41=v.b ∧ u.index 42=v.shared := by
    cases stage <;> simp [u,v,GramLayout.productCall,gramProductSettings,movedIndices,
      hh.rows,hh.cols,hh.d,hh.tr,hh.g,hh.inv,hh.left,hh.out]
  obtain ⟨h31,h33,h35,h40,h41,h42⟩ := params
  have hi (q : ℕ) (hq : q=14 ∨ 50≤ q) : u.index q=s.index q := by
    apply movedIndices_other
    cases stage <;> simp [gramProductSettings] <;> omega
  have ha := l.minimum; have hdt := l.d_tr; have htg := l.tr_g
  have hgi := l.g_inv; have hil := l.inv_left; have hlo := l.left_out
  have hshape : 23< v.a ∧ 23< v.b ∧ 23< v.dst ∧ v.a+v.rows*v.shared ≤ v.dst ∧
      v.b+v.cols*v.shared ≤ v.dst := by
    cases stage <;> simp only [v,GramLayout.productCall] <;> omega
  obtain ⟨a,b,o,da,db⟩ := hshape
  obtain ⟨t,k,hk,er,val,fd,fi⟩ := uniformRowProductBlock_spec P u v.rows v.cols v.shared
    v.a v.b v.dst h31 h33 h35 h40 h41 h42 a b o (Or.inl da) (Or.inl db) he.safe_end
    (by simpa only [uniformRect,u,movedIndices_data] using hparts)
  refine ⟨t,_,Nat.add_le_add_left hk 6,he.seq er,?_,?_,?_⟩
  · have ea : uniformRect v.rows v.shared v.a u = uniformRect v.rows v.shared v.a s := by
      ext i j; exact congrFun (movedIndices_data s (gramProductSettings stage)) _
    have eb : uniformRect v.cols v.shared v.b u = uniformRect v.cols v.shared v.b s := by
      ext i j; exact congrFun (movedIndices_data s (gramProductSettings stage)) _
    rw [ea,eb] at val
    exact val
  · intro q hq hdis _
    exact (fd q (by omega) hdis).trans (congrFun (movedIndices_data s _) q)
  · intro q hq
    apply Eq.trans (fi q ?_ ?_) (hi q hq)
    · unfold TableScratch; omega
    · unfold RowDotIndexScratch; omega

end Geometry

/-! Uniform source-cell, transpose, and cofactor-copy callbacks for the Gram matrix
RAM. Data register 6 receives the output. The two dimension/position registers 30
and 32 and source metadata registers 40, 41 are never overwritten. -/



namespace Geometry
namespace GramCopy

open OrderedFieldRAM StructuredRAM UniformDeterminant

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def rowRegister (transpose : Bool) : ℕ := if transpose then 32 else 30
def colRegister (transpose : Bool) : ℕ := if transpose then 30 else 32

def cell (transpose : Bool) : Block :=
  .seq (cellAddress 38 39 42 40 41 (rowRegister transpose) (colRegister transpose))
    (.op (.load 6 38))

def sourceAddress (transpose : Bool) (m : Memory K) : ℕ :=
  m.index 40 + m.index (rowRegister transpose) * m.index 41 + m.index (colRegister transpose)

def readCost (transpose : Bool) (m : Memory K) : ℕ :=
  m.index (rowRegister transpose) * (4*m.index 41+5) + 4*m.index (colRegister transpose)+6

def KeepsAddresses (m t : Memory K) : Prop :=
  ∀ p, p ≠ 38 → p ≠ 39 → p ≠ 42 → t.index p = m.index p

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem safe_write (m : Memory K) (P : K → Prop) (h : ∀ i, P (m.data i))
    (v : K) (hv : P v) : ∀ i, P ((m.putData 6 v).data i) := by
  intro i
  by_cases hi : i = 6 <;> simp [Memory.putData, hi, hv, h]

/-- Each callback is a single fixed RAM block for all source dimensions. Its exact
step count includes all indexing arithmetic and its only scalar write. -/
theorem cell_spec (transpose : Bool) (P : K → Prop) (m : Memory K)
    (hm : ∀ p, P (m.data p)) :
    ∃ t, Block.Eval (fun w => ∀ p, P (w.data p)) (cell transpose) m (readCost transpose m) t ∧
      t.data = Function.update m.data 6 (m.data (sourceAddress transpose m)) ∧ KeepsAddresses m t := by
  have hs : CellScratchOK 38 39 42 41 (rowRegister transpose) (colRegister transpose) := by
    cases transpose <;> simp [CellScratchOK, rowRegister, colRegister]
  obtain ⟨u, he, hd, hf, ha⟩ := cellAddress_spec (fun f => ∀ p, P (f p)) m hm
      38 39 42 40 41 (rowRegister transpose) (colRegister transpose) hs
  let t := u.putData 6 (u.data (u.index 38))
  have hread : Block.Eval (fun w => ∀ p, P (w.data p)) (.op (.load 6 38)) u 1 t :=
    Block.Eval.op_load _ _ _ he.safe_end (safe_write _ P he.safe_end _ (he.safe_end _))
  exact ⟨t, by simpa [cell, readCost, Nat.add_assoc] using he.seq hread,
    by simp [t, Memory.putData, hd, ha, sourceAddress], hf⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- An assignment `target[i,j] := source[i,j]` (`transpose=false`) or its transpose
(`transpose=true`). Inputs bound both source dimensions by `N`. -/
theorem readCost_le (transpose : Bool) (m : Memory K) (N : ℕ)
    (hr : m.index 30 ≤ N) (hc : m.index 32 ≤ N) (hd : m.index 41 ≤ N) :
    readCost transpose m ≤ N*(4*N+5) + 4*N+6 := by
  cases transpose <;> simp only [readCost, rowRegister, colRegister, Bool.false_eq_true,
    ↓reduceIte] <;> gcongr

/-- Comparison of two addresses, compiled with the two available less-than branches. -/
def ifAddressEq (i j : ℕ) (yes no : Block) : Block :=
  .branch (.addrLT i j) no (.branch (.addrLT j i) no yes)

theorem eval_ifAddressEq {safe : Memory K → Prop} (i j : ℕ) (yes no : Block)
    (m t : Memory K) (k : ℕ)
    (h : Block.Eval safe (if m.index i = m.index j then yes else no) m k t) :
    ∃ l ≤ k + 3, Block.Eval safe (ifAddressEq i j yes no) m l t := by
  by_cases he : m.index i = m.index j
  · simp only [he, ite_true] at h
    have hf : (Cond.addrLT i j).test m = false := by simp [Cond.test, he]
    have hf' : (Cond.addrLT j i).test m = false := by simp [Cond.test, he]
    exact ⟨_, by omega, Block.Eval.branchFalse hf (Block.Eval.branchFalse hf' h)⟩
  · simp only [he, ite_false] at h
    rcases lt_or_gt_of_ne he with lt | gt
    · have hc : (Cond.addrLT i j).test m = true := by simp [Cond.test, lt]
      exact ⟨_, by omega, Block.Eval.branchTrue hc h⟩
    · have hc : (Cond.addrLT i j).test m = false := by simp [Cond.test, gt.not_gt]
      have hc' : (Cond.addrLT j i).test m = true := by simp [Cond.test, gt]
      exact ⟨_, by omega, Block.Eval.branchFalse hc (Block.Eval.branchTrue hc' h)⟩

/-- Form a row-replaced cofactor. Address 43 is the row to replace, and address
44 names the coordinate which receives one in the replacement row. -/
def cofactorCell : Block :=
  ifAddressEq 30 43 (ifAddressEq 32 44 (.op (.const 6 1)) (.op (.const 6 0))) (cell false)

def cofactorValue (m : Memory K) : K :=
  if m.index 30 = m.index 43 then (if m.index 32 = m.index 44 then 1 else 0)
  else m.data (sourceAddress false m)

theorem cofactorCell_spec (P : K → Prop) (m : Memory K) (hm : ∀ p, P (m.data p))
    (h0 : P 0) (h1 : P 1) :
    ∃ l ≤ readCost false m + 6, ∃ t,
      Block.Eval (fun w => ∀ p, P (w.data p)) cofactorCell m l t ∧
      t.data = Function.update m.data 6 (cofactorValue m) ∧ KeepsAddresses m t := by
  by_cases row : m.index 30 = m.index 43
  · let bit : K := if m.index 32 = m.index 44 then 1 else 0
    let t := m.putData 6 bit
    have hc : Block.Eval (fun w => ∀ p, P (w.data p))
        (if m.index 32 = m.index 44 then .op (.const 6 1) else .op (.const 6 0)) m 1 t := by
      by_cases col : m.index 32 = m.index 44
      · simp only [col, ite_true, t, bit]
        simpa using Block.Eval.op_const m 6 1 hm (by simpa using safe_write m P hm 1 h1)
      · simp only [col, ite_false, t, bit]
        simpa using Block.Eval.op_const m 6 0 hm (by simpa using safe_write m P hm 0 h0)
    obtain ⟨z, hz, hzrun⟩ := eval_ifAddressEq 32 44 _ _ m t 1 hc
    obtain ⟨l, hl, hrun⟩ := eval_ifAddressEq 30 43 _ (cell false) m t z (by simpa [row] using hzrun)
    refine ⟨l, ?_, t, hrun, by simp [cofactorValue, t, bit, Memory.putData, row], ?_⟩
    · unfold readCost; omega
    · exact fun _ _ _ _ => rfl
  · obtain ⟨t, he, hd, hf⟩ := cell_spec false P m hm
    obtain ⟨l, hl, hrun⟩ := eval_ifAddressEq 30 43
      (ifAddressEq 32 44 (.op (.const 6 1)) (.op (.const 6 0))) (cell false) m t _
      (by simpa [row] using he)
    exact ⟨l, by omega, t, hrun, by simpa [cofactorValue, row] using hd, hf⟩

end GramCopy
end Geometry

/-! Source and transpose-table callbacks for the uniform Gram projector. -/



namespace Geometry
namespace GramCopy

open OrderedFieldRAM StructuredRAM
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The source address of an output coordinate, in the caller's initial memory. -/
def tableSource (trans : Bool) (base cols i j : ℕ) : ℕ :=
  base + (if trans then j else i)*cols + (if trans then i else j)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem source_at (trans : Bool) (start cur : Memory K) {i j : ℕ}
    (hi : cur.index 30 = i) (hj : cur.index 32 = j)
    (hb : cur.index 40 = start.index 40) (hc : cur.index 41 = start.index 41) :
    sourceAddress trans cur = tableSource trans (start.index 40) (start.index 41) i j := by
  cases trans <;> simp [sourceAddress, tableSource, rowRegister, colRegister, hi, hj, hb, hc]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem keep_tableControl {m t : Memory K} (hf : KeepsAddresses m t)
    (keep : ℕ → Prop) (hk : ∀ p, keep p → p ≠ 38 ∧ p ≠ 39 ∧ p ≠ 42) :
    ∀ p, TableControl p ∨ keep p → t.index p = m.index p := by
  intro p hp
  rcases hp with h | h
  · unfold TableControl at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hf _ (by decide) (by decide) (by decide)
  · rcases hk p h with ⟨ha,hb,hc⟩
    exact hf _ ha hb hc

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem kept_data {t m : Memory K} (care : ℕ → Prop) (h6 : ¬care 6) (x : K)
    (hd : t.data = Function.update m.data 6 x) :
    ∀ p, care p → t.data p = m.data p := by
  intro p hp; rw [hd]
  have hne : p ≠ 6 := fun eq => h6 (eq ▸ hp)
  exact Function.update_of_ne hne _ _

/-- The general table emitter can call this block for either normal or transposed
copy. The source is protected and outside the destination interval. -/
theorem cell_callback (trans : Bool) (P : K → Prop) (care keep : ℕ → Prop)
    (start : Memory K) (rows cols out N : ℕ)
    (hrows : rows ≤ N) (hcols : cols ≤ N) (hstride : start.index 41 ≤ N)
    (h6 : ¬care 6) (hk : ∀ p, keep p → p ≠ 38 ∧ p ≠ 39 ∧ p ≠ 42)
    (h40 : keep 40) (h41 : keep 41)
    (hs : ∀ (i : Fin rows) (j : Fin cols),
      let a := tableSource trans (start.index 40) (start.index 41) i j
      care a ∧ (a < out ∨ out + rows*cols ≤ a)) :
    TableCallbackSpec (cell trans) P care keep start rows cols out
      (fun i j => start.data (tableSource trans (start.index 40) (start.index 41) i j))
      (N*(4*N+5) + 4*N+6) := by
  intro i j m hm hi hj hp hmData
  have hbase := hp _ (Or.inr h40)
  have hstride' := hp _ (Or.inr h41)
  have heq := source_at trans start m hi hj hbase hstride'
  obtain ⟨t,hrun,hd,hf⟩ := cell_spec trans P m hm
  refine ⟨t, _, readCost_le _ _ _ (hi ▸ i.isLt.le.trans hrows) (hj ▸ j.isLt.le.trans hcols)
    (hstride'.trans_le hstride), hrun, ?_, kept_data care h6 _ hd, keep_tableControl hf keep hk⟩
  rw [hd, Function.update_self, heq]
  exact hmData _ (hs i j).1 (hs i j).2

/-- The row-replaced copy feeds the determinant in the cofactor calculation. -/
theorem cofactor_callback (P : K → Prop) (care keep : ℕ → Prop)
    (start : Memory K) (r out : ℕ) (hstride : start.index 41 = r)
    (h0 : P 0) (h1 : P 1) (h6 : ¬care 6) (hk : ∀ p, keep p → p ≠ 38 ∧ p ≠ 39 ∧ p ≠ 42)
    (h40 : keep 40) (h41 : keep 41) (h43 : keep 43) (h44 : keep 44)
    (hs : ∀ (i j : Fin r), let a := start.index 40 + i.val*r + j.val
      care a ∧ (a < out ∨ out + r*r ≤ a)) :
    TableCallbackSpec cofactorCell P care keep start r r out
      (fun i j => if i.val = start.index 43 then (if j.val = start.index 44 then 1 else 0)
        else start.data (start.index 40 + i.val*r + j.val))
      (r*(4*r+5) + 4*r+12) := by
  intro i j m hm hi hj hp hmData
  have hbase := hp _ (Or.inr h40)
  have hstride' := (hp _ (Or.inr h41)).trans hstride
  have heq : sourceAddress false m = start.index 40 + i.val*r + j.val := by
    simp [sourceAddress, rowRegister, colRegister, hi, hj, hbase, hstride']
  obtain ⟨l, hl, t, hrun, hd, hf⟩ := cofactorCell_spec P m hm h0 h1
  refine ⟨t, l, ?_, hrun, ?_, kept_data care h6 _ hd, keep_tableControl hf keep hk⟩
  · have h := readCost_le false m r (hi ▸ i.isLt.le) (hj ▸ j.isLt.le) hstride'.le
    omega
  · rw [hd, Function.update_self]
    simp only [cofactorValue, hi, hj, hp _ (Or.inr h43), hp _ (Or.inr h44), heq,
      hmData _ (hs i j).1 (hs i j).2]

end GramCopy
end Geometry

/-! The fixed cofactor callback for the Gram inverse. It nests a row-substituted
table construction and one uniform Bird determinant inside the outer table loop. -/




namespace Geometry

open OrderedFieldRAM StructuredRAM UniformDeterminant

def CofactorKeep (p : ℕ) : Prop :=
  p=0 ∨ p=1 ∨ p=11 ∨ p=12 ∨ p=14 ∨ p=40 ∨ p=41 ∨ 50 ≤ p
instance (p : ℕ) : Decidable (CofactorKeep p) := by unfold CofactorKeep; infer_instance

def saveCofactorIndices : List (ℕ × ℕ) := [(44,30),(43,32),(45,35),(35,58)]
def restoreCofactorIndices : List (ℕ × ℕ) := [(30,44),(32,43),(35,45)]

def uniformCofactorCell : Block :=
  .seq (indexMoves saveCofactorIndices)
    (.seq (uniformTableBlock GramCopy.cofactorCell)
      (.seq (uniformDetBlock uniformBirdCell)
        (.seq (.op (.mul 6 15 6)) (indexMoves restoreCofactorIndices))))

def uniformCofactorTime (r : ℕ) := 8 + uniformTableTime r r (r*(4*r+5)+4*r+12) + 2000*(r+1)^7

theorem gramUpdateRow_coordinates {K : Type} [Field K] {r : ℕ}
    (G : Matrix (Fin r) (Fin r) K) (i j p q : Fin r) :
    (if p.val = j.val then (if q.val = i.val then 1 else 0) else G p q) =
      (G.updateRow j (Pi.single i 1)) p q := by
  by_cases hp : p = j
  · subst p; by_cases hq : q=i
    · subst q; simp
    · have hn : q.val≠i.val := fun e => hq (Fin.ext e)
      simp [hn,hq]
  · have hn : p.val≠j.val := fun e => hp (Fin.ext e)
    simp [hn,hp]

def InnerCopyKeep (p : ℕ) : Prop := ¬TableScratch p ∧ p ≠ 38 ∧ p ≠ 39 ∧ p ≠ 42
instance (p : ℕ) : Decidable (InnerCopyKeep p) := by unfold InnerCopyKeep; infer_instance

/-- One outer callback computes one inverse entry. It restores the two outer
loop counters and output base after the nested table traversal. -/
theorem uniformCofactorCell_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (r g inv sub wa wb : ℕ) (i j : Fin r)
    (h0 : s.index 0=r) (h1 : s.index 1=sub) (h11 : s.index 11=wa) (h12 : s.index 12=wb)
    (h14 : s.index 14=0) (h30 : s.index 30=i.val) (h31 : s.index 31=r)
    (h32 : s.index 32=j.val) (h33 : s.index 33=r) (h35 : s.index 35=inv)
    (h40 : s.index 40=g) (h41 : s.index 41=r) (h58 : s.index 58=sub)
    (hg : 64 ≤ g) (hgi : g+r*r ≤ inv) (his : inv+r*r ≤ sub)
    (hsa : sub+r*r ≤ wa) (hab : wa+r*r ≤ wb)
    (hs : s.AllData P) (hp0 : P 0) (hp1 : P 1) (hpneg : ∀ x, P x → P (-x))
    (hbird : ∀ k < r, ∀ z : BirdRegister r,
      let A := (uniformRect r r g s).updateRow j (Pi.single i 1)
      P (z.read A (birdLayer A k)))
    (hscaled : P (s.data 15 * ((uniformRect r r g s).updateRow j (Pi.single i 1)).det)) :
    ∃ t cost, cost ≤ uniformCofactorTime r ∧ Block.Eval (Memory.AllData P) uniformCofactorCell s cost t ∧
      t.data 6 = s.data 15 * ((uniformRect r r g s).updateRow j (Pi.single i 1)).det ∧
      (∀ p, 7 ≤ p → (p < sub ∨ wb+r*r ≤ p) → t.data p=s.data p) ∧
      ∀ p, TableControl p ∨ CofactorKeep p → t.index p=s.index p := by
  let u := movedIndices s saveCofactorIndices
  let A := (uniformRect r r g s).updateRow j (Pi.single i 1)
  have eu : Block.Eval (Memory.AllData P) (indexMoves saveCofactorIndices) s 4 u :=
    indexMoves_eval P s hs _
  have uf (p : ℕ) (h35 : p≠35) (h43 : p≠43) (h44 : p≠44) (h45 : p≠45) :
      u.index p = s.index p := by
    apply movedIndices_other
    simp [saveCofactorIndices,h35,h43,h44,h45]
  have u35 : u.index 35=sub := by simpa [u,saveCofactorIndices,movedIndices] using h58
  have u43 : u.index 43=j.val := by simpa [u,saveCofactorIndices,movedIndices] using h32
  have u44 : u.index 44=i.val := by simpa [u,saveCofactorIndices,movedIndices] using h30
  have u45 : u.index 45=inv := by simpa [u,saveCofactorIndices,movedIndices] using h35
  have u40 := (uf 40 (by decide) (by decide) (by decide) (by decide)).trans h40
  have u41 := (uf 41 (by decide) (by decide) (by decide) (by decide)).trans h41
  let target : Matrix (Fin r) (Fin r) K := fun p q =>
    if p.val = u.index 43 then (if q.val=u.index 44 then 1 else 0)
    else u.data (u.index 40+p.val*r+q.val)
  have etarget : target = A := by
    ext p q
    simpa only [target, u43, u44, u40, u, movedIndices_data, A, uniformRect] using
      gramUpdateRow_coordinates (uniformRect r r g s) i j p q
  have cb : TableCallbackSpec GramCopy.cofactorCell P (fun z => 7 ≤ z) InnerCopyKeep
      u r r sub target (r*(4*r+5)+4*r+12) := by
    apply GramCopy.cofactor_callback P (fun z => 7 ≤ z) InnerCopyKeep u r sub u41 hp0 hp1
      (by decide) (fun p hp => hp.2) (by decide) (by decide) (by decide) (by decide)
    intro p q
    have hpos := rectOffset_lt p q
    rw [u40]
    omega
  obtain ⟨v,c,hc,eCopy,vTable,vData,vIdx⟩ := uniformTableBlock_spec GramCopy.cofactorCell P
    (fun q => 7 ≤ q) InnerCopyKeep u r r sub target (r*(4*r+5)+4*r+12) cb
    (fun p hp => hp.1) (fun p q => by omega)
    ((uf 31 (by decide) (by decide) (by decide) (by decide)).trans h31)
    ((uf 33 (by decide) (by decide) (by decide) (by decide)).trans h33) u35 eu.safe_end
  rw [etarget] at vTable
  have vf (p : ℕ) (hp : InnerCopyKeep p) : v.index p = u.index p := vIdx p (Or.inr hp)
  have v0 := ((vf 0 (by decide)).trans (uf 0 (by decide) (by decide) (by decide) (by decide))).trans h0
  have v1 := ((vf 1 (by decide)).trans (uf 1 (by decide) (by decide) (by decide) (by decide))).trans h1
  have v11 := ((vf 11 (by decide)).trans (uf 11 (by decide) (by decide) (by decide) (by decide))).trans h11
  have v12 := ((vf 12 (by decide)).trans (uf 12 (by decide) (by decide) (by decide) (by decide))).trans h12
  have v14 := ((vf 14 (by decide)).trans (uf 14 (by decide) (by decide) (by decide) (by decide))).trans h14
  have vA : uniformMatrix r (v.index 1) v = A := by rw [v1]; exact vTable
  obtain ⟨w,k,hk,eDet,w6,wData⟩ := uniformDetBlock_spec uniformBirdCell uniformBirdCell_spec P v r
    v0 (v1 ▸ by omega) (by rw [v1,v11]; exact hsa) (by rw [v11,v12]; exact hab)
    v14 eCopy.safe_end hp0 hp1 hpneg (by rw [vA]; exact hbird)
  rw [vA] at w6
  have wf (q : ℕ) (hq : q ∉ ({2,3,4,5,6,7,8,9,10,13} : Finset ℕ)) :=
    uniformDet_address_frame eDet q hq
  have scalarFrame (q : ℕ) (hq : 7 ≤ q) (hq' : q < sub ∨ wb+r*r ≤ q) : w.data q=s.data q := by
    rw [wData q hq (by rw [v11]; omega) (by rw [v12]; omega),
      vData q hq (by omega)]
    exact congrFun (movedIndices_data s saveCofactorIndices) q
  have w15 := scalarFrame 15 (by decide) (Or.inl (by omega))
  let z := w.putData 6 (w.data 15 * w.data 6)
  have eMul : Block.Eval (Memory.AllData P) (.op (.mul 6 15 6)) w 1 z :=
    Block.Eval.op_mul _ _ _ _ eDet.safe_end (Memory.AllData.putData (P := P) eDet.safe_end _
      (by rw [w15,w6]; exact hscaled))
  let t := movedIndices z restoreCofactorIndices
  have eRestore : Block.Eval (Memory.AllData P) (indexMoves restoreCofactorIndices) z 3 t :=
    indexMoves_eval P z eMul.safe_end _
  have w43 := ((wf 43 (by decide)).trans (vf 43 (by decide))).trans u43
  have w44 := ((wf 44 (by decide)).trans (vf 44 (by decide))).trans u44
  have w45 := ((wf 45 (by decide)).trans (vf 45 (by decide))).trans u45
  refine ⟨t,_,?_,eu.seq (eCopy.seq (eDet.seq (eMul.seq eRestore))),?_,?_,?_⟩
  · unfold uniformCofactorTime; omega
  · simp [t,z,w6,w15,A]
  · intro q hq hq'
    simpa [t,z,show q ≠ 6 by omega] using scalarFrame q hq hq'
  · intro q hq
    by_cases hq30 : q=30
    · subst q; simpa [t,z,restoreCofactorIndices,movedIndices,h30] using w44
    by_cases hq32 : q=32
    · subst q; simpa [t,z,restoreCofactorIndices,movedIndices,h32] using w43
    by_cases hq35 : q=35
    · subst q; simpa [t,z,restoreCofactorIndices,movedIndices,h35] using w45
    have hrs : ∀ v ∈ restoreCofactorIndices, q≠v.1 := by simp [restoreCofactorIndices,hq30,hq32,hq35]
    have hbase : TableControl q ∨ CofactorKeep q := hq
    simp only [TableControl,CofactorKeep] at hbase
    have hdet : q ∉ ({2,3,4,5,6,7,8,9,10,13} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have hcp : InnerCopyKeep q := by dsimp [InnerCopyKeep,TableScratch]; omega
    exact (movedIndices_other z restoreCofactorIndices q hrs).trans
      ((wf q hdet).trans ((vf q hcp).trans (uf q hq35 (by omega) (by omega) (by omega))))

/-- The same two loops emit all r² inverse entries for every input. -/
def uniformInverseTable : Block := uniformTableBlock uniformCofactorCell

theorem uniformInverseTable_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (s : Memory K) (r g inv sub wa wb : ℕ)
    (h0 : s.index 0=r) (h1 : s.index 1=sub) (h11 : s.index 11=wa) (h12 : s.index 12=wb)
    (h14 : s.index 14=0) (h31 : s.index 31=r) (h33 : s.index 33=r) (h35 : s.index 35=inv)
    (h40 : s.index 40=g) (h41 : s.index 41=r) (h58 : s.index 58=sub)
    (hg : 64 ≤ g) (hgi : g+r*r ≤ inv) (his : inv+r*r ≤ sub) (hsa : sub+r*r ≤ wa) (hab : wa+r*r ≤ wb)
    (hs : s.AllData P) (hp0 : P 0) (hp1 : P 1) (hpneg : ∀ x, P x → P (-x))
    (hrec : s.data 15 = (uniformRect r r g s).det⁻¹)
    (hbird : ∀ (i j : Fin r) k, k < r → ∀ z : BirdRegister r,
      let A := (uniformRect r r g s).updateRow j (Pi.single i 1)
      P (z.read A (birdLayer A k)))
    (hscaled : ∀ i j : Fin r, P (s.data 15 * ((uniformRect r r g s).updateRow j (Pi.single i 1)).det)) :
    ∃ t cost, cost ≤ uniformTableTime r r (uniformCofactorTime r) ∧
      Block.Eval (Memory.AllData P) uniformInverseTable s cost t ∧
      uniformRect r r inv t=(uniformRect r r g s)⁻¹ ∧
      (∀ p, 7 ≤ p → (p < sub ∨ wb+r*r ≤ p) → (p < inv ∨ inv+r*r ≤ p) → t.data p=s.data p) ∧
      ∀ p, CofactorKeep p → t.index p=s.index p := by
  let care := fun q : ℕ => 7 ≤ q ∧ (q < sub ∨ wb+r*r ≤ q)
  let G := uniformRect r r g s
  have hc : TableCallbackSpec uniformCofactorCell P care CofactorKeep s r r inv G⁻¹
      (uniformCofactorTime r) := by
    intro i j u hu hi hj hf hm
    have hG : uniformRect r r g u = G := by
      ext a b
      have h := rectOffset_lt a b
      exact hm _ ⟨by omega,Or.inl (by omega)⟩ (Or.inl (by omega))
    have h15 : u.data 15 = s.data 15 := hm 15 ⟨by decide,Or.inl (by omega)⟩ (Or.inl (by omega))
    obtain ⟨t,k,hk,he,hv,hd,hidx⟩ := uniformCofactorCell_spec P u r g inv sub wa wb i j
      ((hf 0 (Or.inr (by decide))).trans h0) ((hf 1 (Or.inr (by decide))).trans h1)
      ((hf 11 (Or.inr (by decide))).trans h11) ((hf 12 (Or.inr (by decide))).trans h12)
      ((hf 14 (Or.inr (by decide))).trans h14) hi ((hf 31 (Or.inl (by decide))).trans h31)
      hj ((hf 33 (Or.inl (by decide))).trans h33) ((hf 35 (Or.inl (by decide))).trans h35)
      ((hf 40 (Or.inr (by decide))).trans h40) ((hf 41 (Or.inr (by decide))).trans h41)
      ((hf 58 (Or.inr (by decide))).trans h58) hg hgi his hsa hab hu hp0 hp1 hpneg
      (by rw [hG]; exact hbird i j) (by rw [hG,h15]; exact hscaled i j)
    rw [h15,hrec,hG] at hv
    refine ⟨t,k,hk,he,hv.trans ?_,fun p hp => hd p hp.1 hp.2,hidx⟩
    simp [G,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  have hprot (p : ℕ) (hp : CofactorKeep p) : ¬TableScratch p := by
    unfold CofactorKeep at hp; unfold TableScratch; omega
  have harea (i j : Fin r) : care (inv+i.val*r+j.val) := by
    have h := rectOffset_lt i j
    exact ⟨by omega,Or.inl (by omega)⟩
  obtain ⟨t,k,hk,he,hv,hd,hi⟩ := uniformTableBlock_spec uniformCofactorCell P care CofactorKeep
    s r r inv G⁻¹ _ hc hprot harea h31 h33 h35 hs
  exact ⟨t,k,hk,he,hv,fun p h₁ h₂ h₃ => hd p ⟨h₁,h₂⟩ h₃,fun p hp => hi p (Or.inr hp)⟩

end Geometry

/-! Compute the shared reciprocal once and run all inverse entries in the
uniform table code. -/



namespace Geometry

open OrderedFieldRAM StructuredRAM UniformDeterminant

def firstGramDetSettings : List (ℕ × ℕ) := [(0,50),(1,54),(11,59),(12,60)]
def gramInverseSettings : List (ℕ × ℕ) :=
  [(1,58),(31,50),(33,50),(35,55),(40,54),(41,50)]

def saveGramReciprocal : Block := .seq (.op (.const 7 1)) (.op (.div 15 7 6))

def uniformGramInversePhase : Block :=
  .seq (indexMoves firstGramDetSettings) (.seq (uniformDetBlock uniformBirdCell)
    (.seq saveGramReciprocal (.seq (indexMoves gramInverseSettings) uniformInverseTable)))

def gramInverseTime (r : ℕ) := 12 + 2000*(r+1)^7 + uniformTableTime r r (uniformCofactorTime r)

/-- The matrix used in a determinant request for an inverse. -/
def requestedGramMatrix {K : Type*} [Field K] {r : ℕ} (G : Matrix (Fin r) (Fin r) K) :
    Option (Fin r × Fin r) → Matrix (Fin r) (Fin r) K
  | none => G
  | some (i,j) => G.updateRow j (Pi.single i 1)

theorem uniformGramInversePhase_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r n : ℕ} (l : GramLayout r n) (P : K → Prop) (s : Memory K) (hh : GramHeader l s)
    (hs : s.AllData P) (hp0 : P 0) (hp1 : P 1) (hpneg : ∀ x, P x → P (-x))
    (hdet : (uniformRect r r l.g s).det ≠ 0) (hrec : P (uniformRect r r l.g s).det⁻¹)
    (hbird : ∀ a k, k< r → ∀ z : BirdRegister r,
      let A := requestedGramMatrix (uniformRect r r l.g s) a
      P (z.read A (birdLayer A k)))
    (hscaled : ∀ i j : Fin r, let G := uniformRect r r l.g s
      P (G.det⁻¹ * (G.updateRow j (Pi.single i 1)).det)) :
    ∃ t cost, cost ≤ gramInverseTime r ∧ Block.Eval (Memory.AllData P) uniformGramInversePhase s cost t ∧
      uniformRect r r l.inv t=(uniformRect r r l.g s)⁻¹ ∧ GramPhaseFrame l l.inv (r*r) s t := by
  let G := uniformRect r r l.g s
  let u := movedIndices s firstGramDetSettings
  have eMove : Block.Eval (Memory.AllData P) (indexMoves firstGramDetSettings) s 4 u := indexMoves_eval P s hs _
  have fu : u.index 0=r ∧ u.index 1=l.g ∧ u.index 11=l.workA ∧ u.index 12=l.workB := by
    simp [u,firstGramDetSettings,movedIndices,hh.rows,hh.g,hh.a,hh.b]
  obtain ⟨u0,u1,u11,u12⟩ := fu
  have uFrame (q : ℕ) (hq : q=14 ∨ 50≤ q) : u.index q=s.index q := by
    apply movedIndices_other
    simp [firstGramDetSettings]; omega
  have u14 := (uFrame 14 (by decide)).trans hh.zero
  have hmin := l.minimum; have dt := l.d_tr; have tg := l.tr_g; have gi := l.g_inv
  have il := l.inv_left; have lo := l.left_out; have os := l.out_sub
  have sa := l.sub_workA; have ab := l.workA_workB
  have uG : uniformMatrix r (u.index 1) u = G := by
    rw [u1]
    ext i j; exact congrFun (movedIndices_data s firstGramDetSettings) _
  obtain ⟨v,k,hk,eDet,v6,vd⟩ := uniformDetBlock_spec uniformBirdCell uniformBirdCell_spec P u r u0
    (by rw [u1]; omega) (by rw [u1,u11]; omega) (by rw [u11,u12]; exact ab)
    u14 eMove.safe_end hp0 hp1 hpneg (by rw [uG]; exact hbird none)
  rw [uG] at v6
  have vi (q : ℕ) (hq : q ∉ ({2,3,4,5,6,7,8,9,10,13} : Finset ℕ)) := uniformDet_address_frame eDet q hq
  have vFrame (q : ℕ) (hq : q=14 ∨ 50≤ q) : v.index q=s.index q :=
    (vi q (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans (uFrame q hq)
  let h := v.putData 7 1
  let w := h.putData 15 G.det⁻¹
  have hp1' : P ((1 : ℚ) : K) := by simpa using hp1
  have eh : Block.Eval (Memory.AllData P) (.op (.const 7 1)) v 1 h := by
    simpa [h] using Block.Eval.op_const (safe := Memory.AllData P) v 7 (1 : ℚ) eDet.safe_end
      (Memory.AllData.putData (P := P) eDet.safe_end 7 hp1')
  have hv6 : h.data 6 = G.det := by simpa [h] using v6
  have divEq : h.data 7 / h.data 6 = G.det⁻¹ := by simp [h,v6]
  have ew : Block.Eval (Memory.AllData P) (.op (.div 15 7 6)) h 1 w := by
    have ez : h.data 6 ≠ 0 := hv6 ▸ hdet
    simpa only [w,← divEq] using Block.Eval.op_div (safe := Memory.AllData P) h 15 7 6 ez
      eh.safe_end (eh.safe_end.putData _ (divEq ▸ hrec))
  have er : Block.Eval (Memory.AllData P) saveGramReciprocal v 2 w := eh.seq ew
  let z := movedIndices w gramInverseSettings
  have es : Block.Eval (Memory.AllData P) (indexMoves gramInverseSettings) w 6 z := indexMoves_eval P w er.safe_end _
  have wh : GramHeader l w := hh.of_frame fun q hq => vFrame q (hq.imp_right And.left)
  have iz : z.index 1=l.sub ∧ z.index 31=r ∧ z.index 33=r ∧ z.index 35=l.inv ∧
      z.index 40=l.g ∧ z.index 41=r := by
    simp [z,gramInverseSettings,movedIndices,wh.rows,wh.g,wh.inv,wh.sub]
  obtain ⟨z1,z31,z33,z35,z40,z41⟩ := iz
  have zi (q : ℕ) (hq : q=0 ∨ q=11 ∨ q=12 ∨ q=14 ∨ 50≤ q) : z.index q=v.index q := by
    apply movedIndices_other
    simp [gramInverseSettings]; omega
  have z0 := (zi 0 (by decide)).trans ((vi 0 (by decide)).trans u0)
  have za := (zi 11 (by decide)).trans ((vi 11 (by decide)).trans u11)
  have zb := (zi 12 (by decide)).trans ((vi 12 (by decide)).trans u12)
  have z14 := (zi 14 (by decide)).trans ((vi 14 (by decide)).trans u14)
  have z58 := (zi 58 (by decide)).trans ((vFrame 58 (by decide)).trans hh.sub)
  have zd (q : ℕ) (hq : 64≤ q) (hdis : q< l.sub ∨ l.workB+r*r≤ q) : z.data q=s.data q := by
    have hv := vd q (by omega) (by rw [u11]; omega) (by rw [u12]; omega)
    have e : z.data q=v.data q := by simp [z,w,h,show q ≠ 15 by omega,show q ≠ 7 by omega]
    exact e.trans (hv.trans (congrFun (movedIndices_data s firstGramDetSettings) q))
  have zG : uniformRect r r l.g z = G := by
    ext i j
    have off := rectOffset_lt i j
    exact zd _ (by omega) (Or.inl (by omega))
  have z15 : z.data 15=G.det⁻¹ := by simp [z,w]
  obtain ⟨t,k',hk',ei,val,fd,fi⟩ := uniformInverseTable_spec P z r l.g l.inv l.sub l.workA l.workB
    z0 z1 za zb z14 z31 z33 z35 z40 z41 z58 (by omega) gi (by omega) sa ab es.safe_end
    hp0 hp1 hpneg (by rw [zG]; exact z15) (by rw [zG]; intro i j; exact hbird (some (i,j)))
    (by rw [zG,z15]; exact hscaled)
  rw [zG] at val
  refine ⟨t,_,?_,eMove.seq (eDet.seq (er.seq (es.seq ei))),val,?_,?_⟩
  · unfold gramInverseTime; omega
  · intro q hq hdis hwork
    exact (fd q (by omega) hwork hdis).trans (zd q hq hwork)
  · intro q hq
    have hkeep : CofactorKeep q := by unfold CofactorKeep; omega
    exact (fi q hkeep).trans ((zi q (by omega)).trans (vFrame q hq))

end Geometry

namespace Geometry

open Matrix OrderedFieldRAM StructuredRAM UniformDeterminant
open scoped Matrix BigOperators

/-- Materialize a rectangular table, including widths and heights equal to zero. -/
def tabulateRect {K : Type*} {r n : ℕ} (A : Matrix (Fin r) (Fin n) K) : Matrix (Fin r) (Fin n) K :=
  let table := Vector.ofFn fun i => Vector.ofFn fun j => A i j
  fun i j => (table.get i).get j

@[simp] theorem tabulateRect_eq {K : Type*} {r n : ℕ} (A : Matrix (Fin r) (Fin n) K) :
    tabulateRect A = A := by
  ext i j
  change ((Vector.ofFn (fun a : Fin r => Vector.ofFn (fun b : Fin n => A a b))).get i).get j = A i j
  have row : (Vector.ofFn (fun a : Fin r => Vector.ofFn (fun b : Fin n => A a b))).get i =
      Vector.ofFn (fun b : Fin n => A i b) :=
    Vector.getElem_ofFn (f := fun a : Fin r => Vector.ofFn (fun b : Fin n => A a b)) i.isLt
  rw [row]
  exact Vector.getElem_ofFn (f := fun b : Fin n => A i b) j.isLt

theorem tabulateRect_apply {K : Type*} {r n : ℕ} (A : Matrix (Fin r) (Fin n) K)
    (i : Fin r) (j : Fin n) :
    tabulateRect A i j = A i j := congrFun (congrFun (tabulateRect_eq A) i) j

/-- Inverse from `r²` row-substitution determinants and a single shared reciprocal. -/
def gramInverse {K : Type*} [Field K] [DecidableEq K] {r : ℕ} (G : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  let d := Elimination.determinant G
  if d = 0 then 0 else
    let inv := d⁻¹
    tabulateRect (fun i j => inv * Elimination.determinant (G.updateRow j (Pi.single i 1)))

@[simp] theorem gramInverse_eq {K : Type*} [Field K] [DecidableEq K] {r : ℕ}
    (G : Matrix (Fin r) (Fin r) K) :
    gramInverse G = G⁻¹ := by
  classical
  by_cases h : G.det = 0
  · simp [gramInverse, h, Matrix.nonsing_inv_apply_not_isUnit G (by simp [h])]
  · ext i j
    simp [gramInverse, h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_apply]
    exact tabulateRect_apply _ i j

/-- Fixed polynomial encoding bound for the determinant of any `r × r` matrix
with entries bounded by `a` bits, including row-substituted cofactor matrices. -/
def gramDetBits (r a : ℕ) : ℕ := 3 + r ^ 2 + a * r + 2 * a * r ^ 3

/-- A substituted row uses `0` and `1`; every retained row uses its original entries. -/
theorem gram_substitution_input_bits {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) {a : ℕ}
    (ha : 3 ≤ a) (h : ∀ i j, ratBits (G i j) ≤ a) (i j k l : Fin r) :
    ratBits ((G.updateRow j (Pi.single i 1)) k l) ≤ a := by
  by_cases hkj : k = j
  · subst k
    by_cases hil : l = i
    · subst l; simpa using ha
    · simpa [Pi.single_eq_of_ne hil, show ratBits (0 : ℚ) = 3 from rfl] using ha
  · simpa [Matrix.updateRow_ne hkj] using h k l

/-- Both the normalizing determinant and every cofactor numerator fit the same fixed polynomial. -/
theorem gram_determinants_bits {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) {a : ℕ}
    (ha : 3 ≤ a) (h : ∀ i j, ratBits (G i j) ≤ a) :
    ratBits (Elimination.determinant G) ≤ gramDetBits r a ∧
    ∀ i j, ratBits (Elimination.determinant (G.updateRow j (Pi.single i 1))) ≤ gramDetBits r a := by
  simp only [Elimination.determinant_eq]
  exact ⟨rational_det_bits G h, fun i j =>
    rational_det_bits _ (gram_substitution_input_bits G ha h i j)⟩

theorem gram_inverse_bits {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) {a : ℕ}
    (ha : 3 ≤ a) (h : ∀ i j, ratBits (G i j) ≤ a) (i j : Fin r) :
    ratBits (gramInverse G i j) ≤ 2 * gramDetBits r a := by
  obtain ⟨hd, hco⟩ := gram_determinants_bits G ha h
  by_cases hz : Elimination.determinant G = 0
  · simp only [gramInverse, hz, ite_true, Matrix.zero_apply]
    change 3 ≤ _
    unfold gramDetBits; omega
  · have hs : gramInverse G i j = (Elimination.determinant G)⁻¹ *
          Elimination.determinant (G.updateRow j (Pi.single i 1)) := by
      simp [gramInverse, -Elimination.determinant_eq, hz]
      exact tabulateRect_apply _ i j
    rw [hs]
    apply (UniformLinearSolver.ratBits_mul_le_add _ _).trans
    rw [UniformLinearSolver.ratBits_inv_eq]
    have := hco i j
    omega

end Geometry
end UniformLinearSolver

/-! Uniform row-major loads and stores. The register indices in these instruction lists are
fixed at compile time; dimensions, indices and base addresses are read from the address bank. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant

/-- Address temporaries are confined to three fixed registers. -/
def accessFrame {K : Type*} (m t : Memory K) : Prop :=
  ∀ r, r ≠ 8 → r ≠ 9 → r ≠ 10 → t.index r = m.index r

theorem accessFrame_trans {K : Type*} {m s t : Memory K}
    (h : accessFrame m s) (g : accessFrame s t) : accessFrame m t :=
  fun r h8 h9 h10 => (g r h8 h9 h10).trans (h r h8 h9 h10)

/-- Read the row-major entry `base + row * dimension + column` into a scalar register. -/
def indexedLoad (dst base row col : ℕ) : Block :=
  .seq (cellAddress 8 9 10 base 0 row col) (.op (.load dst 8))

/-- Write a scalar register to a row-major entry. -/
def indexedStore (src base row col : ℕ) : Block :=
  .seq (cellAddress 8 9 10 base 0 row col) (.op (.store 8 src))

private theorem access_safe_write {K : Type*} {P : K → Prop} {m : Memory K}
    (h : ∀ j, P (m.data j)) (r : ℕ) (v : K) (hv : P v) : ∀ j, P ((m.putData r v).data j) := by
  intro j; by_cases hr : j=r <;> simp [Memory.putData, hr, h, hv]

theorem indexedLoad_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (dst base row col : ℕ) (hm : ∀ r, P (m.data r))
    (hs : CellScratchOK 8 9 10 0 row col) :
    let idx := m.index base + m.index row * m.index 0 + m.index col
    ∃ t, Block.Eval (fun w => ∀ i, P (w.data i)) (indexedLoad dst base row col) m
      (m.index row * (4*m.index 0+5)+4*m.index col+6) t ∧
      t.data = Function.update m.data dst (m.data idx) ∧ accessFrame m t := by
  obtain ⟨u,he,hd,hf,ha⟩ := cellAddress_spec (fun f => ∀ i, P (f i)) m hm 8 9 10 base 0 row col hs
  let t := u.putData dst (u.data (u.index 8))
  have hload : Block.Eval (fun w => ∀ i, P (w.data i)) (.op (.load dst 8)) u 1 t :=
    Block.Eval.op_load _ _ _ he.safe_end (access_safe_write he.safe_end _ _ (he.safe_end _))
  exact ⟨t,by simpa [indexedLoad,Nat.add_assoc] using he.seq hload,
    by simp [t,Memory.putData,hd,ha],hf⟩

theorem indexedStore_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (src base row col : ℕ) (hm : ∀ r, P (m.data r))
    (hs : CellScratchOK 8 9 10 0 row col) :
    let idx := m.index base + m.index row * m.index 0 + m.index col
    ∃ t, Block.Eval (fun w => ∀ i, P (w.data i)) (indexedStore src base row col) m
      (m.index row * (4*m.index 0+5)+4*m.index col+6) t ∧
      t.data = Function.update m.data idx (m.data src) ∧ accessFrame m t := by
  obtain ⟨u,he,hd,hf,ha⟩ := cellAddress_spec (fun f => ∀ i, P (f i)) m hm 8 9 10 base 0 row col hs
  let t := u.putData (u.index 8) (u.data src)
  have hstore : Block.Eval (fun w => ∀ i, P (w.data i)) (.op (.store 8 src)) u 1 t :=
    Block.Eval.op_store _ _ _ he.safe_end (access_safe_write he.safe_end _ _ (he.safe_end _))
  exact ⟨t,by simpa [indexedStore,Nat.add_assoc] using he.seq hstore,
    by simp [t,Memory.putData,hd,ha],hf⟩

end Elimination

/-! Fixed active-flag routines for the adaptive basis scan. The determinant is in scalar
register 6. Index registers 18 and 19 give the flag array and the current candidate. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant

private theorem flagSafeWrite {K : Type*} {P : K → Prop} {m : Memory K} (h : ∀ i,P (m.data i))
    (r : ℕ) {x : K} (hx : P x) : ∀ i,P ((m.putData r x).data i) := by
  intro i; by_cases hi : i=r <;> simp [Memory.putData,hi,h,hx]

/-- Update exactly one flag, using the candidate counter held in address register 19. -/
def writeFlag (value : ℚ) : Block :=
  .seq (.op (.const 3 value)) (indexedStore 3 18 14 19)

theorem writeFlag_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (q : ℚ) (n : ℕ) (j : Fin n) (h14 : m.index 14=0)
    (h19 : m.index 19=j.val) (hm : ∀a,P (m.data a)) (hval : P (q : K)) :
    ∃ t k, k ≤ 4*n+7 ∧ Block.Eval (fun w => ∀a,P (w.data a)) (writeFlag q) m k t ∧
      t.data (m.index 18+j.val)=(q:K) ∧
      (∀ p,7≤ p → p≠m.index 18+j.val → t.data p = m.data p) ∧ accessFrame m t := by
  let u := m.putData 3 (q:K)
  have hu : ∀ a,P (u.data a) := flagSafeWrite hm _ hval
  have hwrite : Block.Eval (fun w => ∀a,P (w.data a)) (.op (.const 3 q)) m 1 u :=
    Block.Eval.op_const m 3 q hm hu
  have ok : CellScratchOK 8 9 10 0 14 19 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
  obtain ⟨t,he,hd,hf⟩ := indexedStore_spec P u 3 18 14 19 hu ok
  have haddr : u.index 18+u.index 14*u.index 0+u.index 19 = m.index 18+j.val := by
    change m.index 18+m.index 14*m.index 0+m.index 19 = _; rw [h14,h19,zero_mul,Nat.add_zero]
  rw [haddr] at hd
  refine ⟨t,_,?_,hwrite.seq he,?_,?_,hf⟩
  · change 1+(m.index 14*(4*m.index 0+5)+4*m.index 19+6) ≤ 4*n+7
    rw [h14,h19,zero_mul,Nat.zero_add]; omega
  · simp [hd,u,Memory.putData]
  · intro p hp hne; rw [hd,Function.update_of_ne hne]
    simp [u,Memory.putData,show p ≠ 3 by omega]

/-- Drop the flagged candidate exactly when the determinant in scalar register 6 is zero. -/
def clearIfZero : Block := .seq (.op (.const 0 0))
  (.branch (.scalarLT 6 0) .skip (.branch (.scalarLT 0 6) .skip (writeFlag 0)))

theorem clearIfZero_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (j : Fin n) (h14 : m.index 14=0)
    (h19 : m.index 19=j.val) (hF : 7 ≤ m.index 18) (hm : ∀a,P (m.data a)) (h0 : P 0) :
    ∃ t k, k ≤ 4*n+11 ∧ Block.Eval (fun w => ∀a,P (w.data a)) clearIfZero m k t ∧
      t.data (m.index 18+j.val)=(if m.data 6=0 then 0 else m.data (m.index 18+j.val)) ∧
      (∀ p,7≤ p → p≠m.index 18+j.val → t.data p = m.data p) ∧ accessFrame m t := by
  let safe := fun w : Memory K => ∀a, P (w.data a)
  let u := m.putData 0 0
  have hu : safe u := flagSafeWrite hm _ h0
  have ez : Block.Eval safe (.op (.const 0 0)) m 1 u := by
    simpa [u] using Block.Eval.op_const (safe:=safe) m 0 0 hm (by simpa using hu)
  have uz : u.data 0 = 0 := by simp [u,Memory.putData]
  have u6 : u.data 6 = m.data 6 := by simp [u,Memory.putData]
  have high (p : ℕ) (hp : 7 ≤ p) : u.data p = m.data p := by simp [u,Memory.putData,show p ≠ 0 by omega]
  have keep (p : ℕ) (hp : 7 ≤ p) (_ : p≠m.index 18+j.val) := high p hp
  rcases lt_trichotomy (m.data 6) 0 with hn | he | hp
  · refine ⟨u,3,by omega,ez.seq (.branchTrue (by simp [Cond.test,uz,u6,hn]) (.skip hu)),?_,keep,fun _ _ _ _ => rfl⟩
    simpa [hn.ne] using high (m.index 18+j.val) (by omega)
  · obtain ⟨t,k,hk,hw,hwval,hwkeep,hwidx⟩ := writeFlag_spec P u 0 n j h14 h19 hu (by simpa using h0)
    refine ⟨t,1+(1+(1+k)),by omega,ez.seq (.branchFalse (by simp [Cond.test,uz,u6,he])
      (.branchFalse (by simp [Cond.test,uz,u6,he]) hw)),?_,fun p h hn => (hwkeep p h hn).trans (high p h),hwidx⟩
    change t.data (m.index 18 + j.val) = _ at hwval
    simpa [he] using hwval
  · refine ⟨u,4,by omega,ez.seq (.branchFalse (by simp [Cond.test,uz,u6,hp.not_gt])
      (.branchTrue (by simp [Cond.test,uz,u6,hp]) (.skip hu))),?_,keep,fun _ _ _ _ => rfl⟩
    simpa [hp.ne'] using high (m.index 18+j.val) (by omega)

end Elimination

/-! A fixed RAM loop clears the active-column flags and preserves all other arrays. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM

def clearFlags : Block := .forRange 19 0 (writeFlag 0)

def clearFlagsCost (n : ℕ) := n*((4*n+7)+3)+2

theorem clearFlags_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n f : ℕ) (hn : m.index 0=n) (hz : m.index 14=0)
    (hf : m.index 18=f) (hbase : 7 ≤ f) (hm : ∀p,P (m.data p)) (h0 : P 0) :
    ∃ t c,c ≤ clearFlagsCost n ∧ Block.Eval (fun w => ∀ i,P (w.data i)) clearFlags m c t ∧
      (∀ i : Fin n, t.data (f+i.val)=0) ∧
      (∀ p,p≠8 → p≠9 → p≠10 → p≠19 → t.index p=m.index p) ∧
      ∀ p,7≤ p → (p< f ∨ f+n≤ p) → t.data p=m.data p := by
  let I (k : ℕ) (s : Memory K) := (∀p,P (s.data p)) ∧ s.index 19=k ∧
    (∀ p,p≠8 → p≠9 → p≠10 → p≠19 → s.index p=m.index p) ∧
    (∀ p,7≤ p → (p< f ∨ f+n≤ p) → s.data p=m.data p) ∧
    ∀ i : Fin n,i.val< k → s.data (f+i.val)=0
  have ini : I 0 (m.putIndex 19 0) :=
    ⟨hm,by simp,fun p _ _ _ h => Memory.putIndex_ne _ h _,fun _ _ _ =>rfl,fun _ h => by omega⟩
  have adv (k : ℕ) (hk : k< n) (s : Memory K) (h : I k s) :
      ∃ t c,c≤4*n+7 ∧ Block.Eval (fun w => ∀i,P (w.data i)) (writeFlag 0) s c t ∧
        I (k+1) (t.putIndex 19 (t.index 19+1)) := by
    let j : Fin n := ⟨k,hk⟩
    have fptr : s.index 18=f := (h.2.2.1 18 (by decide) (by decide) (by decide) (by decide)).trans hf
    obtain ⟨t,c,hc,he,v,fd,fi⟩ := writeFlag_spec P s 0 n j
      ((h.2.2.1 14 (by decide) (by decide) (by decide) (by decide)).trans hz) h.2.1 h.1 (by simpa using h0)
    rw [fptr] at v fd
    have tk : t.index 19=k := (fi 19 (by decide) (by decide) (by decide)).trans h.2.1
    refine ⟨t,c,hc,he,he.safe_end,by simp [tk],fun p a b d e =>
      (Memory.putIndex_ne _ e _).trans ((fi p a b d).trans (h.2.2.1 p a b d e)),?_,?_⟩
    · intro p hp hp'; exact (fd p hp (by change p≠f+k; omega)).trans (h.2.2.2.1 p hp hp')
    · intro i hi
      change t.data (f+i.val)=0
      by_cases hki : i.val=k
      · simpa [j,hki] using v
      · have h7 : 7≤ f+i.val := by omega
        exact (fd _ h7 (by change f+i.val≠f+k; omega)).trans (h.2.2.2.2 i (by omega))
  obtain ⟨t,c,hc,he,ht⟩ := Block.Eval.forRange_invariant (body:=writeFlag 0) 19 0 n (4*n+7)
    I m hm ini (fun _ _ h => ⟨h.1,h.2.1,(h.2.2.1 0 (by decide) (by decide) (by decide) (by decide)).trans hn⟩) adv
  exact ⟨t,c,hc,he,fun i=>ht.2.2.2.2 i i.isLt,ht.2.2.1,ht.2.2.2.1⟩

end Elimination

/-! A fixed row-major table writer. The callback may inspect the original input registers
outside the output interval and the cells in the prefix already written. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM

/-- The first `filled` cells have their prescribed values; other scalar memory outside
the low arithmetic scratch registers still agrees with the caller's memory. -/
structure FillState {K : Type} (P : K → Prop) (scratch : Finset ℕ) {m n : ℕ} (out filled : ℕ)
    (T : Matrix (Fin m) (Fin n) K) (origin now : Memory K) : Prop where
  valid : ∀ a, P (now.data a)
  index : ∀ a ∉ insert 4 (insert 5 scratch), now.index a = origin.index a
  done_ : ∀ i j, i.val*n+j.val < filled → now.data (out+i.val*n+j.val) = T i j
  other : ∀ a, 7 ≤ a → (a < out ∨ out+filled ≤ a) → now.data a = origin.data a

private theorem FillState.bump {K : Type} {P : K → Prop} {scratch : Finset ℕ} {m n out filled : ℕ}
    {T : Matrix (Fin m) (Fin n) K} {origin now : Memory K} (h : FillState P scratch out filled T origin now)
    {a : ℕ} (ha : a ∈ insert 4 (insert 5 scratch)) (x : ℕ) :
    FillState P scratch out filled T origin (now.putIndex a x) := by
  refine ⟨h.valid,?_,h.done_,h.other⟩
  intro b hb
  have hba : b ≠ a := by rintro rfl; exact hb ha
  simpa [hba] using h.index b hb

private theorem tabulate_offset_lt {m n : ℕ} (i : Fin m) (j : Fin n) : i.val*n+j.val < m*n := by
  simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt

private theorem tabulate_offset_inj {m n : ℕ} {i p : Fin m} {j q : Fin n}
    (h : i.val*n+j.val = p.val*n+q.val) : i=p ∧ j=q := by
  have h' : finProdFinEquiv (i,j) = finProdFinEquiv (p,q) := by
    apply Fin.ext; simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using h
  exact Prod.mk.inj (finProdFinEquiv.injective h')

/-- Lift verified single-cell writes to a dimension-independent double loop. The output
interval is fixed while all callback decisions may depend on its rows, columns, and inputs. -/
theorem uniform_tabulate {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (cell : Block) (scratch : Finset ℕ) {m n : ℕ} (rows cols out B : ℕ)
    (T : Matrix (Fin m) (Fin n) K) (orig : Memory K) (hstart : ∀a,P (orig.data a))
    (ho : 7 ≤ out) (hr : orig.index rows = m) (hc : orig.index cols = n)
    (hrows : rows ∉ insert 4 (insert 5 scratch)) (hcols : cols ∉ insert 4 (insert 5 scratch))
    (hfour : 4 ∉ scratch) (hfive : 5 ∉ scratch)
    (hcell : ∀ (i : Fin m) (j : Fin n) (s : Memory K),
      FillState P scratch out (i.val*n+j.val) T orig s → s.index 4=i.val → s.index 5=j.val →
      ∃ cost t, cost ≤ B ∧ Block.Eval (fun w => ∀a,P (w.data a)) cell s cost t ∧
        t.data (out+i.val*n+j.val)=T i j ∧
        (∀ a,7≤ a → a≠out+i.val*n+j.val → t.data a = s.data a) ∧
        (∀ a ∉ scratch, t.index a = s.index a)) :
    ∃ t k, k ≤ m*(n*(B+3)+5)+2 ∧
      Block.Eval (fun w => ∀a,P (w.data a)) (.forRowsCols 4 rows 5 cols cell) orig k t ∧
      FillState P scratch out (m*n) T orig t := by
  let frame (filled : ℕ) := FillState P scratch out filled T orig
  let R (i : ℕ) (s : Memory K) := frame (i*n) s ∧ s.index 4=i
  let C (i j : ℕ) (s : Memory K) := frame (i*n+j) s ∧ s.index 4=i ∧ s.index 5=j
  have initial : R 0 (orig.putIndex 4 0) := by
    have h : frame 0 orig := ⟨hstart, fun _ _ => rfl, by simp, fun _ _ _ => rfl⟩
    exact ⟨by simpa using h.bump (a := 4) (by simp) 0, by simp⟩
  have beginRow (i : ℕ) (_ : i < m) (s : Memory K) (h : R i s) : C i 0 (s.putIndex 5 0) :=
    ⟨by simpa using h.1.bump (a := 5) (by simp) 0, by simpa using h.2, by simp⟩
  have endRow (i : ℕ) (_ : i < m) (s : Memory K) (h : C i n s) : R (i+1) (s.putIndex 4 (s.index 4+1)) :=
    ⟨by simpa [Nat.succ_mul] using h.1.bump (a := 4) (by simp) (s.index 4+1), by simp [h.2.1]⟩
  have advance (i : ℕ) (hi : i< m) (j : ℕ) (hj : j< n) (s : Memory K) (h : C i j s) :
      ∃ t k, k ≤ B ∧ Block.Eval (fun w => ∀a,P (w.data a)) cell s k t ∧
        C i (j+1) (t.putIndex 5 (t.index 5+1)) := by
    let ri : Fin m := ⟨i,hi⟩
    let cj : Fin n := ⟨j,hj⟩
    obtain ⟨k,t,hk,he,hw,hp,hidx⟩ := hcell ri cj s h.1 h.2.1 h.2.2
    have hn : frame (i*n+(j+1)) t := by
      refine ⟨he.safe_end, ?_, ?_, ?_⟩
      · intro a ha
        exact (hidx a (fun hh => ha (by simp [hh]))).trans (h.1.index a ha)
      · intro i' j' hlt
        by_cases earlier : i'.val*n+j'.val < i*n+j
        · have hne : out+i'.val*n+j'.val ≠ out+ri.val*n+cj.val := by dsimp [ri,cj]; omega
          exact (hp _ (by omega) hne).trans (h.1.done_ i' j' earlier)
        · have eq : i'.val*n+j'.val = ri.val*n+cj.val := by dsimp [ri,cj]; omega
          obtain ⟨rfl,rfl⟩ := tabulate_offset_inj eq
          exact hw
      · intro a ha gap
        have hne : a ≠ out+ri.val*n+cj.val := by dsimp [ri,cj]; omega
        exact (hp a ha hne).trans (h.1.other a ha (by omega))
    exact ⟨t,k,hk,he,hn.bump (a:=5) (by simp) _,
      by simpa using (hidx 4 hfour).trans h.2.1, by simp [hidx 5 hfive,h.2.2]⟩
  obtain ⟨t,k,hk,he,h⟩ := Block.Eval.forRowsCols_invariant (body:=cell) 4 rows 5 cols m n B R C orig
    hstart initial (fun _ _ h => ⟨h.1.valid,h.2,(h.1.index rows hrows).trans hr⟩) beginRow
    (fun _ _ _ h => ⟨h.1.valid,h.2.2,(h.1.index cols hcols).trans hc⟩) advance endRow
  exact ⟨t,k,hk,he,h.1⟩

end Elimination

/-! A fixed register-level decision for each entry of the masked Gram matrix. The arithmetic
uses only copies and the constants zero and one; the other cases do not multiply large entries. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM

def diagonalEntry : Block :=
  .branch (.addrLT 4 5) (.op (.const 3 0))
    (.branch (.addrLT 5 4) (.op (.const 3 0)) (.op (.const 3 1)))

private theorem choiceWrite {K : Type*} {P : K → Prop} {m : Memory K}
    (h : ∀ i, P (m.data i)) {x : K} (hx : P x) : ∀ i, P ((m.putData 3 x).data i) := by
  intro i; by_cases hi : i=3 <;> simp [Memory.putData,hi,h,hx]

private theorem diagonalEntry_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (hm : ∀ i, P (m.data i)) (h0 : P 0) (h1 : P 1) :
    ∃ k, k ≤ 4 ∧ Block.Eval (fun w => ∀ i, P (w.data i)) diagonalEntry m k
      (m.putData 3 (if m.index 4 = m.index 5 then 1 else 0)) := by
  let safe := fun w : Memory K => ∀ i, P (w.data i)
  have z : Block.Eval safe (.op (.const 3 0)) m 1 (m.putData 3 0) := by
    simpa using Block.Eval.op_const (safe := safe) m 3 0 hm (by simpa [safe] using choiceWrite hm h0)
  have o : Block.Eval safe (.op (.const 3 1)) m 1 (m.putData 3 1) := by
    simpa using Block.Eval.op_const (safe := safe) m 3 1 hm (by simpa [safe] using choiceWrite hm h1)
  rcases lt_trichotomy (m.index 4) (m.index 5) with h | h | h
  · rw [ite_eq_right h.ne]
    exact ⟨3,by decide,.branchTrue (by simp [Cond.test,h]) z⟩
  · rw [ite_eq_left h]
    exact ⟨3,by decide,.branchFalse (by simp [Cond.test,h]) (.branchFalse (by simp [Cond.test,h]) o)⟩
  · rw [ite_eq_right h.ne']
    exact ⟨4,by decide,.branchFalse (by simp [Cond.test,h.not_gt]) (.branchTrue (by simp [Cond.test,h]) z)⟩

/-- Scalar registers zero and one contain the two active flags, register two the Gram entry,
register four the scalar zero; the two address counters are four and five. -/
def chooseMaskEntry : Block :=
  .branch (.scalarLT 4 0) (.branch (.scalarLT 4 1) (.op (.copy 3 2)) (.op (.const 3 0))) diagonalEntry

theorem chooseMaskEntry_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (onRow onCol : Prop) [Decidable onRow] [Decidable onCol]
    (hm : ∀ i, P (m.data i)) (h0 : P 0) (h1 : P 1) (hz : m.data 4 = 0)
    (hr : m.data 0 = if onRow then 1 else 0) (hc : m.data 1 = if onCol then 1 else 0) :
    let value := if onRow then (if onCol then m.data 2 else 0) else
      (if m.index 4 = m.index 5 then 1 else 0)
    ∃ k, k ≤ 6 ∧ Block.Eval (fun w => ∀ i, P (w.data i)) chooseMaskEntry m k (m.putData 3 value) := by
  let safe := fun w : Memory K => ∀ i, P (w.data i)
  have z : Block.Eval safe (.op (.const 3 0)) m 1 (m.putData 3 0) := by
    simpa using Block.Eval.op_const (safe := safe) m 3 0 hm (by simpa [safe] using choiceWrite hm h0)
  have cp : Block.Eval safe (.op (.copy 3 2)) m 1 (m.putData 3 (m.data 2)) :=
    Block.Eval.op_copy m 3 2 hm (choiceWrite hm (hm 2))
  dsimp only
  by_cases r : onRow
  · rw [ite_eq_left r]
    have htest : (Cond.scalarLT 4 0).test m = true := by simp [Cond.test,hz,hr,r]
    by_cases c : onCol
    · rw [ite_eq_left c]
      exact ⟨5,by decide,.branchTrue htest (.branchTrue (by simp [Cond.test,hz,hc,c]) cp)⟩
    · rw [ite_eq_right c]
      exact ⟨4,by decide,.branchTrue htest (.branchFalse (by simp [Cond.test,hz,hc,c]) z)⟩
  · rw [ite_eq_right r]
    obtain ⟨k,hk,he⟩ := diagonalEntry_spec P m hm h0 h1
    exact ⟨1+k,by omega,.branchFalse (by simp [Cond.test,hz,hr,r]) he⟩

end Elimination

/-! Fixed-size Gram tests for adaptive basis extraction. A column which is switched off
becomes a private unit vector at a new coordinate. This lets every branch use a determinant
of the same order and a table layout determined entirely by the input dimensions. -/



namespace Elimination

open Matrix Module Submodule
open scoped Matrix BigOperators
variable {K : Type*} {m d : ℕ}

/-- Replace inactive columns by distinct unit vectors in fresh coordinates. -/
def padded [Zero K] [One K] (A : Matrix (Fin m) (Fin d) K) (s : Finset (Fin d)) :
    Matrix (Fin m ⊕ Fin d) (Fin d) K := Matrix.of fun i j => match i with
  | .inl p => if j ∈ s then A p j else 0
  | .inr p => if j ∈ s then 0 else (Pi.single p 1 : Fin d → K) j

variable [Field K]

private theorem padded_top (A : Matrix (Fin m) (Fin d) K) (s : Finset (Fin d))
    (x : Fin d → K) (i : Fin m) : (padded A s *ᵥ x) (.inl i) = (∑ j ∈ s, x j • A.col j) i := by
  simp [padded, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, Matrix.col]

private theorem padded_bottom (A : Matrix (Fin m) (Fin d) K) (s : Finset (Fin d))
    (x : Fin d → K) (i : Fin d) : (padded A s *ᵥ x) (.inr i) = if i ∈ s then 0 else x i := by
  change (∑ j, (if j ∈ s then 0 else (Pi.single i 1 : Fin d → K) j) * x j) = _
  rw [Finset.sum_eq_single i]
  · by_cases h : i ∈ s <;> simp [h]
  · intro k _ hki
    by_cases h : k ∈ s <;> simp [h, Pi.single_eq_of_ne hki]
  · simp

private theorem padded_injective_iff (A : Matrix (Fin m) (Fin d) K) (s : Finset (Fin d)) :
    Function.Injective (padded A s).mulVec ↔ LinearIndepOn K A.col (s : Set (Fin d)) := by
  change Function.Injective (padded A s).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot', linearIndepOn_finset_iff]
  constructor
  · intro h u hu j hj
    let x := fun i => if i ∈ s then u i else 0
    have hs : (∑ i ∈ s, x i • A.col i) = 0 := by
      rw [← hu]
      exact Finset.sum_congr rfl fun i hi => by simp [x, hi]
    have hx : (padded A s).mulVecLin x = 0 := by
      ext i
      rcases i with i | i
      · change (padded A s *ᵥ x) (.inl i) = 0
        rw [padded_top, hs]; rfl
      · by_cases hi : i ∈ s <;> simp [padded_bottom, hi, x]
    simpa [x, hj] using congrFun (h x hx) j
  · intro h x hx
    change (padded A s *ᵥ x) = 0 at hx
    have hs : (∑ i ∈ s, x i • A.col i) = 0 := by
      ext i
      simpa only [padded_top, Pi.zero_apply] using congrFun hx (.inl i)
    funext i
    by_cases hi : i ∈ s
    · exact h x hs i hi
    · simpa only [padded_bottom, ite_eq_right hi, Pi.zero_apply] using congrFun hx (.inr i)

/-- A zero/one mask can be evaluated arithmetically. The full Gram table can be computed
once; subsequent tests change only the mask scalars. -/
def maskGram (G : Matrix (Fin d) (Fin d) K) (a : Fin d → K) :
    Matrix (Fin d) (Fin d) K := Matrix.of fun i j =>
  a i * a j * G i j + if i = j then (1-a i) else 0

def flag (s : Finset (Fin d)) (i : Fin d) : K := if i ∈ s then 1 else 0

private theorem unit_dot (i j : Fin d) :
    (∑ k, (Pi.single k 1 : Fin d → K) i * (Pi.single k 1 : Fin d → K) j) = if i=j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i=j
    · subst j; simp
    · simp [h]
  · intro k _ hki; simp [Pi.single_eq_of_ne hki.symm]
  · simp

theorem padded_gram_eq (A : Matrix (Fin m) (Fin d) K) (s : Finset (Fin d)) :
    (padded A s)ᵀ * padded A s = maskGram (Aᵀ * A) (flag s) := by
  ext i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · simp [padded, maskGram, flag, hi, hj, Matrix.mul_apply, Fintype.sum_sum_type]
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [padded, maskGram, flag, hi, hj, hne, Matrix.mul_apply, Fintype.sum_sum_type]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp [padded, maskGram, flag, hi, hj, hne, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [padded, maskGram, flag, hi, hj, Matrix.mul_apply, Fintype.sum_sum_type, unit_dot]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The test always uses a `d × d` determinant even though the active basis size changes. -/
theorem maskGram_det_ne_zero_iff (A : Matrix (Fin m) (Fin d) K) (s : Finset (Fin d)) :
    determinant (maskGram (Aᵀ * A) (flag s)) ≠ 0 ↔ LinearIndepOn K A.col (s : Set (Fin d)) := by
  rw [← padded_gram_eq, ← padded_injective_iff, determinant_eq, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective ((padded A s)ᵀ * padded A s).mulVecLin ↔ Function.Injective (padded A s).mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]

/-- Scan the planned probes with an already computed square Gram matrix. -/
def scanMask (G : Matrix (Fin d) (Fin d) K) : List (Fin d) → Finset (Fin d)
  | [] => ∅
  | j :: js =>
    let s := scanMask G js
    let t := insert j s
    if determinant (maskGram G (flag t)) = 0 then s else t

theorem scanMask_spec (A : Matrix (Fin m) (Fin d) K) (js : List (Fin d)) :
    let s := scanMask (Aᵀ * A) js
    LinearIndepOn K A.col (s : Set (Fin d)) ∧
      ∀ i ∈ js, A.col i ∈ span K (A.col '' (s : Set (Fin d))) := by
  induction js with
  | nil => simp [scanMask]
  | cons j js ih =>
    let s := scanMask (Aᵀ * A) js
    let t := insert j s
    have hi : LinearIndepOn K A.col (s : Set (Fin d)) := ih.1
    by_cases h : determinant (maskGram (Aᵀ * A) (flag t)) = 0
    · have hs : scanMask (Aᵀ * A) (j::js) = s := ite_eq_left h
      rw [hs]
      refine ⟨hi, ?_⟩
      intro i hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · apply hi.mem_span_iff.mpr
        intro hplus
        exfalso
        exact (maskGram_det_ne_zero_iff A t).2 (by simpa [t] using hplus) h
      · exact ih.2 i hmem
    · have hs : scanMask (Aᵀ * A) (j::js) = t := ite_eq_right h
      rw [hs]
      refine ⟨(maskGram_det_ne_zero_iff A t).1 h, ?_⟩
      intro i hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact subset_span (Set.mem_image_of_mem _ (Finset.mem_insert_self _ s))
      · apply span_mono (Set.image_mono (show (s : Set (Fin d)) ⊆ t from Finset.subset_insert j s))
        exact ih.2 i hmem

end Elimination

/-! Materialization of a masked Gram cell by one fixed RAM block. Memory above the scalar
scratch bank is only copied, and the caller may impose any predicate containing 0 and 1. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant Matrix
open scoped Matrix

/-- Index registers 0, 17, 18 and 1 hold dimension, Gram base, flags base and output base.
Registers 4 and 5 are row and column. Register 14 holds zero. -/
def uniformMaskCell : Block :=
  .seq (.op (.const 4 0)) (.seq (indexedLoad 0 18 14 4) (.seq (indexedLoad 1 18 14 5)
    (.seq (indexedLoad 2 17 4 5) (.seq chooseMaskEntry (indexedStore 3 1 4 5)))))

private theorem maskCell_scratchOK (r c : ℕ) (hr : r=4 ∨ r=5 ∨ r=14) (hc : c=4 ∨ c=5 ∨ c=14) :
    CellScratchOK 8 9 10 0 r c := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  omega

private theorem maskCell_high_after_load {K : Type*} {s t : Memory K} {dst : ℕ} {v : K}
    (h : t.data = Function.update s.data dst v) (hd : dst < 7) (a : ℕ) (ha : 7 ≤ a) :
    t.data a = s.data a := by rw [h,Function.update_of_ne (by omega : a ≠ dst)]

private theorem maskCell_entry_cost_le {r c n : ℕ} (hr : r ≤ n) (hc : c ≤ n) :
    r*(4*n+5)+4*c+6 ≤ 20*(n+1)^2 := by
  have h := Nat.mul_le_mul_right (4*n+5) hr
  nlinarith

/-- Reading an index outside the three scratch registers is invariant under indexed access. -/
private theorem maskCell_frame_read {K : Type*} {s t : Memory K} (h : accessFrame s t) (p : ℕ)
    (hp : p < 8 ∨ 10 < p) : t.index p = s.index p := h p (by omega) (by omega) (by omega)

theorem uniformMaskCell_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (S : Finset (Fin n)) (i j : Fin n)
    (hN : m.index 0=n) (hi : m.index 4=i.val) (hj : m.index 5=j.val) (hzero : m.index 14=0)
    (hg : 7 ≤ m.index 17) (hf : 7 ≤ m.index 18)
    (hm : ∀ p, P (m.data p)) (h0 : P 0) (h1 : P 1)
    (hflag : ∀ k : Fin n, m.data (m.index 18+k.val) = flag S k) :
    let q := m.index 1+i.val*n+j.val
    let G := uniformMatrix n (m.index 17) m
    ∃ cost t, cost ≤ 90*(n+1)^2 ∧ Block.Eval (fun s => ∀ p, P (s.data p)) uniformMaskCell m cost t ∧
      t.data q = maskGram G (flag S) i j ∧
      (∀ p, 7 ≤ p → p ≠ q → t.data p = m.data p) ∧ accessFrame m t := by
  let safe := fun w : Memory K => ∀ p, P (w.data p)
  let z := m.putData 4 0
  have hz : safe z := by intro p; by_cases hp : p=4 <;> simp [z,Memory.putData,hp,hm,h0]
  have ez : Block.Eval safe (.op (.const 4 0)) m 1 z := by
    simpa [z] using Block.Eval.op_const (safe := safe) m 4 0 hm (by simpa using hz)
  have zhigh (p : ℕ) (hp : 7 ≤ p) : z.data p = m.data p := by
    simp [z,Memory.putData,show p ≠ 4 by omega]
  obtain ⟨u,e₁,d₁,f₁⟩ := indexedLoad_spec P z 0 18 14 4 hz (maskCell_scratchOK _ _ (by decide) (by decide))
  have fu : accessFrame m u := f₁
  have highU (p : ℕ) (hp : 7 ≤ p) : u.data p = m.data p :=
    (maskCell_high_after_load d₁ (by decide) p hp).trans (zhigh p hp)
  have u0 : u.data 0 = flag S i := by
    rw [d₁, Function.update_self]
    change z.data (m.index 18 + m.index 14*m.index 0 + m.index 4) = _
    rw [hzero,zero_mul,Nat.add_zero,hi,zhigh _ (by omega),hflag]
  obtain ⟨v,e₂,d₂,f₂⟩ := indexedLoad_spec P u 1 18 14 5 e₁.safe_end (maskCell_scratchOK _ _ (by decide) (by decide))
  have fv := accessFrame_trans fu f₂
  have highV (p : ℕ) (hp : 7 ≤ p) : v.data p = m.data p :=
    (maskCell_high_after_load d₂ (by decide) p hp).trans (highU p hp)
  have v1 : v.data 1 = flag S j := by
    rw [d₂, Function.update_self,maskCell_frame_read fu 14 (by decide),hzero,zero_mul,Nat.add_zero,
      maskCell_frame_read fu 18 (by decide),maskCell_frame_read fu 5 (by decide),hj,highU _ (by omega),hflag]
  obtain ⟨w,e₃,d₃,f₃⟩ := indexedLoad_spec P v 2 17 4 5 e₂.safe_end (maskCell_scratchOK _ _ (by decide) (by decide))
  have fw := accessFrame_trans fv f₃
  have highW (p : ℕ) (hp : 7 ≤ p) : w.data p = m.data p :=
    (maskCell_high_after_load d₃ (by decide) p hp).trans (highV p hp)
  let G := uniformMatrix n (m.index 17) m
  have w2 : w.data 2 = G i j := by
    rw [d₃, Function.update_self,maskCell_frame_read fv 17 (by decide),maskCell_frame_read fv 4 (by decide),
      maskCell_frame_read fv 0 (by decide),maskCell_frame_read fv 5 (by decide),hi,hN,hj]
    exact highV _ (by omega)
  have w1 : w.data 1 = flag S j := by simpa [d₃] using v1
  have w0 : w.data 0 = flag S i := by simpa [d₃,d₂] using u0
  have w4 : w.data 4 = 0 := by simp [d₃,d₂,d₁,z,Memory.putData]
  obtain ⟨c,hc,ec⟩ := chooseMaskEntry_spec P w (i ∈ S) (j ∈ S) e₃.safe_end h0 h1 w4 w0 w1
  let val := maskGram G (flag S) i j
  have vi : (if i ∈ S then (if j ∈ S then w.data 2 else 0) else
      (if w.index 4 = w.index 5 then 1 else 0)) = val := by
    rw [maskCell_frame_read fw 4 (by decide),maskCell_frame_read fw 5 (by decide),hi,hj,w2]
    by_cases heq : i=j
    · subst j; by_cases hir : i ∈ S <;> simp [val,maskGram,flag,hir]
    · have hv : i.val ≠ j.val := fun h => heq (Fin.ext h)
      by_cases hir : i ∈ S <;> by_cases hjr : j ∈ S <;> simp [val,maskGram,flag,heq,hv,hir,hjr]
  rw [vi] at ec
  let a := w.putData 3 val
  have fa : accessFrame m a := fw
  obtain ⟨t,es,ds,fs⟩ := indexedStore_spec P a 3 1 4 5 ec.safe_end (maskCell_scratchOK _ _ (by decide) (by decide))
  have out : a.index 1 + a.index 4*a.index 0 + a.index 5 = m.index 1+i.val*n+j.val := by
    rw [maskCell_frame_read fa 1 (by decide),maskCell_frame_read fa 4 (by decide),maskCell_frame_read fa 0 (by decide),
      maskCell_frame_read fa 5 (by decide),hi,hj,hN]
  rw [out] at ds
  have cost₁ : z.index 14*(4*z.index 0+5)+4*z.index 4+6 ≤ 20*(n+1)^2 := by
    change m.index 14*(4*m.index 0+5)+4*m.index 4+6 ≤ _
    rw [hzero,hN,hi]; exact maskCell_entry_cost_le (Nat.zero_le _) i.isLt.le
  have cost₂ : u.index 14*(4*u.index 0+5)+4*u.index 5+6 ≤ 20*(n+1)^2 := by
    rw [maskCell_frame_read fu 14 (by decide),maskCell_frame_read fu 0 (by decide),maskCell_frame_read fu 5 (by decide),hzero,hN,hj]
    exact maskCell_entry_cost_le (Nat.zero_le _) j.isLt.le
  have cost₃ : v.index 4*(4*v.index 0+5)+4*v.index 5+6 ≤ 20*(n+1)^2 := by
    rw [maskCell_frame_read fv 4 (by decide),maskCell_frame_read fv 0 (by decide),maskCell_frame_read fv 5 (by decide),hi,hN,hj]
    exact maskCell_entry_cost_le i.isLt.le j.isLt.le
  have cost₄ : a.index 4*(4*a.index 0+5)+4*a.index 5+6 ≤ 20*(n+1)^2 := by
    rw [maskCell_frame_read fa 4 (by decide),maskCell_frame_read fa 0 (by decide),maskCell_frame_read fa 5 (by decide),hi,hN,hj]
    exact maskCell_entry_cost_le i.isLt.le j.isLt.le
  refine ⟨_,t,?_,ez.seq (e₁.seq (e₂.seq (e₃.seq (ec.seq es)))),?_,?_,accessFrame_trans fa fs⟩
  · have hb : 0 < (n+1)^2 := by positivity
    omega
  · simp [ds,a,Memory.putData,val,G]
  · intro p hp hne
    rw [ds,Function.update_of_ne hne]
    exact (maskCell_high_after_load (show a.data = Function.update w.data 3 val from rfl) (by decide) p hp).trans (highW p hp)

end Elimination

/-! One fixed nested loop materializes the entire padded Gram matrix. The matrix and flags
are disjoint from the output, and only the low scratch cells and the output interval change. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant Matrix

def maskScratch : Finset ℕ := {8,9,10}

def uniformMaskTable : Block := .forRowsCols 4 0 5 0 uniformMaskCell

def maskTableCost (n : ℕ) : ℕ := n*(n*(90*(n+1)^2+3)+5)+2

private theorem maskTable_cell_offset_lt {n : ℕ} (i j : Fin n) : i.val*n+j.val < n*n := by
  simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt

theorem uniformMaskTable_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (S : Finset (Fin n)) (hN : m.index 0=n)
    (hzero : m.index 14=0) (hG : 7 ≤ m.index 17) (hf : 7 ≤ m.index 18) (ho : 7 ≤ m.index 1)
    (hgo : m.index 17+n*n ≤ m.index 1) (hfo : m.index 18+n ≤ m.index 1)
    (hm : ∀ p, P (m.data p)) (h0 : P 0) (h1 : P 1)
    (hflag : ∀ k : Fin n, m.data (m.index 18+k.val) = flag S k) :
    ∃ t k, k ≤ maskTableCost n ∧ Block.Eval (fun s => ∀p,P (s.data p)) uniformMaskTable m k t ∧
      uniformMatrix n (m.index 1) t = maskGram (uniformMatrix n (m.index 17) m) (flag S) ∧
      (∀ a, 7 ≤ a → (a < m.index 1 ∨ m.index 1+n*n ≤ a) → t.data a = m.data a) ∧
      (∀ p, p ∉ ({4,5,8,9,10} : Finset ℕ) → t.index p = m.index p) := by
  let T := maskGram (uniformMatrix n (m.index 17) m) (flag S)
  let out := m.index 1
  have callback (i j : Fin n) (s : Memory K) (h : FillState P maskScratch out (i.val*n+j.val) T m s)
      (hi : s.index 4=i.val) (hj : s.index 5=j.val) :
      ∃ k t, k ≤ 90*(n+1)^2 ∧ Block.Eval (fun w => ∀p,P (w.data p)) uniformMaskCell s k t ∧
      t.data (out+i.val*n+j.val)=T i j ∧
      (∀ p,7≤ p → p≠out+i.val*n+j.val → t.data p=s.data p) ∧
      (∀ p ∉ maskScratch, t.index p = s.index p) := by
    have f0 := h.index 0 (by decide)
    have f1 := h.index 1 (by decide)
    have f14 := h.index 14 (by decide)
    have f17 := h.index 17 (by decide)
    have f18 := h.index 18 (by decide)
    have hstored (k : Fin n) : s.data (s.index 18+k.val) = flag S k := by
      rw [f18,h.other _ (by omega) (Or.inl (by dsimp [out]; omega)),hflag]
    have gmat : uniformMatrix n (s.index 17) s = uniformMatrix n (m.index 17) m := by
      rw [f17]
      ext i j
      have hlt := maskTable_cell_offset_lt i j
      exact h.other _ (by omega) (Or.inl (by dsimp [out]; omega))
    obtain ⟨k,t,hk,he,write,other,idx⟩ := uniformMaskCell_spec P s n S i j (f0.trans hN) hi hj
      (f14.trans hzero) (f17 ▸ hG) (f18 ▸ hf) h.valid h0 h1 hstored
    rw [f1,gmat] at write
    rw [f1] at other
    refine ⟨k,t,hk,he,write,other,?_⟩
    intro p hp
    have hnot : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 := by simpa [maskScratch] using hp
    exact idx p hnot.1 hnot.2.1 hnot.2.2
  obtain ⟨t,k,hk,he,h⟩ := uniform_tabulate P uniformMaskCell maskScratch 0 0 out (90*(n+1)^2) T m
    hm ho hN hN (by decide) (by decide) (by decide) (by decide) callback
  refine ⟨t,k,hk,he,?_,h.other,h.index⟩
  ext i j
  exact h.done_ i j (maskTable_cell_offset_lt i j)

end Elimination

/-! A single fixed RAM program for deciding independence from an explicit live mask.
The same code and two work tables serve all inputs and dimensions, including zero. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant Matrix

/-- Compose the dimension-independent mask-table writer with the dimension-independent determinant. -/
def uniformMaskedDecision : Block :=
  .seq uniformMaskTable (uniformDetBlock uniformBirdCell)

def decisionCost (n : ℕ) : ℕ := maskTableCost n + 2000*(n+1)^7

theorem uniformMaskedDecision_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K → Prop) (m : Memory K) (n : ℕ) (S : Finset (Fin n)) (hN : m.index 0=n)
    (hzero : m.index 14=0) (hG : 7 ≤ m.index 17) (hf : 7 ≤ m.index 18) (ho : 7 ≤ m.index 1)
    (hgo : m.index 17+n*n ≤ m.index 1) (hfo : m.index 18+n ≤ m.index 1)
    (hw1 : m.index 1+n*n ≤ m.index 11) (hw2 : m.index 11+n*n ≤ m.index 12)
    (hm : ∀ p, P (m.data p)) (h0 : P 0) (h1 : P 1) (hneg : ∀ x,P x → P (-x))
    (hflag : ∀ i : Fin n, m.data (m.index 18+i.val) = flag S i)
    (hreg : let T := maskGram (uniformMatrix n (m.index 17) m) (flag S)
      ∀ k< n, ∀ r : BirdRegister n, P (r.read T (birdLayer T k))) :
    ∃ t k, k ≤ decisionCost n ∧ Block.Eval (fun s => ∀p,P (s.data p)) uniformMaskedDecision m k t ∧
      t.data 6 = (maskGram (uniformMatrix n (m.index 17) m) (flag S)).det ∧
      (∀ a, 7 ≤ a → a < m.index 1 → t.data a = m.data a) ∧
      (∀ p, p ∉ ({2,3,4,5,6,7,8,9,10,13} : Finset ℕ) → t.index p = m.index p) := by
  obtain ⟨u,c,hc,e,hmat,hframe,hi⟩ := uniformMaskTable_spec P m n S hN hzero hG hf ho hgo hfo hm h0 h1 hflag
  have f0 := hi 0 (by decide)
  have f1 := hi 1 (by decide)
  have f11 := hi 11 (by decide)
  have f12 := hi 12 (by decide)
  have f14 := hi 14 (by decide)
  obtain ⟨t,c',hc',e',hv,hd⟩ := uniformDetBlock_spec uniformBirdCell uniformBirdCell_spec P u n
    (f0.trans hN) (f1 ▸ ho) (by rw [f1,f11]; exact hw1) (by rw [f11,f12]; exact hw2)
    (f14.trans hzero) e.safe_end h0 h1 hneg (by rw [f1,hmat]; exact hreg)
  refine ⟨t,c+c',Nat.add_le_add hc hc',e.seq e',?_,?_,?_⟩
  · rwa [f1,hmat] at hv
  · intro a ha hlow
    rw [f11,f12] at hd
    exact (hd a ha (Or.inl (by omega)) (Or.inl (by omega))).trans (hframe a ha (Or.inl hlow))
  · intro p hp
    exact (uniformDet_address_frame e' p hp).trans (hi p (by simp_all))

private theorem maskGram_entry {K : Type*} [Field K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (S : Finset (Fin n)) (i j : Fin n) :
    maskGram G (flag S) i j = if i ∈ S ∧ j ∈ S then G i j else if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; by_cases hi : i∈S <;> simp [flag,maskGram,hi]
  · by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [flag,maskGram,h,hi,hj]

/-- The determinant register budget needs only the size of the original Gram coefficients.
It can be reused unchanged on every candidate. -/
theorem masked_bird_bits {n B M : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n))
    (hG : ∀ i j, ratBits (G i j) ≤ B) (hb : 3 ≤ B) (hM : detRegisterBits n B ≤ M) :
    let T := maskGram G (flag S)
    ∀ k< n, ∀ r : BirdRegister n, ratBits (r.read T (birdLayer T k)) ≤ M := by
  let T := maskGram G (flag S)
  have hs (i j : Fin n) : ratBits (T i j) ≤ B := by
    rw [show T = maskGram G (flag S) from rfl,maskGram_entry]
    split
    · exact hG i j
    · split <;> exact hb
  change ∀k< n, ∀r : BirdRegister n, ratBits (r.read T (birdLayer T k)) ≤ M
  intro k hk r
  apply (birdRegister_bits T hs k r).trans
  apply LE.le.trans _ hM
  unfold detRegisterBits
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk.le 2)) 3

end Elimination

/-! A single fixed scalar/address-RAM probe inserts one candidate, tests its masked Gram
determinant and erases it on dependence. Its workspace layout is independent of all answers. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant Matrix

structure BasisLayout (n : ℕ) where
  gram : ℕ
  flags : ℕ
  mask : ℕ
  workA : ℕ
  workB : ℕ
  low : 7 ≤ gram
  beforeFlags : gram+n*n ≤ flags
  beforeMask : flags+n ≤ mask
  beforeA : mask+n*n ≤ workA
  beforeB : workA+n*n ≤ workB

/-- The live basis workspace and its fixed header registers. -/
structure BasisState {K : Type} [Field K] {n : ℕ} (l : BasisLayout n)
    (G : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) (m : Memory K) : Prop where
  dim : m.index 0=n
  maskPtr : m.index 1=l.mask
  workAPtr : m.index 11=l.workA
  workBPtr : m.index 12=l.workB
  zeroIdx : m.index 14=0
  gramPtr : m.index 17=l.gram
  flagsPtr : m.index 18=l.flags
  gram : uniformMatrix n l.gram m=G
  flags : ∀ i : Fin n, m.data (l.flags+i.val)=flag S i

def basisHeader : Finset ℕ := {0,1,11,12,14,17,18}

private theorem BasisState.transport {K : Type} [Field K] {n : ℕ} {l : BasisLayout n}
    {G : Matrix (Fin n) (Fin n) K} {S S' : Finset (Fin n)} {m t : Memory K} (s : BasisState l G S m)
    (idx : ∀ p ∈ basisHeader, t.index p = m.index p)
    (data : ∀ p, 7≤ p → p< l.flags → t.data p=m.data p)
    (flags : ∀ i : Fin n, t.data (l.flags+i.val) = flag S' i) : BasisState l G S' t := by
  refine ⟨(idx 0 (by decide)).trans s.dim,(idx 1 (by decide)).trans s.maskPtr,
    (idx 11 (by decide)).trans s.workAPtr,(idx 12 (by decide)).trans s.workBPtr,
    (idx 14 (by decide)).trans s.zeroIdx,(idx 17 (by decide)).trans s.gramPtr,
    (idx 18 (by decide)).trans s.flagsPtr,?_,flags⟩
  rw [← s.gram]; ext i j
  have off : i.val*n+j.val < n*n := by
    simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt
  have hb := l.beforeFlags; have hl := l.low
  exact data _ (by omega) (by omega)

private theorem BasisState.updated {K : Type} [Field K] {n : ℕ} {l : BasisLayout n}
    {G : Matrix (Fin n) (Fin n) K} {S S' : Finset (Fin n)} {m t : Memory K} (s : BasisState l G S m)
    (j : Fin n) (idx : accessFrame m t)
    (data : ∀ p,7≤ p → p≠l.flags+j.val → t.data p=m.data p)
    (hn : t.data (l.flags+j.val)=flag S' j)
    (hother : ∀i≠j, flag S' i = (flag S i : K)) : BasisState l G S' t := by
  apply s.transport (fun p hp => by
    simp only [basisHeader,Finset.mem_insert,Finset.mem_singleton] at hp
    exact idx p (by omega) (by omega) (by omega))
    (fun p h hp => data p h (by omega))
  intro i
  by_cases he : i=j
  · simpa [he] using hn
  · have hf := l.beforeFlags; have hl := l.low
    rw [data _ (by omega) (fun h => he (Fin.ext (Nat.add_left_cancel h))),s.flags,hother i he]

def uniformBasisProbe : Block :=
  .seq (writeFlag 1) (.seq uniformMaskedDecision clearIfZero)

def basisProbeCost (n : ℕ) := decisionCost n+8*n+18

/-- The same finite block processes every fresh column in every dimension. All actual scalar
values satisfy `P`, including cells inside both of the determinant's scratch tables. -/
theorem uniformBasisProbe_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (l : BasisLayout n) (G : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n))
    (P : K → Prop) (m : Memory K) (j : Fin n) (hs : BasisState l G S m)
    (hj : m.index 19=j.val) (fresh : j∉S) (hm : ∀i,P (m.data i))
    (h0 : P 0) (h1 : P 1) (hneg : ∀ x,P x → P (-x))
    (hreg : let T := maskGram G (flag (insert j S))
      ∀ k< n,∀ r : BirdRegister n, P (r.read T (birdLayer T k))) :
    let selected := if determinant (maskGram G (flag (insert j S)))=0 then S else insert j S
    ∃ t k, k ≤ basisProbeCost n ∧ Block.Eval (fun w => ∀i,P (w.data i)) uniformBasisProbe m k t ∧
      BasisState l G selected t ∧ t.index 19=j.val ∧ (∀ p, 15 ≤ p → t.index p = m.index p) ∧
      ∀ p, 7 ≤ p → p < l.flags → t.data p = m.data p := by
  let V := insert j S
  let D := (maskGram G (flag V)).det
  let R := if D=0 then S else V
  have hfg : 7 ≤ l.flags := l.low.trans ((Nat.le_add_right l.gram _).trans l.beforeFlags)
  have hmo : 7 ≤ l.mask := hfg.trans ((Nat.le_add_right l.flags _).trans l.beforeMask)
  obtain ⟨u,k,hk,e₁,val₁,data₁,idx₁⟩ := writeFlag_spec P m 1 n j hs.zeroIdx hj
    hm (by simpa using h1)
  rw [hs.flagsPtr] at val₁ data₁
  have us : BasisState l G V u := hs.updated j idx₁ data₁
    (by simpa [V,flag] using val₁) (fun i hi => by simp [V,flag,hi])
  have uj : u.index 19=j.val := (idx₁ 19 (by decide) (by decide) (by decide)).trans hj
  have ug : uniformMatrix n (u.index 17) u=G := by rw [us.gramPtr,us.gram]
  obtain ⟨v,k',hk',e₂,val₂,data₂,idx₂⟩ := uniformMaskedDecision_spec P u n V us.dim us.zeroIdx
    (us.gramPtr ▸ l.low) (us.flagsPtr ▸ hfg) (us.maskPtr ▸ hmo)
    (by rw [us.gramPtr,us.maskPtr]; exact l.beforeFlags.trans ((Nat.le_add_right l.flags _).trans l.beforeMask))
    (by rw [us.flagsPtr,us.maskPtr]; exact l.beforeMask) (by rw [us.maskPtr,us.workAPtr]; exact l.beforeA)
    (by rw [us.workAPtr,us.workBPtr]; exact l.beforeB) e₁.safe_end h0 h1 hneg
    (by rw [us.flagsPtr]; exact us.flags) (by rw [ug]; exact hreg)
  rw [ug] at val₂
  rw [us.maskPtr] at data₂
  have vf (p : ℕ) (hp : p ∈ basisHeader) : v.index p=u.index p := idx₂ p (by
    simp only [basisHeader,Finset.mem_insert,Finset.mem_singleton] at hp ⊢; omega)
  have vs : BasisState l G V v := us.transport vf
    (fun p h hp => data₂ p h (hp.trans_le ((Nat.le_add_right l.flags _).trans l.beforeMask)))
    (fun i => (data₂ _ (by omega) (by have h:=l.beforeMask; omega)).trans (us.flags i))
  have vj : v.index 19=j.val := (idx₂ 19 (by decide)).trans uj
  obtain ⟨t,k'',hk'',e₃,val₃,data₃,idx₃⟩ := clearIfZero_spec P v n j vs.zeroIdx vj
    (vs.flagsPtr ▸ hfg) e₂.safe_end h0
  rw [vs.flagsPtr] at val₃ data₃
  have vr : v.data 6=D := val₂
  have ts : BasisState l G R t := vs.updated j idx₃ data₃ (by
    rw [val₃,vr,vs.flags]; by_cases h : D=0 <;> simp [R,V,flag,h,fresh]) (fun i hi => by
      by_cases h : D=0 <;> simp [R,V,flag,h,hi])
  refine ⟨t,k+(k'+k''),?_,e₁.seq (e₂.seq e₃),?_,(idx₃ 19 (by decide) (by decide) (by decide)).trans vj,?_,?_⟩
  · unfold basisProbeCost; omega
  · simpa only [determinant_eq] using (show BasisState l G (if D=0 then S else V) t from ts)

  · intro p hp
    have hnd : p ∉ ({2,3,4,5,6,7,8,9,10,13} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact (idx₃ p (by omega) (by omega) (by omega)).trans
      ((idx₂ p hnd).trans (idx₁ p (by omega) (by omega) (by omega)))
  · intro p hp hf
    have hm' := l.beforeMask
    exact (data₃ p hp (by omega)).trans ((data₂ p hp (by omega)).trans (data₁ p hp (by omega)))

end Elimination

/-! An existing rectangular-matrix allocation contains the entire rank-scan workspace. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant TruthMines.Core.Optimization.UniformLinearSolver.Geometry Matrix

/-- Reuse the inverse and minor buffers for the active flags and masked Gram matrix. -/
def layoutForGram {r n : ℕ} (l : GramLayout r n) : BasisLayout r where
  gram := l.g
  flags := l.inv
  mask := l.sub
  workA := l.workA
  workB := l.workB
  low := by have a:=l.minimum; have b:=l.d_tr; have c:=l.tr_g; omega
  beforeFlags := l.g_inv
  beforeMask := by
    have a:=l.inv_left; have b:=l.left_out; have c:=l.out_sub; have h:=Nat.le_mul_self r; omega
  beforeA := l.sub_workA
  beforeB := l.workA_workB

def basisSettings : List (ℕ × ℕ) := [(0,50),(1,58),(11,59),(12,60),(17,54),(18,55)]

def prepareBasis : Block := .seq (indexMoves basisSettings) clearFlags

/-- Initialize the scalar-bank flags without changing the input matrix or its allocation. -/
theorem prepareBasis_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r n : ℕ} (l : GramLayout r n) (G : Matrix (Fin r) (Fin r) K) (P : K→Prop) (m : Memory K)
    (h : GramHeader l m) (hg : uniformMatrix r l.g m = G) (hm : m.AllData P) (h0 : P 0) :
    ∃ t c, c ≤ 6+clearFlagsCost r ∧ Block.Eval (Memory.AllData P) prepareBasis m c t ∧
      BasisState (layoutForGram l) G ∅ t ∧ GramHeader l t ∧
      ∀ p,7≤ p → p< l.inv → t.data p=m.data p := by
  let u := movedIndices m basisSettings
  have eu : Block.Eval (Memory.AllData P) (indexMoves basisSettings) m 6 u := indexMoves_eval P m hm _
  have params : u.index 0=r ∧ u.index 1=l.sub ∧ u.index 11=l.workA ∧ u.index 12=l.workB ∧
      u.index 14=0 ∧ u.index 17=l.g ∧ u.index 18=l.inv := by
    simp [u,basisSettings,movedIndices,h.rows,h.sub,h.a,h.b,h.zero,h.g,h.inv]
  obtain ⟨p0,p1,p11,p12,p14,p17,p18⟩ := params
  have h7 := (layoutForGram l).low
  change 7≤ l.g at h7
  have hbase := l.g_inv
  obtain ⟨t,c,hc,et,flags,ha,hd⟩ := clearFlags_spec P u r l.inv p0 p14 p18 (by omega) eu.safe_end h0
  have frame (p : ℕ) (hp : 7≤ p) (hl : p< l.inv) : t.data p=m.data p :=
    (hd p hp (Or.inl hl)).trans (congrFun (movedIndices_data m basisSettings) p)
  refine ⟨t,6+c,Nat.add_le_add_left hc 6,eu.seq et,⟨(ha 0 (by decide) (by decide) (by decide) (by decide)).trans p0,
    (ha 1 (by decide) (by decide) (by decide) (by decide)).trans p1,
    (ha 11 (by decide) (by decide) (by decide) (by decide)).trans p11,
    (ha 12 (by decide) (by decide) (by decide) (by decide)).trans p12,
    (ha 14 (by decide) (by decide) (by decide) (by decide)).trans p14,
    (ha 17 (by decide) (by decide) (by decide) (by decide)).trans p17,
    (ha 18 (by decide) (by decide) (by decide) (by decide)).trans p18,?_,fun i=>by simpa [flag,layoutForGram] using flags i⟩,?_,frame⟩
  · rw [←hg]; ext i j
    have off : i.val*r+j.val < r*r := by
      simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using (finProdFinEquiv (i,j)).isLt
    change t.data (l.g+i.val*r+j.val)=m.data (l.g+i.val*r+j.val)
    exact frame _ (by omega) (by omega)
  · apply h.of_frame
    intro p hp
    exact (ha p (by omega) (by omega) (by omega) (by omega)).trans <|
      movedIndices_other m basisSettings p (by simp [basisSettings];omega)

end Elimination

/-! An adaptive independent-column scan compiled to a single fixed program. The public
candidate order is `n-1,…,1,0`, matching the list-based solver. The integer counter is maintained by the RAM itself. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant Matrix Submodule
open scoped Matrix

def suffixOrder (n k : ℕ) := (List.finRange n).drop (n-k)

private theorem suffixOrder_succ {n k : ℕ} (hk:k< n) :
    suffixOrder n (k+1) = (⟨n-(k+1),by omega⟩ : Fin n) :: suffixOrder n k := by
  have h : n-(k+1) < (List.finRange n).length := by simp; omega
  have e : n-(k+1)+1=n-k := by omega
  simpa [suffixOrder,List.getElem_finRange,e] using List.drop_eq_getElem_cons h

private theorem scanMem {K : Type} [Field K] [LinearOrder K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) (js : List (Fin n)) (i : Fin n) : i∈scanMask G js → i∈js := by
  induction js with
  | nil => simp [scanMask]
  | cons j js ih =>
    intro h
    simp only [scanMask] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- The actual contents represented by the boolean flags after `k` candidate visits. -/
def visitedBasis {K : Type} [Field K] [LinearOrder K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (k : ℕ) :=
  scanMask G (suffixOrder n k)

@[simp] theorem visitedBasis_full {K : Type} [Field K] [LinearOrder K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) : visitedBasis G n = scanMask G (List.finRange n) := by
  simp [visitedBasis,suffixOrder]

private theorem BasisState.putCounter {K : Type} [Field K] {n : ℕ} {l : BasisLayout n}
    {G : Matrix (Fin n) (Fin n) K} {S : Finset (Fin n)} {m : Memory K} (s : BasisState l G S m)
    (p k : ℕ) (hp : 18< p) : BasisState l G S (m.putIndex p k) := by
  have f (a : ℕ) (ha:a< p) : (m.putIndex p k).index a = m.index a := by simp [Memory.putIndex,ha.ne]
  exact ⟨(f 0 (by omega)).trans s.dim,(f 1 (by omega)).trans s.maskPtr,(f 11 (by omega)).trans s.workAPtr,
    (f 12 (by omega)).trans s.workBPtr,(f 14 (by omega)).trans s.zeroIdx,(f 17 (by omega)).trans s.gramPtr,
    (f 18 (by omega)).trans s.flagsPtr,s.gram,s.flags⟩

def uniformBasisScan : Block := .seq (.op (.addrCopy 19 0))
  (.forRange 20 0 (.seq (.op (.decr 19 19)) uniformBasisProbe))

def basisScanCost (n : ℕ) : ℕ := 1+(n*((1+basisProbeCost n)+3)+2)

/-- One fixed program computes the same basis mask as the executable rectangular solver.
The initial Gram table and its header are preserved and every visited scalar satisfies `P`. -/
theorem uniformBasisScan_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (l : BasisLayout n) (G : Matrix (Fin n) (Fin n) K) (P : K → Prop) (m : Memory K)
    (hs : BasisState l G ∅ m) (hm : ∀i,P (m.data i)) (h0 : P 0) (h1 : P 1) (hneg : ∀ x,P x → P (-x))
    (hreg : ∀S : Finset (Fin n),let T := maskGram G (flag S)
      ∀ k< n,∀ r : BirdRegister n, P (r.read T (birdLayer T k))) :
    ∃ t steps, steps ≤ basisScanCost n ∧ Block.Eval (fun w => ∀i,P (w.data i)) uniformBasisScan m steps t ∧
      BasisState l G (visitedBasis G n) t ∧ (∀p,21≤ p → t.index p=m.index p) ∧
      ∀p,7≤ p → p< l.flags → t.data p=m.data p := by
  let safe := fun w : Memory K => ∀i,P (w.data i)
  let first := m.putIndex 19 (m.index 0)
  have efirst : Block.Eval safe (.op (.addrCopy 19 0)) m 1 first := Block.Eval.op_addrCopy _ _ _ hm hm
  let I (k : ℕ) (s : Memory K) := BasisState l G (visitedBasis G k) s ∧ s.index 20=k ∧
    s.index 19=n-k ∧ safe s ∧ (∀p,21≤ p → s.index p=m.index p) ∧
    ∀p,7≤ p → p< l.flags → s.data p=m.data p
  have ini : I 0 (first.putIndex 20 0) := by
    refine ⟨?_,by simp,?_,hm,?_,fun _ _ _ => rfl⟩
    · have z : visitedBasis G 0=∅ := by
        change scanMask G ((List.finRange n).drop (n-0))=∅
        rw [List.drop_eq_nil_iff.mpr (by simp)];rfl
      rw [z];exact (hs.putCounter 19 (m.index 0) (by decide)).putCounter 20 0 (by decide)
    · simp [first,hs.dim]
    · intro p hp; simp [first,Memory.putIndex,show p≠19 by omega,show p≠20 by omega]
  have adv (k : ℕ) (hk : k< n) (s : Memory K) (h : I k s) :
      ∃ t c,c≤1+basisProbeCost n ∧ Block.Eval safe (.seq (.op (.decr 19 19)) uniformBasisProbe) s c t ∧
        I (k+1) (t.putIndex 20 (t.index 20+1)) := by
    let j : Fin n := ⟨n-(k+1),by omega⟩
    let u := s.putIndex 19 (s.index 19-1)
    have eu : Block.Eval safe (.op (.decr 19 19)) s 1 u := Block.Eval.op_decr _ _ _ h.2.2.2.1 h.2.2.2.1
    have uj : u.index 19=j.val := by simp [u,j,h.2.2.1,Nat.sub_sub]
    have hf : j ∉ visitedBasis G k := by
      intro hj
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (scanMem G _ j hj)
      have hv := congrArg Fin.val he
      simp only [suffixOrder,List.getElem_drop,List.getElem_finRange,Fin.val_cast, j] at hv
      omega
    obtain ⟨t,c,hc,he,ht,tj,tf,td⟩ := uniformBasisProbe_spec l G (visitedBasis G k) P u j
      (h.1.putCounter 19 _ (by decide)) uj hf h.2.2.2.1 h0 h1 hneg (hreg _)
    have hs' : BasisState l G (visitedBasis G (k+1)) t := by
      unfold visitedBasis
      rw [suffixOrder_succ hk]
      change BasisState l G (if determinant (maskGram G (flag (insert j (visitedBasis G k))))=0 then visitedBasis G k else insert j (visitedBasis G k)) t
      exact ht
    have tc : t.index 20=k := (tf 20 (by decide)).trans (by simpa [u] using h.2.1)
    exact ⟨t,1+c,Nat.add_le_add_left hc 1,eu.seq he,hs'.putCounter 20 _ (by decide),
      by simp [tc],by simp [tj,j],he.safe_end,fun p hp =>
        (Memory.putIndex_ne _ (by omega) _).trans ((tf p (by omega)).trans
          ((Memory.putIndex_ne _ (by omega) _).trans (h.2.2.2.2.1 p hp))),
      fun p hp hf => (td p hp hf).trans (h.2.2.2.2.2 p hp hf)⟩
  obtain ⟨t,k,hk,he,ht⟩ := Block.Eval.forRange_invariant
    (body:=.seq (.op (.decr 19 19)) uniformBasisProbe) 20 0 n (1+basisProbeCost n) I first hm ini
    (fun _ _ h => ⟨h.2.2.2.1,h.2.1,h.1.dim⟩) adv
  exact ⟨t,1+k,Nat.add_le_add_left hk 1,efirst.seq he,ht.1,ht.2.2.2.2⟩

/-- The visited flags certify independence, full column span and exact rank. -/
theorem visitedBasis_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    let S := visitedBasis (Aᵀ*A) n
    LinearIndepOn K A.col (S : Set (Fin n)) ∧ span K (A.col '' (S : Set (Fin n))) = span K (Set.range A.col) ∧
      S.card=A.rank := by
  let S := visitedBasis (Aᵀ*A) n
  obtain ⟨hi,hspan⟩ := scanMask_spec A (suffixOrder n n)
  have hf : span K (A.col '' (S : Set (Fin n))) = span K (Set.range A.col) := by
    apply le_antisymm (span_mono (Set.image_subset_range ..))
    apply span_le.mpr; rintro _ ⟨i,rfl⟩
    exact hspan i (by simp [suffixOrder])
  have hr : Set.range (fun i : S => A.col i) = A.col '' (S : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hs,rfl⟩; exact ⟨⟨i,hs⟩,rfl⟩
  refine ⟨hi,hf,?_⟩
  change S.card=A.rank
  have hcard := finrank_span_eq_card hi.linearIndependent
  change Module.finrank K (span K (Set.range (fun i : S => A.col i))) = _ at hcard
  rw [hr,hf,← A.rank_eq_finrank_span_cols] at hcard
  change A.rank=Fintype.card S at hcard
  exact (Fintype.card_coe S).symm.trans hcard.symm

/-- For rational input the same program obeys a fixed polynomial register bound separately
from the dimension-only step bound. The bit budget is reused across all probes. -/
theorem uniformBasisScan_rational {n : ℕ} (l : BasisLayout n) (G : Matrix (Fin n) (Fin n) ℚ)
    (B M : ℕ) (w : Memory ℚ) (hs : BasisState l G ∅ w) (hw : ∀i,ratBits (w.data i) ≤ M)
    (hG : ∀i j,ratBits (G i j) ≤ B) (hB : 3 ≤ B) (hM : detRegisterBits n B ≤ M) :
    ∃ t k,k ≤ basisScanCost n ∧ Block.Eval (fun s => ∀i,ratBits (s.data i) ≤ M) uniformBasisScan w k t ∧
      BasisState l G (visitedBasis G n) t ∧ (∀p,21≤ p → t.index p=w.index p) ∧
      ∀p,7≤ p → p< l.flags → t.data p=w.data p := by
  have h3 : 3 ≤ M := (Nat.le_add_right 3 _).trans hM
  exact uniformBasisScan_spec l G (fun q => ratBits q ≤ M) w hs hw h3 h3
    (fun x hx => by simpa only [StructuredRAM.ratBits_neg] using hx) (fun S => masked_bird_bits G S hG hB hM)

end Elimination

/-! One finite ordered-field RAM program computes a row basis from ordinary rectangular
input. Both the number of arithmetic steps and the bit size of every scalar are bounded. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant TruthMines.Core.Optimization.UniformLinearSolver.Geometry Matrix Submodule
open scoped Matrix BigOperators

def rectangularTape {K : Type} [Zero K] (r n : ℕ) (v : List K) : Matrix (Fin r) (Fin n) K :=
  fun i j => v[i.val*n+j.val]?.getD 0

def uniformRowBasisBlock : Block := .seq uniformGramInputBlock
  (.seq (gramProductPhase .gram) (.seq prepareBasis uniformBasisScan))

def uniformRowBasisProgram : Program := uniformRowBasisBlock.compile 0 ++ [.halt 0]

/-- The expression is a polynomial in the two input dimensions, independent of all scalar data. -/
def rowBasisTime (r n : ℕ) := 200*(r+n+1)^2 + (6+uniformTableTime r r (uniformRowDotCost r r n) +
  (6+clearFlagsCost r+basisScanCost r)) + 1

/-- Shared block and trace specification. The original rectangular table and the allocation
header survive the rank scan for subsequent linear solves. -/
theorem uniformRowBasisBlock_safe {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r n : ℕ) (v : List K) (P : K → Prop) (hinput : ∀ p : ℕ, P (v[p]?.getD 0))
    (h0 : P 0) (h1 : P 1) (hneg : ∀x,P x → P (-x))
    (hparts : ∀i j : Fin r,∀u : Finset (Fin n), P (∑ z ∈ u, rectangularTape r n v i z * rectangularTape r n v j z))
    (hreg : let A := rectangularTape r n v
      ∀S : Finset (Fin r),let T := maskGram (A*Aᵀ) (flag S)
      ∀k< r,∀ t : BirdRegister r,P (t.read T (birdLayer T k))) :
    let A := rectangularTape r n v
    let l := packedGramLayout r n
    ∃ t c,c+1 ≤ rowBasisTime r n ∧ Block.Eval (Memory.AllData P) uniformRowBasisBlock
      (start [r,n] v).memory c t ∧ BasisState (layoutForGram l) (A*Aᵀ) (visitedBasis (A*Aᵀ) r) t ∧
      GramHeader l t ∧ uniformRect r n l.d t=A := by
  let l := packedGramLayout r n
  let A := rectangularTape r n v
  obtain ⟨u,a,ha,ea,hu,au⟩ := uniformGramInputBlock_spec P r n v hinput
  change uniformRect r n l.d u=A at au
  obtain ⟨w,b,hb,eb,gw,fw⟩ := gramProductPhase_spec l .gram P u hu ea.safe_end (by
    change ∀ i j : Fin r,∀s : Finset (Fin n),P (∑ z ∈ s, uniformRect r n l.d u i z * uniformRect r n l.d u j z)
    rw [au];exact hparts)
  change uniformRect r r l.g w=uniformRect r n l.d u*(uniformRect r n l.d u)ᵀ at gw
  rw [au] at gw
  have wg : uniformMatrix r l.g w = A*Aᵀ := gw
  have lo:=l.minimum; have dt:=l.d_tr;have tg:=l.tr_g;have gi:=l.g_inv
  have il:=l.inv_left;have ll:=l.left_out;have os:=l.out_sub
  change GramPhaseFrame l l.g (r*r) u w at fw
  have aw : uniformRect r n l.d w=A := (fw.read lo (Or.inl (by omega)) (by omega)).trans au
  obtain ⟨x,c,hc,ec,hx,headerx,frame⟩ := prepareBasis_spec l _ P w (fw.header hu) wg eb.safe_end h0
  obtain ⟨t,d,hd,ed,ht,fi,fd⟩ := uniformBasisScan_spec (layoutForGram l) (A*Aᵀ) P x hx ec.safe_end h0 h1 hneg hreg
  have costb : b ≤ 6+uniformTableTime r r (uniformRowDotCost r r n) := hb
  refine ⟨t,a+(b+(c+d)),by unfold rowBasisTime;omega,ea.seq (eb.seq (ec.seq ed)),ht,?_,?_⟩
  · apply headerx.of_frame
    intro p hp
    rcases hp with rfl | hp
    · exact ht.zeroIdx.trans hx.zeroIdx.symm
    · exact fi p (by omega)
  · change uniformRect r n l.d t=A
    rw [←aw]; ext i j
    have off := rectOffset_lt i j
    have h7 : 7 ≤ l.d+i.val*n+j.val := by omega
    have hbefore : l.d+i.val*n+j.val < l.inv := by omega
    exact (fd _ h7 hbefore).trans (frame _ h7 hbefore)

/-- Arithmetic correctness and exact rank from the ordinary entry point and the actual halt. -/
theorem uniformRowBasisProgram_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r n : ℕ) (v : List K) :
    let A := rectangularTape r n v
    ∃k ≤ rowBasisTime r n,∃ tr : Fin (k+1)→State K,∃S : Finset (Fin r),
      Trace uniformRowBasisProgram (start [r,n] v) k tr ∧ (tr (Fin.last k)).output=some 0 ∧
      (∀i : Fin r,(tr (Fin.last k)).data ((packedGramLayout r n).inv+i.val)=flag S i) ∧
      LinearIndepOn K A.row (S : Set (Fin r)) ∧ span K (A.row '' (S : Set (Fin r)))=span K (Set.range A.row) ∧
      S.card=A.rank := by
  let A := rectangularTape r n v
  let S := visitedBasis (A*Aᵀ) r
  obtain ⟨t,c,hc,e,ht,_,_⟩ := uniformRowBasisBlock_safe r n v (fun _=>True) (fun _=>trivial)
    trivial trivial (fun _ _=>trivial) (fun _ _ _=>trivial) (fun _ _ _ _=>trivial)
  obtain ⟨tr,htr,halt,mem,_⟩ := e.halted_trace (tag:=0)
  obtain ⟨hi,hs,hr⟩ := visitedBasis_spec Aᵀ
  refine ⟨c+1,hc,tr,S,htr,halt,fun i=>?_,?_,?_,?_⟩
  · exact (congrArg (fun w : Memory K => w.data ((packedGramLayout r n).inv+i.val)) mem).trans (ht.flags i)
  · simpa [S] using hi
  · simpa [S] using hs
  · simpa [S] using hr

/-- Concrete polynomial bit budget for every scalar throughout the computation. -/
def rowBasisBits (r n B : ℕ) := max B (max (dotBitBound n B B) (detRegisterBits r (dotBitBound n B B)))

theorem uniformRowBasisProgram_rational (r n B : ℕ) (v : List ℚ) (hb : ∀ p : ℕ, ratBits (v[p]?.getD 0) ≤ B) :
    let A := rectangularTape r n v
    let S := visitedBasis (A*Aᵀ) r
    ∃ k ≤ rowBasisTime r n,∃tr : Fin (k+1) → State ℚ,
      Trace uniformRowBasisProgram (start [r,n] v) k tr ∧ (tr (Fin.last k)).output=some 0 ∧
      (∀i : Fin r,(tr (Fin.last k)).data ((packedGramLayout r n).inv+i.val)=flag S i) ∧
      ∀i,scalarBound (rowBasisBits r n B) (tr i) := by
  let A := rectangularTape r n v
  let S := visitedBasis (A*Aᵀ) r
  let M := rowBasisBits r n B
  let g := dotBitBound n B B
  have hB : B ≤ M := le_max_left ..
  have hg : g ≤ M := (le_max_left g _).trans (le_max_right ..)
  have hr : detRegisterBits r g ≤ M := (le_max_right g _).trans (le_max_right ..)
  have h3 : 3 ≤ g := Nat.le_add_right _ _
  have hA (i : Fin r) (j : Fin n) : ratBits (A i j) ≤ B := hb _
  obtain ⟨t,c,hc,e,ht,_,_⟩ := uniformRowBasisBlock_safe r n v (fun q=>ratBits q ≤ M)
    (fun p=>(hb p).trans hB) (h3.trans hg) (h3.trans hg) (fun q h=>by simpa [ratBits] using h)
    (fun i j u =>(dotProduct_partial_bits (A i) (A j) (hA i) (hA j) u).trans hg)
    (fun S=>masked_bird_bits (A*Aᵀ) S (matrix_product_bits A Aᵀ hA (fun i j=>hA j i)) h3 hr)
  obtain ⟨tr,htr,halt,mem,hs⟩ := e.halted_trace (tag:=0)
  exact ⟨c+1,hc,tr,htr,halt,fun i=>(congrArg (fun w : Memory ℚ=>w.data ((packedGramLayout r n).inv+i.val)) mem).trans (ht.flags i),hs⟩

end Elimination

/-! Reuse the completed mask as the general matrix input to the uniform inverse program. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM TruthMines.Core.Optimization.UniformLinearSolver.Geometry UniformDeterminant

/-- The determinant work area becomes the output and temporary area for the masked inverse. -/
def inverseLayout {r n : ℕ} (l : GramLayout r n) : GramLayout r 0 where
  d:=l.g
  tr:=l.g
  g:=l.sub
  inv:=l.workA
  left:=l.workB
  out:=l.workB
  sub:=l.workB
  workA:=l.workB+r*r
  workB:=l.workB+r*r+r*r
  minimum:=by have h:=l.minimum;have ht:=l.d_tr;have hg:=l.tr_g;omega
  d_tr:=by simp
  tr_g:=by have a:=l.g_inv;have b:=l.inv_left;have c:=l.left_out;have d:=l.out_sub;omega
  g_inv:=l.sub_workA
  inv_left:=l.workA_workB
  left_out:=by simp
  out_sub:=by simp
  sub_workA:=le_rfl
  workA_workB:=le_rfl

def inverseAlloc : List GramAllocOp :=
  [.copy 61 54,.copy 62 55,.copy 63 60,.set 64 1,.copy 52 54,.copy 53 54,.copy 54 58,
   .copy 55 59,.copy 56 60,.copy 57 60,.copy 58 60,.reserve 59 60 50 50,.reserve 60 59 50 50,.set 51 0]

/-- Retain the original Gram pointer and flags while the inverse subroutine uses its own header. -/
structure InverseSource {K : Type} {r n : ℕ} (l : GramLayout r n) (m : Memory K) : Prop where
  layout : GramHeader (inverseLayout l) m
  gram : m.index 61=l.g
  flags : m.index 62=l.inv
  result : m.index 63=l.workB
  one : m.index 64=1

theorem InverseSource.of_frame {K : Type} {r n : ℕ} {l : GramLayout r n} {s t : Memory K}
    (h : InverseSource l s) (hi : ∀p,p=14 ∨ 50≤ p → t.index p=s.index p) : InverseSource l t :=
  ⟨h.layout.of_frame (fun p hp=>hi p (hp.imp_right And.left)),(hi 61 (by decide)).trans h.gram,
    (hi 62 (by decide)).trans h.flags,(hi 63 (by decide)).trans h.result,(hi 64 (by decide)).trans h.one⟩

theorem inverseAlloc_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r n : ℕ}
    (l : GramLayout r n) (P : K→Prop) (s : Memory K) (h : GramHeader l s) (hs : s.AllData P) :
    ∃t c,c≤100*(r+1)^2 ∧ Block.Eval (Memory.AllData P) (gramAllocCode inverseAlloc) s c t ∧
      InverseSource l t ∧ t.data=s.data := by
  obtain ⟨t,e,hd,hi⟩ := gramAllocCode_eval P s s.index inverseAlloc
    (by simp [inverseAlloc,GramAllocOp.allowed,CellScratchOK]) hs (fun _ _ _=>rfl)
  refine ⟨t,_,?_,e,?_,hd⟩
  · simp [inverseAlloc,gramAllocCost,GramAllocOp.cost,GramAllocOp.indexAfter,h.rows,h.zero]
    nlinarith [Nat.zero_le (r^2)]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · constructor <;> rw [hi _ (by decide) (by decide)] <;>
        simp [inverseLayout,inverseAlloc,gramAllocIndex,GramAllocOp.indexAfter,h.rows,h.zero,h.g,h.sub,h.inv,h.a,h.b]
    all_goals
      rw [hi _ (by decide) (by decide)]
      simp [inverseAlloc,gramAllocIndex,GramAllocOp.indexAfter,h.g,h.inv,h.b]

end Elimination

/-! Rebuild the final mask after a scan, before computing the inverse. An unsuccessful
last probe may have temporarily written a different table. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM TruthMines.Core.Optimization.UniformLinearSolver.Geometry UniformDeterminant Matrix

structure RebuiltMask {K : Type} [Field K] {r n : ℕ} (l : GramLayout r n)
    (G : Matrix (Fin r) (Fin r) K) (S : Finset (Fin r)) (s : Memory K) : Prop where
  source : InverseSource l s
  masked : uniformRect r r l.sub s=maskGram G (flag S)
  gram : uniformRect r r l.g s=G
  flags : ∀i : Fin r,s.data (l.inv+i.val)=flag S i

def rebuildMask : Block := .seq uniformMaskTable (gramAllocCode inverseAlloc)

theorem rebuildMask_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r n : ℕ}
    (l : GramLayout r n) (G : Matrix (Fin r) (Fin r) K) (S : Finset (Fin r)) (P : K→Prop)
    (m : Memory K) (hs : BasisState (layoutForGram l) G S m) (hh : GramHeader l m)
    (hm : m.AllData P) (h0 : P 0) (h1 : P 1) :
    ∃t c,c ≤ maskTableCost r+100*(r+1)^2 ∧ Block.Eval (Memory.AllData P) rebuildMask m c t ∧
      RebuiltMask l G S t := by
  have lo:=l.minimum;have dt:=l.d_tr;have tg:=l.tr_g;have gi:=l.g_inv;have il:=l.inv_left
  have lr:=l.left_out;have os:=l.out_sub;have r2:=Nat.le_mul_self r
  have mg : m.index 17=l.g := hs.gramPtr
  have mf : m.index 18=l.inv := hs.flagsPtr
  have mo : m.index 1=l.sub := hs.maskPtr
  obtain ⟨u,k,hk,e,um,uf,ui⟩ := uniformMaskTable_spec P m r S hs.dim hs.zeroIdx (by omega) (by omega)
    (by omega) (by omega) (by omega) hm h0 h1 (by rw [mf];exact hs.flags)
  rw [mg,mo,show uniformMatrix r l.g m=G from hs.gram] at um
  rw [mo] at uf
  have uh : GramHeader l u := hh.of_frame (fun p hp=>ui p (by
    simp only [Finset.mem_insert,Finset.mem_singleton];omega))
  obtain ⟨t,c,hc,et,head,dat⟩ := inverseAlloc_spec l P u uh e.safe_end
  refine ⟨t,k+c,Nat.add_le_add hk hc,e.seq et,head,?_,?_,?_⟩
  · ext i j
    exact (congrFun dat _).trans (congrFun (congrFun um i) j)
  · ext i j
    have h:=rectOffset_lt i j
    exact (congrFun dat _).trans ((uf (l.g+i.val*r+j.val) (by omega) (Or.inl (by omega))).trans
      (congrFun (congrFun hs.gram i) j))
  · intro i
    exact (congrFun dat _).trans ((uf _ (by omega) (Or.inl (by omega))).trans (hs.flags i))

end Elimination

/-! A single linear-time scalar/address-RAM loop applies a selected-coordinate mask in place. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM TruthMines.Core.Optimization.UniformLinearSolver.Geometry

def vectorMaskCell : Block := .straight
  [.load 4 65,.load 5 66,.mul 5 4 5,.store 66 5,.incr 65 65,.incr 66 66]

private theorem vectorMaskCell_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K→Prop) (m : Memory K) (h66 : 7≤ m.index 66) (hm : m.AllData P)
    (hv : P (m.data (m.index 65)*m.data (m.index 66))) :
    ∃t,Block.Eval (Memory.AllData P) vectorMaskCell m 6 t ∧
      t.data (m.index 66)=m.data (m.index 65)*m.data (m.index 66) ∧
      (∀p,7≤ p → p≠m.index 66 → t.data p=m.data p) ∧ t.index 65=m.index 65+1 ∧
      t.index 66=m.index 66+1 ∧ ∀p,p≠65→p≠66→t.index p=m.index p := by
  let a := m.putData 4 (m.data (m.index 65))
  let b := a.putData 5 (a.data (a.index 66))
  let c := b.putData 5 (b.data 4*b.data 5)
  let d := c.putData (c.index 66) (c.data 5)
  let e := d.putIndex 65 (d.index 65+1)
  let t := e.putIndex 66 (e.index 66+1)
  have ea : Block.Eval (Memory.AllData P) (.op (.load 4 65)) m 1 a := Block.Eval.op_load _ _ _ hm (hm.putData _ (hm _))
  have eb : Block.Eval (Memory.AllData P) (.op (.load 5 66)) a 1 b := Block.Eval.op_load _ _ _ ea.safe_end (ea.safe_end.putData _ (ea.safe_end _))
  have hb : b.data 4*b.data 5=m.data (m.index 65)*m.data (m.index 66) := by
    simp [a,b,show m.index 66≠4 by omega]
  have ec : Block.Eval (Memory.AllData P) (.op (.mul 5 4 5)) b 1 c :=
    Block.Eval.op_mul _ _ _ _ eb.safe_end (eb.safe_end.putData _ (hb ▸ hv))
  have ed : Block.Eval (Memory.AllData P) (.op (.store 66 5)) c 1 d :=
    Block.Eval.op_store _ _ _ ec.safe_end (ec.safe_end.putData _ (ec.safe_end _))
  have ee : Block.Eval (Memory.AllData P) (.op (.incr 65 65)) d 1 e := Block.Eval.op_incr _ _ _ ed.safe_end ed.safe_end
  have et : Block.Eval (Memory.AllData P) (.op (.incr 66 66)) e 1 t := Block.Eval.op_incr _ _ _ ee.safe_end ee.safe_end
  refine ⟨t,ea.seq (eb.seq (ec.seq (ed.seq (ee.seq (et.seq (.skip et.safe_end)))))),?_,?_,by simp [t,e,d,c,b,a],by simp [t,e,d,c,b,a],?_⟩
  · simp [t,e,d,c,b,a,show m.index 66≠4 by omega]
  · intro p hp hne;simp [t,e,d,c,b,a,hne,show p≠4 by omega,show p≠5 by omega]
  · intro p hp hq;simp [t,e,d,c,b,a,hp,hq]

def uniformVectorMask : Block := .seq (indexMoves [(65,62),(66,63)]) (.forRange 19 50 vectorMaskCell)

theorem uniformVectorMask_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : K→Prop) (m : Memory K) (n f v : ℕ) (S : Finset (Fin n)) (x : Fin n→K)
    (hn : m.index 50=n) (hf : m.index 62=f) (hv : m.index 63=v) (low : 7≤ f) (sep : f+n≤ v)
    (hm : m.AllData P) (h0 : P 0) (flagMem : ∀i : Fin n,m.data (f+i.val)=flag S i)
    (vecMem : ∀i : Fin n,m.data (v+i.val)=x i) :
    ∃ t c,c≤2+(n*(6+3)+2) ∧ Block.Eval (Memory.AllData P) uniformVectorMask m c t ∧
      (∀i : Fin n,t.data (v+i.val)=flag S i*x i) ∧
      (∀p,7≤ p → (p< v ∨ v+n≤ p) → t.data p=m.data p) ∧
      ∀p,p≠19→p≠65→p≠66→t.index p=m.index p := by
  let start := movedIndices m [(65,62),(66,63)]
  have es : Block.Eval (Memory.AllData P) (indexMoves [(65,62),(66,63)]) m 2 start := indexMoves_eval P m hm _
  let I (j : ℕ) (u : Memory K) := u.AllData P ∧ u.index 19=j ∧ u.index 65=f+j ∧ u.index 66=v+j ∧
    (∀p,p≠19→p≠65→p≠66→u.index p=m.index p) ∧
    (∀p,7≤ p → (p< v ∨ v+j≤ p) → u.data p=m.data p) ∧
    ∀i : Fin n,i.val< j → u.data (v+i.val)=flag S i*x i
  have ini : I 0 (start.putIndex 19 0) := by
    refine ⟨es.safe_end,by simp,by simp [start,movedIndices,hf],by simp [start,movedIndices,hv],?_,fun _ _ _=>rfl,fun _ h=>by omega⟩
    intro p p19 p65 p66; simp [start,movedIndices,p19,p65,p66]
  have adv (j : ℕ) (hj:j< n) (u : Memory K) (h : I j u) :
      ∃t k,k≤6 ∧ Block.Eval (Memory.AllData P) vectorMaskCell u k t ∧ I (j+1) (t.putIndex 19 (t.index 19+1)) := by
    let i : Fin n:=⟨j,hj⟩
    obtain ⟨us,u19,u65,u66,ui,ud,uv⟩ := h
    have uf : u.data (u.index 65)=flag S i := by rw [u65,ud _ (by omega) (Or.inl (by omega))];exact flagMem i
    have ux : u.data (u.index 66)=x i := by rw [u66,ud _ (by omega) (Or.inr le_rfl)];exact vecMem i
    have ok : P (u.data (u.index 65)*u.data (u.index 66)) := by
      rw [uf];by_cases hi:i∈S <;> simp [flag,hi,h0,us _]
    obtain ⟨t,et,val,frame,t65,t66,ti⟩ := vectorMaskCell_spec P u (by omega) us ok
    rw [uf,ux,u66] at val
    refine ⟨t,6,le_rfl,et,et.safe_end,by simp [ti 19 (by decide) (by decide),u19],
      by simp [t65,u65,Nat.add_assoc],by simp [t66,u66,Nat.add_assoc],?_,?_,?_⟩
    · intro p p19 p65 p66;exact (Memory.putIndex_ne _ p19 _).trans ((ti p p65 p66).trans (ui p p19 p65 p66))
    · intro p hp hr;exact (frame _ hp (by omega)).trans (ud _ hp (by omega))
    · intro k hk
      change t.data (v+k.val) = _
      by_cases hki : k.val=j
      · have he : k=i := Fin.ext hki; simpa only [he] using val
      · exact (frame _ (by omega) (by omega)).trans (uv k (by omega))
  obtain ⟨t,c,hc,et,done⟩ := Block.Eval.forRange_invariant (body:=vectorMaskCell) 19 50 n 6 I start
    es.safe_end ini (fun _ _ h=>⟨h.1,h.2.1,(h.2.2.2.2.1 50 (by decide) (by decide) (by decide)).trans hn⟩) adv
  exact ⟨t,2+c,Nat.add_le_add_left hc 2,es.seq et,fun i=>done.2.2.2.2.2.2 i i.isLt,done.2.2.2.2.2.1,done.2.2.2.2.1⟩

end Elimination

/-! Apply the masked inverse to the first row of the original symmetric Gram matrix,
then clear the inactive output coordinates in place. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM TruthMines.Core.Optimization.UniformLinearSolver.Geometry UniformDeterminant Matrix
open scoped Matrix BigOperators

def solveProductSettings : List (ℕ × ℕ) := [(31,50),(33,64),(42,50),(40,55),(41,61),(35,63)]

def uniformInverseVector : Block := .seq (indexMoves solveProductSettings) (.seq uniformRowProductBlock uniformVectorMask)

def inverseVectorTime (r : ℕ) := 6+(uniformTableTime r 1 (uniformRowDotCost r 1 r)+(2+(r*(6+3)+2)))

theorem uniformInverseVector_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r n : ℕ}
    (l : GramLayout r n) (G H : Matrix (Fin r) (Fin r) K) (S : Finset (Fin r)) (P : K→Prop)
    (m : Memory K) (first : Fin r) (fz : first.val=0) (hh : InverseSource l m) (hm : m.AllData P)
    (hG : uniformRect r r l.g m=G) (hH : uniformRect r r l.workA m=H)
    (hS : ∀i : Fin r,m.data (l.inv+i.val)=flag S i) (h0 : P 0)
    (hparts : ∀i : Fin r,∀s : Finset (Fin r),P (∑ z∈s, H i z * G first z)) :
    ∃t c,c ≤ inverseVectorTime r ∧ Block.Eval (Memory.AllData P) uniformInverseVector m c t ∧
      (∀i : Fin r,t.data (l.workB+i.val)=flag S i*(H*ᵥG first) i) ∧
      (∀i : Fin r,t.data (l.inv+i.val)=flag S i) ∧ InverseSource l t := by
  let u := movedIndices m solveProductSettings
  have eu : Block.Eval (Memory.AllData P) (indexMoves solveProductSettings) m 6 u := indexMoves_eval P m hm _
  have prs : u.index 31=r ∧ u.index 33=1 ∧ u.index 35=l.workB ∧ u.index 40=l.workA ∧ u.index 41=l.g ∧ u.index 42=r := by
    simp [u,solveProductSettings,movedIndices,hh.layout.rows,hh.one,hh.layout.inv,hh.gram,hh.result,inverseLayout]
  obtain ⟨p31,p33,p35,p40,p41,p42⟩:=prs
  have uh (p : ℕ) (hp : p=14 ∨ 50 ≤ p) : u.index p=m.index p :=
    movedIndices_other m _ p (by simp [solveProductSettings];omega)
  have moved (base : ℕ) : uniformRect r r base u=uniformRect r r base m := by
    ext i j;exact congrFun (movedIndices_data m solveProductSettings) _
  have ug : uniformRect r r l.g u=G := (moved _).trans hG
  have uH : uniformRect r r l.workA u=H := (moved _).trans hH
  have urow : uniformRect 1 r l.g u=(fun _ j=> G first j) := by
    ext i j
    have e := congrFun (congrFun ug first) j
    have iz : i.val=0 := by omega
    simpa [uniformRect,iz,fz] using e
  have lo:=l.minimum;have dt:=l.d_tr;have tg:=l.tr_g;have gi:=l.g_inv;have il:=l.inv_left
  have ll:=l.left_out;have os:=l.out_sub;have sa:=l.sub_workA;have ab:=l.workA_workB;have r2:=Nat.le_mul_self r
  obtain ⟨w,k,hk,ew,out,fd,fi⟩ := uniformRowProductBlock_spec P u r 1 r l.workA l.g l.workB
    p31 p33 p35 p40 p41 p42 (by omega) (by omega) (by omega) (Or.inl ab)
    (Or.inl (by simp;omega)) eu.safe_end (by rw [uH,urow];exact fun i _ s=>hparts i s)
  rw [uH,urow] at out
  have wh := hh.of_frame fun p hp=>(fi p (by unfold TableScratch;omega) (by unfold RowDotIndexScratch;omega)).trans (uh p hp)
  have vmem (j : Fin r) : w.data (l.workB+j.val)=(H*ᵥG first) j := by
    have e:=congrFun (congrFun out j) (0:Fin 1)
    have rowEntry (q : Fin r) : (fun _ k=>G first k : Matrix (Fin 1) (Fin r) K)ᵀ q 0=G first q := rfl
    rw [Matrix.mul_apply] at e
    simpa only [uniformRect,rowEntry,Nat.mul_one,Fin.val_zero,Nat.add_zero,Matrix.mulVec,dotProduct] using e
  have flags (j : Fin r) : w.data (l.inv+j.val)=flag S j :=
    (fd _ (by omega) (Or.inl (by omega))).trans ((congrFun (movedIndices_data m _) _).trans (hS j))
  obtain ⟨t,c,hc,ec,vals,keep,idx⟩ := uniformVectorMask_spec P w r l.inv l.workB S (H*ᵥG first)
    wh.layout.rows wh.flags wh.result (by omega) (by omega) ew.safe_end h0 flags vmem
  refine ⟨t,6+(k+c),Nat.add_le_add_left (Nat.add_le_add hk hc) 6,eu.seq (ew.seq ec),vals,?_,?_⟩
  · intro j;exact (keep _ (by omega) (Or.inl (by omega))).trans (flags j)
  · refine ⟨wh.layout.of_frame (fun p hp=>idx p (by omega) (by omega) (by omega)),?_,?_,?_,?_⟩
    · exact (idx 61 (by decide) (by decide) (by decide)).trans wh.gram
    · exact (idx 62 (by decide) (by decide) (by decide)).trans wh.flags
    · exact (idx 63 (by decide) (by decide) (by decide)).trans wh.result
    · exact (idx 64 (by decide) (by decide) (by decide)).trans wh.one

end Elimination

/-! Fixed-width normal equations after masking dependent columns. This version uses the
same determinant order for all candidates and all final coordinates. -/



namespace Elimination

open Matrix Module Submodule
open scoped Matrix BigOperators
variable {K : Type*} [Field K] {d m : ℕ}

/-- Multiplication by the masked Gram matrix as diagonal scaling plus an identity penalty
on discarded variables. -/
theorem maskGram_mulVec (G : Matrix (Fin d) (Fin d) K) (a x : Fin d → K) (i : Fin d) :
    (maskGram G a *ᵥ x) i = a i * (G *ᵥ (fun j => a j*x j)) i + (1-a i)*x i := by
  simp only [maskGram, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp [ite_mul]

/-- Extend a coefficient map by zero outside a chosen set of columns. -/
def extendCoeffs (s : Finset (Fin d)) (w : s → K) (j : Fin d) : K :=
  if h : j ∈ s then w ⟨j,h⟩ else 0

private theorem mulVec_extendCoeffs (A : Matrix (Fin m) (Fin d) K) (s : Finset (Fin d)) (w : s → K) :
    A *ᵥ extendCoeffs s w = (A.submatrix id ((↑) : s → Fin d)) *ᵥ w := by
  ext i
  have h := Finset.sum_attach_eq_sum_dite s (fun j : s => A i j * w j)
  simpa [Matrix.mulVec, dotProduct, extendCoeffs, Finset.univ_eq_attach] using h.symm

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- One fixed-size selection mask for every system of the given shape. -/
def basisMask (G : Matrix (Fin d) (Fin d) K) := scanMask G (List.finRange d)

theorem basisMask_span (A : Matrix (Fin m) (Fin d) K) :
    span K (A.col '' (basisMask (Aᵀ*A) : Set (Fin d))) = span K (Set.range A.col) := by
  apply le_antisymm (span_mono (Set.image_subset_range ..))
  apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact (scanMask_spec A (List.finRange d)).2 j (List.mem_finRange j)

/-- The static scan supplies a consistent solution supported on its selected columns. -/
theorem exists_basisMask_solution (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (hx : ∃ x, A *ᵥ x = b) :
    ∃ z : Fin d → K, A *ᵥ z = b ∧ ∀ j ∉ basisMask (Aᵀ*A), z j = 0 := by
  let s := basisMask (Aᵀ*A)
  let B := A.submatrix id ((↑) : s → Fin d)
  have hr : Set.range B.col = A.col '' (s : Set (Fin d)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
  have h : b ∈ LinearMap.range B.mulVecLin := by
    rw [Matrix.range_mulVecLin,hr,show span K (A.col '' (s : Set (Fin d))) = _ from basisMask_span A,
      ← Matrix.range_mulVecLin]
    exact hx
  obtain ⟨w,hw⟩ := h
  exact ⟨extendCoeffs s w,(mulVec_extendCoeffs A s w).trans hw,
    fun j hj => by simp [extendCoeffs, s, hj]⟩

/-- Solve a consistent rectangular system using square determinant queries all of order `d`.
The final comparison gives the rejection result on an inconsistent system. -/
def fixedSolve (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : Option (Fin d → K) :=
  let G := tabulate (Aᵀ*A)
  let s := basisMask G
  let a := flag s
  let M := tabulate (maskGram G a)
  let rhs := tabulateVec fun j => a j * (Aᵀ *ᵥ b) j
  match solveSquare M rhs with
  | none => none
  | some x => if A *ᵥ x = b then some x else none

omit [IsStrictOrderedRing K] in
theorem fixedSolve_sound (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (x : Fin d → K)
    (h : fixedSolve A b = some x) : A *ᵥ x = b := by
  simp only [fixedSolve, tabulate_eq, tabulateVec_eq] at h
  split at h
  · contradiction
  · split at h <;> simp_all

/-- The chosen solution is uniquely characterized by the original equations and zero
coordinates outside the descending greedy column basis. -/
theorem fixedSolve_of_supported (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (z : Fin d → K)
    (hz : A *ᵥ z=b) (hz0 : ∀j ∉ basisMask (Aᵀ*A), z j=0) : fixedSolve A b=some z := by
  let G := Aᵀ * A
  let s := basisMask G
  let M := maskGram G (flag s)
  change ∀ j ∉ s, z j = 0 at hz0
  have hli : LinearIndepOn K A.col (s : Set (Fin d)) := (scanMask_spec A (List.finRange d)).1
  have hm : M.det ≠ 0 := by simpa [M,G] using (maskGram_det_ne_zero_iff A s).2 hli
  have hzx : (fun j => (flag s j : K) * z j) = z := by
    funext j
    by_cases hj : j ∈ s
    · simp [flag,hj]
    · simp [flag,hj,hz0 j hj]
  have hvec : M *ᵥ z = fun j => flag s j * (Aᵀ *ᵥ b) j := by
    funext j
    rw [show (M *ᵥ z) j = _ from maskGram_mulVec G (flag s) z j, hzx]
    have hGz : G *ᵥ z = Aᵀ *ᵥ b := by rw [← hz,Matrix.mulVec_mulVec]
    rw [hGz]
    by_cases hj : j ∈ s
    · simp [flag,hj]
    · simp [flag,hj,hz0 j hj]
  have hsolve := solveSquare_mulVec M z hm
  simp only [fixedSolve,tabulate_eq,tabulateVec_eq]
  change (match solveSquare M (fun j => flag s j * (Aᵀ *ᵥ b) j) with
    | none => none | some x => if A *ᵥ x = b then some x else none) = some z
  rw [← hvec,hsolve]
  exact ite_eq_left hz

theorem fixedSolve_complete (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (hx : ∃ x, A *ᵥ x = b) : ∃ x, fixedSolve A b = some x := by
  obtain ⟨z,hz,hz0⟩ := exists_basisMask_solution A b hx
  exact ⟨z,fixedSolve_of_supported A b z hz hz0⟩

end Elimination

/-! Augmenting the ordered row list by the right-hand side both detects inconsistency
and makes its Gram right-hand side available as a contiguous row in memory. -/



namespace Elimination
open Matrix Module Submodule
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d : ℕ}

/-- The right-hand side, then the input columns. The descending basis scan tests `b` last. -/
def augmentedRows (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : Matrix (Fin (d+1)) (Fin m) K :=
  Fin.cons b A.col

def shifted (s : Finset (Fin d)) : Finset (Fin (d+1)) := s.map (Fin.succEmb d)

@[simp] private theorem zero_not_shifted (s : Finset (Fin d)) : (0 : Fin (d+1)) ∉ shifted s := by
  simp [shifted,Finset.mem_map]

@[simp] private theorem succ_mem_shifted (s : Finset (Fin d)) (j : Fin d) : j.succ ∈ shifted s ↔ j∈s := by
  simp [shifted,Finset.mem_map]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem shifted_indep (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) (s : Finset (Fin d)) :
    LinearIndepOn K (augmentedRows A b).row (shifted s : Set (Fin (d+1))) ↔ LinearIndepOn K A.col (s : Set (Fin d)) := by
  let e := Finset.equivMap (Fin.succEmb d) s
  exact (linearIndependent_equiv' e rfl).symm

private theorem scan_shifted (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) (js : List (Fin d)) :
    let T := augmentedRows A b
    scanMask (T*Tᵀ) (js.map Fin.succ) = shifted (scanMask (Aᵀ*A) js) := by
  let T:=augmentedRows A b
  change scanMask (T*Tᵀ) (js.map Fin.succ) = _
  induction js with
  | nil => simp [scanMask,shifted]
  | cons j js ih =>
    let s := scanMask (Aᵀ*A) js
    have eqs : insert j.succ (shifted s) = shifted (insert j s) := by simp [shifted]
    have hi : determinant (maskGram (T*Tᵀ) (flag (insert j.succ (shifted s)))) ≠ 0 ↔
        determinant (maskGram (Aᵀ*A) (flag (insert j s))) ≠ 0 := by
      rw [eqs,maskGram_det_ne_zero_iff A]
      have h := maskGram_det_ne_zero_iff Tᵀ (shifted (insert j s))
      rw [Matrix.transpose_transpose] at h
      exact h.trans (shifted_indep A b _)
    simp only [List.map_cons,scanMask,ih]
    change (if determinant (maskGram (T*Tᵀ) (flag (insert j.succ (shifted s))))=0 then shifted s else insert j.succ (shifted s)) =
      shifted (if determinant (maskGram (Aᵀ*A) (flag (insert j s)))=0 then s else insert j s)
    by_cases h : determinant (maskGram (Aᵀ*A) (flag (insert j s)))=0
    · have z : determinant (maskGram (T*Tᵀ) (flag (insert j.succ (shifted s))))=0 := by
        by_contra hn;exact hi.mp hn h
      rw [ite_eq_left z,ite_eq_left h]
    · rw [ite_eq_right (hi.mpr h),ite_eq_right h,eqs]

/-- The extra first flag tests consistency. Every ordinary column flag agrees exactly with
the variable-width deterministic solver, even when the solution is nonunique. -/
theorem augmented_basis (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) :
    let T := augmentedRows A b
    let S := basisMask (T*Tᵀ)
    (0 ∉ S ↔ ∃ x,A *ᵥ x=b) ∧ ∀j : Fin d, j.succ ∈ S ↔ j∈basisMask (Aᵀ*A) := by
  classical
  let s := basisMask (Aᵀ*A)
  let T := augmentedRows A b
  let G := T*Tᵀ
  let V := shifted s
  have prev : scanMask G ((List.finRange d).map Fin.succ)=V := scan_shifted A b _
  have vs : LinearIndepOn K T.row (V : Set (Fin (d+1))) := (shifted_indep A b _).2 (scanMask_spec A _).1
  have image : T.row '' (V : Set (Fin (d+1)))=A.col '' (s : Set (Fin d)) := by
    change T.row '' ((s.map (Fin.succEmb d)) : Set (Fin (d+1))) = _
    rw [Finset.coe_map,Set.image_image];rfl
  have fresh : (0 : Fin (d+1)) ∉ (V : Set (Fin (d+1))) := zero_not_shifted s
  have criterion : determinant (maskGram G (flag (insert 0 V)))≠0 ↔ ¬∃x,A*ᵥ x=b := by
    have hh := maskGram_det_ne_zero_iff Tᵀ (insert 0 V)
    rw [Matrix.transpose_transpose] at hh
    apply hh.trans
    change LinearIndepOn K T.row ((insert 0 V : Finset (Fin (d+1))) : Set (Fin (d+1))) ↔ _
    rw [Finset.coe_insert,linearIndepOn_insert fresh,and_iff_right vs,image,
      show span K (A.col '' (s : Set (Fin d))) =_ from basisMask_span A,← Matrix.range_mulVecLin]
    rfl
  have ends : basisMask G = if (∃x,A*ᵥ x=b) then V else insert 0 V := by
    simp only [basisMask,List.finRange_succ,scanMask,prev]
    by_cases h:∃x,A*ᵥ x=b
    · have hd : determinant (maskGram G (flag (insert 0 V)))=0 := by by_contra hv;exact criterion.mp hv h
      rw [ite_eq_left hd,ite_eq_left h]
    · rw [ite_eq_right (criterion.mpr h),ite_eq_right h]
  change (0 ∉ basisMask G ↔ _) ∧ ∀j : Fin d,j.succ∈basisMask G ↔ j∈s
  rw [ends]
  by_cases h : ∃x,A*ᵥ x=b <;> simp [h,V]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Clear inactive coordinates after solving against an unmasked right-hand side. With an
invertible masked Gram matrix this exactly recovers the original supported coefficients. -/
theorem masked_inverse_coordinates {r : ℕ} (G : Matrix (Fin r) (Fin r) K) (s : Finset (Fin r))
    (x rhs : Fin r→K) (hG : G*ᵥx=rhs) (hz : ∀i∉s,x i=0)
    (hd : (maskGram G (flag s)).det≠0) :
    (fun i => flag s i * ((maskGram G (flag s))⁻¹ *ᵥ rhs) i) = x := by
  let w (i : Fin r) := if i∈s then x i else rhs i
  have hw0 : (fun i=> (flag s i : K)*w i)=x := by
    funext i;by_cases h:i∈s <;> simp [flag,w,h,hz i]
  have hw : maskGram G (flag s) *ᵥ w=rhs := by
    funext i;rw [maskGram_mulVec,hw0,hG]
    by_cases h:i∈s <;> simp [flag,w,h]
  have hrep : (maskGram G (flag s))⁻¹ *ᵥ rhs = w := by
    rw [←hw,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  simpa only [hrep] using hw0

/-- The static augmented Gram, its flag table, and one masked inverse recover a canonical
solution. The statement uses the exact coordinate formula emitted by the RAM routines. -/
theorem augmented_recovery (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) (x : Fin d→K)
    (hx : A*ᵥx=b) (hz : ∀i∉basisMask (Aᵀ*A), x i=0) :
    let T := augmentedRows A b
    let G := T*Tᵀ
    let s := basisMask G
    let u := (maskGram G (flag s))⁻¹ *ᵥ G 0
    ∀j : Fin d,flag s j.succ*u j.succ=x j := by
  let T := augmentedRows A b
  let G := T*Tᵀ
  let s := basisMask G
  let x' : Fin (d+1)→K := Fin.cons 0 x
  have hsol : Tᵀ *ᵥ x'=b := by
    ext i;change (∑j : Fin (d+1), T j i * x' j)=b i
    rw [Fin.sum_univ_succ]
    simp only [x',T,augmentedRows,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add]
    simpa only [Matrix.mulVec,dotProduct,Matrix.col,Matrix.transpose_apply] using congrFun hx i
  have hG : G *ᵥ x'=G 0 := by
    change (T*Tᵀ) *ᵥ x' = _
    rw [←Matrix.mulVec_mulVec,hsol];funext i
    change (∑k : Fin m,T i k*b k)=∑k : Fin m,T 0 k*T i k
    exact Finset.sum_congr rfl fun k _=>mul_comm ..
  have hz' : ∀i∉s,x' i=0 := by
    intro i;refine Fin.cases (fun _=>rfl) (fun j h=>?_) i
    exact hz j (fun hj=>h ((augmented_basis A b).2 j |>.2 hj))
  have hli : LinearIndepOn K T.row (s : Set (Fin (d+1))) := by
    change LinearIndepOn K Tᵀ.col (scanMask (T*Tᵀ) (List.finRange (d+1)) : Set (Fin (d+1)))
    simpa only [Matrix.transpose_transpose] using (scanMask_spec Tᵀ (List.finRange (d+1))).1
  have hd : (maskGram G (flag s)).det≠0 := by
    have hh := maskGram_det_ne_zero_iff Tᵀ s
    rw [Matrix.transpose_transpose,determinant_eq] at hh
    exact hh.mpr hli
  exact fun j=>congrFun (masked_inverse_coordinates G s x' (G 0) hG hz' hd) j.succ

end Elimination

/-! The dynamic and fixed-width routines choose the same descending greedy basis. Their
outputs coincide, including the coefficient choice for nonunique solutions. -/



namespace Elimination
open Matrix Module Submodule
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d : ℕ}

omit [IsStrictOrderedRing K] in
private theorem scan_sublist (A : Matrix (Fin m) (Fin d) K) (l : List (Fin d)) :
    (scan A l).indices.Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons j l ih =>
    simp only [scan]
    split
    · exact .cons j ih
    · exact .cons_cons j ih

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem columns_independent_iff (A : Matrix (Fin m) (Fin d) K) (l : List (Fin d)) (h : l.Nodup) :
    LinearIndependent K (columns A l).col ↔ LinearIndepOn K A.col (l.toFinset : Set (Fin d)) := by
  have hr : Set.range l.get = (l.toFinset : Set (Fin d)) := by
    ext j; exact List.mem_iff_get.symm.trans List.mem_toFinset.symm
  rw [←hr]
  exact (linearIndepOn_range_iff (List.nodup_iff_injective_get.mp h) A.col).symm

/-- In a candidate list without repeated indices, each mask decision reproduces the
variable-order Gram determinant test on the indices selected so far. -/
theorem scanMask_eq_scan_indices (A : Matrix (Fin m) (Fin d) K) (js : List (Fin d)) (hn : js.Nodup) :
    scanMask (Aᵀ*A) js = (scan A js).indices.toFinset := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    let s := (scan A js).indices
    let B := columns A (j::s)
    have hsub : s.Sublist js := scan_sublist A js
    obtain ⟨hj,hjs⟩ := List.nodup_cons.mp hn
    have hnd : (j::s).Nodup := List.nodup_cons.mpr ⟨fun h=>hj (hsub.subset h),hjs.sublist hsub⟩
    have hi : scanMask (Aᵀ*A) js = s.toFinset := ih hjs
    have hnz : determinant (Bᵀ*B) ≠0 ↔ determinant (maskGram (Aᵀ*A) (flag (insert j s.toFinset))) ≠0 := by
      rw [gram_det_ne_zero,maskGram_det_ne_zero_iff]
      simpa only [List.toFinset_cons,B] using columns_independent_iff A (j::s) hnd
    simp only [scanMask,hi,scan]
    change (if determinant (maskGram (Aᵀ*A) (flag (insert j s.toFinset)))=0 then s.toFinset else insert j s.toFinset) =
      (if determinant (Bᵀ*B)=0 then s else j::s).toFinset
    by_cases h: determinant (Bᵀ*B)=0
    · have h' : determinant (maskGram (Aᵀ*A) (flag (insert j s.toFinset)))=0 :=
        by by_contra hc;exact hnz.mpr hc h
      rw [ite_eq_left h',ite_eq_left h]
    · rw [ite_eq_right (hnz.mp h),ite_eq_right h,List.toFinset_cons]

theorem basisMask_eq_columnBasis (A : Matrix (Fin m) (Fin d) K) :
    basisMask (Aᵀ*A) = (columnBasis A).toFinset := scanMask_eq_scan_indices A _ (List.nodup_finRange d)

omit [IsStrictOrderedRing K] in
theorem solve_zero_off_basis (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) (x : Fin d→K)
    (hx : solve A b=some x) (j : Fin d) (hj : j∉columnBasis A) : x j=0 := by
  obtain ⟨c,rfl⟩ : ∃c : Fin (columnBasis A).length→K,x=scatter (columnBasis A) c := by
    simp only [solve] at hx
    split at hx
    · contradiction
    · rename_i c hc
      split at hx
      · exact ⟨c,(Option.some.inj hx).symm⟩
      · contradiction
  simp only [scatter,tabulateVec_eq]
  apply Finset.sum_eq_zero;intro k _
  exact ite_eq_right (fun h=>hj (List.mem_iff_get.mpr ⟨k,h⟩))

/-- Exact equality of the two Option-valued implementations, for inconsistent, unique,
underdetermined or zero-dimensional systems over every ordered field. -/
theorem fixedSolve_eq_solve (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) : fixedSolve A b=solve A b := by
  cases hs : solve A b with
  | none =>
    cases hf : fixedSolve A b with
    | none => rfl
    | some x => exact ((solve_none_iff A b).mp hs ⟨x,fixedSolve_sound A b x hf⟩).elim
  | some x =>
    apply fixedSolve_of_supported A b x (solve_sound A b x hs)
    intro j hj; exact solve_zero_off_basis A b x hs j (by simpa [basisMask_eq_columnBasis] using hj)

end Elimination

/-! Scalar values used by rectangular solving and polynomial sizes of all determinant,
cofactor and matrix-vector arithmetic registers. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant TruthMines.Core.Optimization.UniformLinearSolver.Geometry Matrix
open scoped Matrix BigOperators

structure SolveValues {K : Type} [Field K] [LinearOrder K] {m d : ℕ} (P : K→Prop)
    (T : Matrix (Fin (d+1)) (Fin m) K) : Prop where
  zero : P 0
  one : P 1
  neg : ∀x,P x→P (-x)
  gram : ∀i j,∀s : Finset (Fin m),P (∑k∈s,T i k*T j k)
  masks : ∀S : Finset (Fin (d+1)),let M := maskGram (T*Tᵀ) (flag S)
    ∀k< d+1,∀v : BirdRegister (d+1),P (v.read M (birdLayer M k))
  reciprocal : let G:=T*Tᵀ;let M:=maskGram G (flag (basisMask G));P M.det⁻¹
  cofactors : let G:=T*Tᵀ;let M:=maskGram G (flag (basisMask G))
    ∀a k,k< d+1 → ∀v : BirdRegister (d+1),let U:=requestedGramMatrix M a;P (v.read U (birdLayer U k))
  inverse : let G:=T*Tᵀ;let M:=maskGram G (flag (basisMask G))
    ∀i j,P (M.det⁻¹*(M.updateRow j (Pi.single i 1)).det)
  apply : let G:=T*Tᵀ;let M:=maskGram G (flag (basisMask G))
    ∀i,∀s : Finset (Fin (d+1)),P (∑k∈s,M⁻¹ i k * G 0 k)

/-- A polynomial in the row count, column count, and input coefficient bit bound. -/
def solveBits (r m B : ℕ) :=
  let g:=dotBitBound m B B
  let inv:=2*gramDetBits r g
  B+g+detRegisterBits r g+inv+dotBitBound r inv g

theorem solveBits_mono {r r' m m' B B' : ℕ} (hr:r ≤ r') (hm:m ≤ m') (hb:B ≤ B') :
    solveBits r m B ≤ solveBits r' m' B' := by
  dsimp only [solveBits,dotBitBound,detRegisterBits,gramDetBits]
  gcongr

/-- Repeated candidate tests all use the same coefficient budget. -/
private theorem masked_coefficients {r a : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) (S : Finset (Fin r))
    (hG : ∀i j,ratBits (G i j) ≤ a) (ha : 3 ≤ a) (i j : Fin r) : ratBits (maskGram G (flag S) i j) ≤ a := by
  by_cases ij : i=j
  · subst j; by_cases hi : i∈S
    · simpa [maskGram,flag,hi] using hG i i
    · simpa [maskGram,flag,hi,show ratBits (1:ℚ)=3 from rfl] using ha
  · by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [maskGram,flag,hi,hj,ij,hG,ha,show ratBits (0:ℚ)=3 from rfl]

theorem solveValues_rational {d m B : ℕ} (T : Matrix (Fin (d+1)) (Fin m) ℚ)
    (h : ∀i j,ratBits (T i j) ≤ B) : SolveValues (fun q=>ratBits q ≤ solveBits (d+1) m B) T := by
  let r:=d+1
  let g:=dotBitBound m B B
  let G:=T*Tᵀ
  let S:=basisMask G
  let M:=maskGram G (flag S)
  let inv:=2*gramDetBits r g
  let bnd:=solveBits r m B
  have g3 : 3 ≤ g := Nat.le_add_right _ _
  have gm : g ≤ bnd := by dsimp only [bnd,solveBits,g,inv];omega
  have reg : detRegisterBits r g ≤ bnd := by dsimp only [bnd,solveBits,g,inv];omega
  have ib : inv ≤ bnd := by dsimp only [bnd,solveBits,g,inv];omega
  have prod : dotBitBound r inv g ≤ bnd := by dsimp only [bnd,solveBits,g,inv];omega
  have hG (i j : Fin r) : ratBits (G i j) ≤ g := matrix_product_bits T Tᵀ h (fun i j=>h j i) i j
  have hM (i j : Fin r) : ratBits (M i j) ≤ g := masked_coefficients G S hG g3 i j
  obtain ⟨hd,hc⟩:=gram_determinants_bits M g3 hM
  simp only [determinant_eq] at hd hc
  change ratBits M.det ≤ gramDetBits r g at hd
  change ∀i j : Fin r,ratBits ((M.updateRow j (Pi.single i 1)).det) ≤ gramDetBits r g at hc
  have iEntry (i j : Fin r) : ratBits (M⁻¹ i j) ≤ inv := by
    simpa only [gramInverse_eq] using gram_inverse_bits M g3 hM i j
  refine ⟨g3.trans gm,g3.trans gm,fun q hq=>by simpa [ratBits] using hq,
    fun i j s=>(dotProduct_partial_bits (T i) (T j) (h i) (h j) s).trans gm,
    fun S=>masked_bird_bits G S hG g3 reg,?_,?_,?_,?_⟩
  · change ratBits M.det⁻¹ ≤ bnd; rw [UniformLinearSolver.ratBits_inv_eq];dsimp only [inv] at ib;omega
  · change ∀a k,k< r→∀z : BirdRegister r,let U:=requestedGramMatrix M a;ratBits (z.read U (birdLayer U k)) ≤ bnd
    intro a k hk z;dsimp only
    have coeff (i j : Fin r) : ratBits (requestedGramMatrix M a i j) ≤ g := by
      rcases a with _|⟨p,q⟩
      · exact hM i j
      · exact gram_substitution_input_bits M g3 hM p q i j
    apply (birdRegister_bits _ coeff k z).trans
    apply LE.le.trans _ reg
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk.le 2)) 3
  · change ∀i j : Fin r,ratBits (M.det⁻¹*(M.updateRow j (Pi.single i 1)).det) ≤ bnd
    intro i j;apply (UniformLinearSolver.ratBits_mul_le_add _ _).trans
    rw [UniformLinearSolver.ratBits_inv_eq]; have hh:=hc i j;dsimp only [inv] at ib;omega
  · exact fun i s=>(dotProduct_partial_bits (M⁻¹ i) (G 0) (iEntry i) (hG 0) s).trans prod

/-- Polynomial of total scalar input length alone for the ordinary canonical serialization. -/
def solveLengthBits (L : ℕ) := solveBits (L+1) (L+1) (L+3)

end Elimination

/-! One fixed program for arbitrary rectangular systems. The ordinary tape consists of the
right-hand side, followed by the columns of the input matrix. The first returned flag is one
for inconsistency. Otherwise the following `d` output coordinates give the canonical solution. -/



namespace Elimination

open OrderedFieldRAM StructuredRAM TruthMines.Core.Optimization.UniformLinearSolver.Geometry UniformDeterminant Matrix
open scoped Matrix BigOperators

def uniformSolveBlock : Block := .seq uniformRowBasisBlock (.seq rebuildMask (.seq uniformGramInversePhase uniformInverseVector))

/-- Empty equation lists halt directly. This keeps scalar bit lengths independent of a
variable dimension whose columns have no scalar entries. -/
def guardedSolveBlock : Block := .branch (.addrLT 14 1) uniformSolveBlock .skip

def uniformSolveProgram : Program := guardedSolveBlock.compile 0 ++ [.halt 0]

def solveCoreTime (d m : ℕ) := let r:=d+1
  rowBasisTime r m + (maskTableCost r+100*(r+1)^2 + (gramInverseTime r+inverseVectorTime r))

def solveTime (d m : ℕ) := solveCoreTime d m+2

/-- The output convention uses an inconsistency flag and the contiguous solution subarray. -/
def readSolution {K : Type} [Zero K] [DecidableEq K] {d m : ℕ} (l : GramLayout (d+1) m) (s : Memory K) : Option (Fin d→K) :=
  if s.data l.inv=0 then some (fun j=>s.data (l.workB+j.succ.val)) else none

/-- Caller-visible output convention using only the runtime address bank. -/
def readSolutionFromHeader {K : Type} [Zero K] [DecidableEq K] (d : ℕ) (s : Memory K) : Option (Fin d→K) :=
  if s.data (s.index 62)=0 then some (fun j=>s.data (s.index 63+j.succ.val)) else none

/-- The single ROM emits the same solution as the dynamic executable, including the
precise canonical choice in underdetermined systems. The predicate holds at every time. -/
theorem uniformSolveBlock_safe {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) (P : K→Prop)
    (values : SolveValues P (augmentedRows A b))
    (hinput : ∀i : ℕ,P ((encodedGramInput (augmentedRows A b))[i]?.getD 0)) :
    let input := encodedGramInput (augmentedRows A b)
    ∃t c,c+1 ≤ solveCoreTime d m ∧ Block.Eval (Memory.AllData P) uniformSolveBlock
      (start [d+1,m] input).memory c t ∧ readSolution (packedGramLayout (d+1) m) t=solve A b ∧
      t.index 62=(packedGramLayout (d+1) m).inv ∧ t.index 63=(packedGramLayout (d+1) m).workB := by
  let T := augmentedRows A b
  let r := d+1
  let input := encodedGramInput T
  let l := packedGramLayout r m
  let G := T*Tᵀ
  let S := basisMask G
  let M := maskGram G (flag S)
  have enc : rectangularTape r m input=T := gramInputMatrix_encoded T
  obtain ⟨u,k,hk,e,hu,hhead,_⟩ := uniformRowBasisBlock_safe r m input P hinput values.zero values.one values.neg
    (by rw [enc];exact values.gram) (by rw [enc];exact values.masks)
  rw [enc] at hu
  have hS : BasisState (layoutForGram l) G S u := by
    change BasisState (layoutForGram l) (T*Tᵀ) (scanMask (T*Tᵀ) (List.finRange r)) u
    simpa only [visitedBasis_full] using hu
  obtain ⟨v,c,hc,ev,hv⟩ := rebuildMask_spec l G S P u hS hhead e.safe_end values.zero values.one
  have hli := (scanMask_spec Tᵀ (List.finRange r)).1
  have hm : M.det≠0 := by
    have dh:=maskGram_det_ne_zero_iff Tᵀ S
    rw [Matrix.transpose_transpose,determinant_eq] at dh
    apply dh.mpr
    change LinearIndepOn K Tᵀ.col (scanMask (T*Tᵀ) (List.finRange r) : Set (Fin r))
    simpa only [Matrix.transpose_transpose] using hli
  have mval : uniformRect r r (inverseLayout l).g v=M := hv.masked
  obtain ⟨w,j,hj,ew,inv,iw⟩ := uniformGramInversePhase_spec (inverseLayout l) P v hv.source.layout ev.safe_end
    values.zero values.one values.neg (by rw [mval];exact hm) (by rw [mval];exact values.reciprocal)
    (by rw [mval];exact values.cofactors) (by rw [mval];exact values.inverse)
  rw [mval] at inv
  have low:=l.minimum;have dt:=l.d_tr;have tg:=l.tr_g;have gi:=l.g_inv;have il:=l.inv_left
  have ll:=l.left_out;have os:=l.out_sub;have sa:=l.sub_workA;have ab:=l.workA_workB;have r2:=Nat.le_mul_self r
  have wG : uniformRect r r l.g w=G := by
    apply Eq.trans _ hv.gram
    ext i jj
    have h:=rectOffset_lt i jj
    exact iw.data (l.g+i.val*r+jj.val) (by omega)
      (Or.inl (by change l.g+i.val*r+jj.val < l.workA;omega))
      (Or.inl (by change l.g+i.val*r+jj.val < l.workB;omega))
  have wS (i : Fin r) : w.data (l.inv+i.val)=flag S i := (iw.data (l.inv+i.val) (by omega)
    (Or.inl (by change l.inv+i.val < l.workA;omega)) (Or.inl (by change l.inv+i.val < l.workB;omega))).trans (hv.flags i)
  obtain ⟨t,q,hq,eq,vx,flags,hret⟩ := uniformInverseVector_spec l G M⁻¹ S P w 0 rfl
    (hv.source.of_frame iw.index) ew.safe_end wG inv wS values.zero values.apply
  have cost : k+(c+(j+q))+1 ≤ rowBasisTime r m +
      (maskTableCost r+100*(r+1)^2+(gramInverseTime r+inverseVectorTime r)) := by omega
  refine ⟨t,k+(c+(j+q)),cost,e.seq (ev.seq (ew.seq eq)),?_,hret.flags,hret.result⟩
  have fz : t.data l.inv=flag S 0 := by simpa only [Fin.val_zero,Nat.add_zero] using flags 0
  change (if t.data l.inv=0 then some (fun i : Fin d=>t.data (l.workB+i.succ.val)) else none)=solve A b
  rw [fz]
  by_cases hb : (0 : Fin r) ∈ S
  · rw [show (flag S 0 : K)=1 by simp [flag,hb],ite_eq_right one_ne_zero]
    symm;apply (solve_none_iff A b).2;intro existsSol;exact ((augmented_basis A b).1.2 existsSol) hb
  · rw [show (flag S 0 : K)=0 by simp [flag,hb],ite_eq_left rfl]
    obtain ⟨x,hx⟩:=solve_complete A b ((augmented_basis A b).1.mp hb)
    rw [hx];congr 1;funext i
    have hsup (p : Fin d) (hp : p∉basisMask (Aᵀ*A)) : x p=0 := solve_zero_off_basis A b x hx p
      (by simpa [basisMask_eq_columnBasis] using hp)
    exact (vx i.succ).trans (augmented_recovery A b x (solve_sound A b x hx) hsup i)

/-- The zero-row branch has a two-step trace, and all its scalars are zero. -/
theorem uniformSolveProgram_noRows {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}
    (A : Matrix (Fin 0) (Fin d) K) (b : Fin 0→K) :
    let input := encodedGramInput (augmentedRows A b)
    ∃tr : Fin (2+1)→State K,Trace uniformSolveProgram (start [d+1,0] input) 2 tr ∧
      (tr (Fin.last 2)).output=some 0 ∧ readSolution (packedGramLayout (d+1) 0) (tr (Fin.last 2)).memory=solve A b ∧
      readSolutionFromHeader d (tr (Fin.last 2)).memory=solve A b ∧ ∀i p,(tr i).data p=0 := by
  let input := encodedGramInput (augmentedRows A b)
  have nil : input=[] := List.length_eq_zero_iff.mp (by simp [input])
  let m:=(start [d+1,0] input).memory
  have hm : m.AllData (fun x=>x=0) := by intro i;simp [m,nil,start,State.memory]
  have e : Block.Eval (Memory.AllData (fun x=>x=0)) guardedSolveBlock m 1 m :=
    .branchFalse (by simp [Cond.test,m,start,State.memory]) (.skip hm)
  obtain ⟨tr,ht,halt,mem,safe⟩:=e.halted_trace (tag:=0)
  have hsol : solve A b=some 0 := (fixedSolve_eq_solve A b).symm.trans <|
    fixedSolve_of_supported A b 0 (by funext i;exact Fin.elim0 i) (fun _ _=>rfl)
  have dataZero (i : ℕ) : m.data i=0 := hm i
  have zeroFun : (fun _ : Fin d => (0 : K))=(0 : Fin d→K) := funext fun _=>rfl
  refine ⟨tr,ht,halt,?_,?_,safe⟩
  · rw [mem,hsol];simp [readSolution,dataZero];exact zeroFun
  · rw [mem,hsol];simp [readSolutionFromHeader,dataZero];exact zeroFun

theorem uniformSolveProgram_safe {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) (P : K→Prop)
    (values : SolveValues P (augmentedRows A b))
    (hinput : ∀i : ℕ,P ((encodedGramInput (augmentedRows A b))[i]?.getD 0)) :
    let input := encodedGramInput (augmentedRows A b)
    ∃ k ≤ solveTime d m,∃tr : Fin (k+1)→State K,
      Trace uniformSolveProgram (start [d+1,m] input) k tr ∧ (tr (Fin.last k)).output=some 0 ∧
      readSolution (packedGramLayout (d+1) m) (tr (Fin.last k)).memory=solve A b ∧
      readSolutionFromHeader d (tr (Fin.last k)).memory=solve A b ∧ ∀i p,P ((tr i).data p) := by
  cases m with
  | zero =>
    obtain ⟨tr,ht,hh,out,outH,hz⟩:=uniformSolveProgram_noRows A b
    exact ⟨2,by unfold solveTime;omega,tr,ht,hh,out,outH,fun i p=>(hz i p) ▸ values.zero⟩
  | succ m =>
    obtain ⟨t,k,hk,run,out,flagP,vecP⟩:=uniformSolveBlock_safe A b P values hinput
    have e : Block.Eval (Memory.AllData P) guardedSolveBlock _ (1+k+1) t :=
      .branchTrue (by simp [Cond.test,start,State.memory]) run
    obtain ⟨tr,ht,halt,mem,safe⟩:=e.halted_trace (tag:=0)
    refine ⟨_,by unfold solveTime;omega,tr,ht,halt,by rw [mem];exact out,?_,safe⟩
    rw [mem];simpa only [readSolutionFromHeader,flagP,vecP,readSolution] using out

theorem uniformSolveProgram_orderedField {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m→K) :
    ∃k ≤ solveTime d m,∃tr : Fin (k+1)→State K,
      Trace uniformSolveProgram (start [d+1,m] (encodedGramInput (augmentedRows A b))) k tr ∧
      (tr (Fin.last k)).output=some 0 ∧ readSolution (packedGramLayout (d+1) m) (tr (Fin.last k)).memory=solve A b := by
  obtain ⟨k,hk,tr,ht,halt,out,_⟩:=uniformSolveProgram_safe A b (fun _=>True)
    ⟨trivial,trivial,fun _ _=>trivial,fun _ _ _=>trivial,fun _ _ _ _=>trivial,trivial,
      fun _ _ _ _=>trivial,fun _ _=>trivial,fun _ _=>trivial⟩ (fun _=>trivial)
  exact ⟨k,hk,tr,ht,halt,out⟩

end Elimination

/-! Every scalar on the fixed rectangular-solver trace has polynomial binary size,
including partial Gram products, repeated determinant stages, and post-inverse products. -/



namespace Elimination
open OrderedFieldRAM StructuredRAM UniformDeterminant TruthMines.Core.Optimization.UniformLinearSolver.Geometry Matrix
open scoped Matrix BigOperators

/-- A single fixed finite program simultaneously satisfies the dimension-only arithmetic
bound, exact canonical solution semantics, and a scalar bit bound polynomial in the length
of the input tape. The empty-equation case uses the direct two-instruction exit. -/
theorem uniformSolveProgram_stronglyPolynomial {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m→ℚ) :
    let input:=encodedGramInput (augmentedRows A b)
    let L:=totalBits input
    ∃k ≤ solveTime d m,∃tr : Fin (k+1)→State ℚ,
      Trace uniformSolveProgram (start [d+1,m] input) k tr ∧ (tr (Fin.last k)).output=some 0 ∧
      readSolution (packedGramLayout (d+1) m) (tr (Fin.last k)).memory=solve A b ∧
      readSolutionFromHeader d (tr (Fin.last k)).memory=solve A b ∧ ∀i,scalarBound (solveLengthBits L) (tr i) := by
  let T:=augmentedRows A b
  let v:=encodedGramInput T
  let L:=totalBits v
  have h3 : 3 ≤ solveLengthBits L := by dsimp only [solveLengthBits,solveBits];omega
  by_cases hm : m=0
  · subst m
    obtain ⟨tr,ht,hh,out,hout,hz⟩:=uniformSolveProgram_noRows A b
    exact ⟨2,by unfold solveTime;omega,tr,ht,hh,out,hout,fun i p=>by rw [hz i p];exact h3⟩
  · have hpos := Nat.pos_of_ne_zero hm
    let B:=L+3
    have hp (i : ℕ) : ratBits (v[i]?.getD 0) ≤ B := by
      cases hv : v[i]? with
      | none => change 3 ≤ L+3;omega
      | some q => exact (member_bits_le_totalBits (List.mem_of_getElem? hv)).trans (Nat.le_add_right _ _)
    have hT (i : Fin (d+1)) (j : Fin m) : ratBits (T i j) ≤ B := by
      have e:=congrFun (congrFun (gramInputMatrix_encoded T) i) j
      rw [←e];exact hp _
    have nbits : (d+1)*m ≤ L := (length_encodedGramInput T) ▸ entry_count_le_totalBits v
    have rpos : d+1 ≤ L+1 := (Nat.le_mul_of_pos_right (d+1) hpos).trans (nbits.trans (Nat.le_succ L))
    have mpos : m ≤ L+1 := (Nat.le_mul_of_pos_left m (Nat.succ_pos d)).trans (nbits.trans (Nat.le_succ L))
    have bound : solveBits (d+1) m B ≤ solveLengthBits L := solveBits_mono rpos mpos le_rfl
    have hB : B ≤ solveBits (d+1) m B := by dsimp only [solveBits];omega
    obtain ⟨k,hk,tr,ht,hh,out,hout,hs⟩ := uniformSolveProgram_safe A b
      (fun q=>ratBits q ≤ solveBits (d+1) m B) (solveValues_rational T hT) (fun i=>(hp i).trans hB)
    exact ⟨k,hk,tr,ht,hh,out,hout,fun i p=>(hs i p).trans bound⟩

end Elimination

namespace Elimination

open OrderedFieldRAM StructuredRAM UniformDeterminant
  TruthMines.Core.Optimization.UniformLinearSolver.Geometry Matrix

private theorem pow_le_pow_of_pos {u : ℕ} (hu : 1 ≤ u) {a b : ℕ} (hab : a ≤ b) :
    u ^ a ≤ u ^ b :=
  Nat.pow_le_pow_right hu hab

/-- Explicit `polyBound` envelope (`≤ 772000 * (d + m + 1) ^ 9`) for `solveTime d m`. -/
theorem solveTime_le_polyBound (d m : ℕ) :
    solveTime d m ≤ polyBound 772000 9 (d + m) := by
  let u : ℕ := d + m + 1
  have hu : 1 ≤ u := Nat.succ_le_succ (Nat.zero_le _)
  have hr : d + 1 ≤ u := by dsimp [u]; omega
  have hm : m ≤ u := by dsimp [u]; omega
  have hrm : (d + 1) + m + 1 ≤ 2 * u + 1 := by dsimp [u]; omega
  have hmono : solveTime d m ≤
      (200 * (2 * u + 1) ^ 2 +
        (6 + uniformTableTime u u (uniformRowDotCost u u u) +
          (6 + clearFlagsCost u + basisScanCost u)) + 1) +
      (maskTableCost u + 100 * (u + 1) ^ 2 +
        (gramInverseTime u + inverseVectorTime u)) + 2 := by
    dsimp only [solveTime, solveCoreTime, rowBasisTime, uniformTableTime, uniformEntryTime,
      uniformRowDotCost, clearFlagsCost, basisScanCost, basisProbeCost, decisionCost,
      maskTableCost, gramInverseTime, uniformCofactorTime, inverseVectorTime]
    gcongr
  have hexp :
      (200 * (2 * u + 1) ^ 2 +
        (6 + uniformTableTime u u (uniformRowDotCost u u u) +
          (6 + clearFlagsCost u + basisScanCost u)) + 1) +
      (maskTableCost u + 100 * (u + 1) ^ 2 +
        (gramInverseTime u + inverseVectorTime u)) + 2 =
      2350 * u ^ 0 + 17099 * u ^ 1 + 59083 * u ^ 2 + 126319 * u ^ 3 +
      182307 * u ^ 4 + 182108 * u ^ 5 + 126008 * u ^ 6 + 58000 * u ^ 7 +
      16000 * u ^ 8 + 2000 * u ^ 9 := by
    dsimp only [uniformTableTime, uniformEntryTime, uniformRowDotCost, clearFlagsCost,
      basisScanCost, basisProbeCost, decisionCost, maskTableCost, gramInverseTime,
      uniformCofactorTime, inverseVectorTime]
    ring
  have h0 := Nat.mul_le_mul_left 2350 (pow_le_pow_of_pos hu (by decide : 0 ≤ 9))
  have h1 := Nat.mul_le_mul_left 17099 (pow_le_pow_of_pos hu (by decide : 1 ≤ 9))
  have h2 := Nat.mul_le_mul_left 59083 (pow_le_pow_of_pos hu (by decide : 2 ≤ 9))
  have h3 := Nat.mul_le_mul_left 126319 (pow_le_pow_of_pos hu (by decide : 3 ≤ 9))
  have h4 := Nat.mul_le_mul_left 182307 (pow_le_pow_of_pos hu (by decide : 4 ≤ 9))
  have h5 := Nat.mul_le_mul_left 182108 (pow_le_pow_of_pos hu (by decide : 5 ≤ 9))
  have h6 := Nat.mul_le_mul_left 126008 (pow_le_pow_of_pos hu (by decide : 6 ≤ 9))
  have h7 := Nat.mul_le_mul_left 58000 (pow_le_pow_of_pos hu (by decide : 7 ≤ 9))
  have h8 := Nat.mul_le_mul_left 16000 (pow_le_pow_of_pos hu (by decide : 8 ≤ 9))
  rw [hexp] at hmono
  change solveTime d m ≤ 772000 * u ^ 9
  omega

/-- Explicit `polyBound` envelope (`≤ 560 * (L + 1) ^ 6`) for `solveLengthBits L`. -/
theorem solveLengthBits_le_polyBound (L : ℕ) :
    solveLengthBits L ≤ polyBound 560 6 L := by
  let v : ℕ := L + 1
  have hv : 1 ≤ v := Nat.succ_le_succ (Nat.zero_le _)
  have hexp : solveLengthBits L =
      29 * v ^ 0 + 65 * v ^ 1 + 89 * v ^ 2 + 122 * v ^ 3 +
      116 * v ^ 4 + 104 * v ^ 5 + 32 * v ^ 6 := by
    dsimp only [solveLengthBits, solveBits, dotBitBound, gramDetBits, detRegisterBits, v]
    ring
  have h0 := Nat.mul_le_mul_left 29 (pow_le_pow_of_pos hv (by decide : 0 ≤ 6))
  have h1 := Nat.mul_le_mul_left 65 (pow_le_pow_of_pos hv (by decide : 1 ≤ 6))
  have h2 := Nat.mul_le_mul_left 89 (pow_le_pow_of_pos hv (by decide : 2 ≤ 6))
  have h3 := Nat.mul_le_mul_left 122 (pow_le_pow_of_pos hv (by decide : 3 ≤ 6))
  have h4 := Nat.mul_le_mul_left 116 (pow_le_pow_of_pos hv (by decide : 4 ≤ 6))
  have h5 := Nat.mul_le_mul_left 104 (pow_le_pow_of_pos hv (by decide : 5 ≤ 6))
  rw [hexp]
  change _ ≤ 560 * v ^ 6
  omega

/-- Single-program ordered-field linear-system solver with explicit `polyBound 772000 9 (d + m)`
step bound over every ordered field `K : Type`. -/
theorem uniformSolveProgram_orderedField_polyBound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    let input := encodedGramInput (augmentedRows A b)
    ∃ k ≤ polyBound 772000 9 (d + m), ∃ tr : Fin (k + 1) → State K,
      Trace uniformSolveProgram (start [d + 1, m] input) k tr ∧
      (tr (Fin.last k)).output = some 0 ∧
      readSolution (packedGramLayout (d + 1) m) (tr (Fin.last k)).memory = solve A b ∧
      readSolutionFromHeader d (tr (Fin.last k)).memory = solve A b := by
  obtain ⟨k, hk, tr, htr, halt, out, outH, _⟩ := uniformSolveProgram_safe A b (fun _ => True)
    ⟨trivial, trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial, trivial,
      fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩ (fun _ => trivial)
  exact ⟨k, hk.trans (solveTime_le_polyBound d m), tr, htr, halt, out, outH⟩

/-- Single-program strongly polynomial rational linear-system solver with explicit
`polyBound 772000 9 (d + m)` step bound and `polyBound 560 6 (totalBits input)` scalar bit bound. -/
theorem uniformSolveProgram_stronglyPolynomial_polyBound {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    let input := encodedGramInput (augmentedRows A b)
    let L := totalBits input
    ∃ k ≤ polyBound 772000 9 (d + m), ∃ tr : Fin (k + 1) → State ℚ,
      Trace uniformSolveProgram (start [d + 1, m] input) k tr ∧
      (tr (Fin.last k)).output = some 0 ∧
      readSolution (packedGramLayout (d + 1) m) (tr (Fin.last k)).memory = solve A b ∧
      readSolutionFromHeader d (tr (Fin.last k)).memory = solve A b ∧
      ∀ i, scalarBound (polyBound 560 6 L) (tr i) := by
  obtain ⟨k, hk, tr, htr, halt, out, outH, hbits⟩ := uniformSolveProgram_stronglyPolynomial A b
  refine ⟨k, hk.trans (solveTime_le_polyBound d m), tr, htr, halt, out, outH, ?_⟩
  intro i j
  exact (hbits i j).trans (solveLengthBits_le_polyBound _)

end Elimination


/-! # Vertices of finite systems of inequalities

Adding the signed coordinate rows of a closed orthant makes the normals of a
finite system separate directions. A point with as few slack inequalities as
possible then has enough tight normals to determine its coordinates uniquely. -/




namespace PolyhedralWitnessBits

variable {K : Type*}

open Finset

variable {K E ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [Fintype ι]

private theorem moveToTightRow (A : ι → E →ₗ[K] K) (b : ι → K) (x d : E)
    (hx : ∀ i, A i x ≤ b i) (hd : ∀ i, A i x = b i → A i d = 0)
    (hpos : ∃ i, 0 < A i d) :
    ∃ y, (∀ i, A i y ≤ b i) ∧ (∀ i, A i x = b i → A i y = b i) ∧
      ∃ k, A k x < b k ∧ A k y = b k := by
  classical
  let s := univ.filter fun i => 0 < A i d
  obtain ⟨i, hi⟩ := hpos
  have hs : s.Nonempty := ⟨i, by simpa [s] using hi⟩
  let ratio := fun i => (b i - A i x) / A i d
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image ratio hs
  have hkpos : 0 < A k d := by simpa [s] using hk
  have hnonneg : 0 ≤ ratio k := div_nonneg (sub_nonneg.mpr (hx k)) hkpos.le
  have hhit : ratio k * A k d = b k - A k x := div_mul_cancel₀ _ hkpos.ne'
  refine ⟨x + ratio k • d, ?_, ?_, k, ?_, ?_⟩
  · intro j
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases hj : 0 < A j d
    · have hle : ratio k * A j d ≤ b j - A j x :=
        (le_div_iff₀ hj).mp (hmin j (by simpa [s] using hj))
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hnonneg (le_of_not_gt hj))).trans (hx j)
  · intro j hj
    simp [hd j hj, hj]
  · exact lt_of_le_of_ne (hx k) fun he => hkpos.ne' (hd k he)
  · simp only [map_add, map_smul, smul_eq_mul, hhit, add_sub_cancel]

/-- A nonempty pointed finite inequality system has a feasible point whose
active rows separate directions. The separating hypothesis holds after adding
the signed coordinate inequalities for any orthant. -/
theorem exists_feasible_tight_rows_separate (A : ι → E →ₗ[K] K) (b : ι → K)
    (hsep : ∀ d : E, (∀ i, A i d = 0) → d = 0)
    (hne : ∃ x, ∀ i, A i x ≤ b i) :
    ∃ x, (∀ i, A i x ≤ b i) ∧
      ∀ d : E, (∀ i, A i x = b i → A i d = 0) → d = 0 := by
  classical
  let slack := fun x : E => univ.filter fun i => A i x < b i
  let p := fun n : ℕ => ∃ x, (∀ i, A i x ≤ b i) ∧ (slack x).card = n
  obtain ⟨x₀, hx₀⟩ := hne
  have hex : ∃ n, p n := ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hcard⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun d hd => ?_⟩
  by_contra hne'
  obtain ⟨j, hj⟩ : ∃ i, A i d ≠ 0 := by
    by_contra! h
    exact hne' (hsep d h)
  have hmove : ∃ y, (∀ i, A i y ≤ b i) ∧ (∀ i, A i x = b i → A i y = b i) ∧
      ∃ k, A k x < b k ∧ A k y = b k := by
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · apply moveToTightRow A b x (-d) hx
      · intro i hi
        simp [hd i hi]
      · exact ⟨j, by simpa using hneg⟩
    · exact moveToTightRow A b x d hx hd ⟨j, hpos⟩
  obtain ⟨y, hy, hpres, k, hk, hky⟩ := hmove
  have hlt : slack y ⊂ slack x := by
    refine Finset.ssubset_iff_exists_subset_erase.mpr ⟨k, by simpa [slack] using hk, ?_⟩
    intro i hi
    have hyi : A i y < b i := by simpa [slack] using hi
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hyi.ne hky
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, lt_of_le_of_ne (hx i) fun he => hyi.ne (hpres i he)⟩
  have hsmall := Finset.card_lt_card hlt
  rw [hcard] at hsmall
  exact (Nat.find_min hex hsmall) ⟨y, hy, rfl⟩

/-- At some feasible point the tight normals span the whole dual space. -/
theorem exists_feasible_tight_rows_span (A : ι → E →ₗ[K] K) (b : ι → K)
    (hsep : ∀ d : E, (∀ i, A i d = 0) → d = 0)
    (hne : ∃ x, ∀ i, A i x ≤ b i) :
    ∃ x, (∀ i, A i x ≤ b i) ∧
      Submodule.span K (Set.range (fun i : {i // A i x = b i} => A i)) = ⊤ := by
  obtain ⟨x, hx, hker⟩ := exists_feasible_tight_rows_separate A b hsep hne
  refine ⟨x, hx, eq_top_iff.mpr fun f _ => mem_span_of_iInf_ker_le_ker ?_⟩
  intro d hd
  have h := hker d fun i hi => ((Submodule.mem_iInf _).mp hd ⟨i, hi⟩ : A i d = 0)
  simp [h]

open scoped Matrix

/-- An explicit square nonsingular subsystem of tight equalities at a feasible
vertex. The cardinality of the original row set does not enter the size of
this subsystem. -/
theorem exists_feasible_tight_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (b : ι → K)
    (hsep : ∀ d : κ → K, A *ᵥ d = 0 → d = 0) (hne : ∃ x, A *ᵥ x ≤ b) :
    ∃ x, A *ᵥ x ≤ b ∧ ∃ sel : κ → ι, Function.Injective sel ∧
      (A.submatrix sel id).det ≠ 0 ∧ ∀ j, (A *ᵥ x) (sel j) = b (sel j) := by
  classical
  let row (i : ι) : (κ → K) →ₗ[K] K := (LinearMap.proj (R := K) i).comp A.mulVecLin
  have hrow : ∀ d, (∀ i, row i d = 0) → d = 0 := fun d hd => hsep d (funext hd)
  obtain ⟨x, hx, hspan⟩ := exists_feasible_tight_rows_span row b hrow hne
  let tight := {i // row i x = b i}
  obtain ⟨σ, pick, hp, hs, hli⟩ := exists_linearIndependent' K (fun i : tight => row i)
  let forms : σ → (κ → K) →ₗ[K] K := (fun i : tight => row i) ∘ pick
  have hfull : Submodule.span K (Set.range forms) = ⊤ := hs.trans hspan
  let := Finite.of_injective pick hp
  let := Fintype.ofFinite σ
  let B : Module.Basis σ K ((κ → K) →ₗ[K] K) := Module.Basis.mk hli hfull.ge
  let e : κ ≃ σ := Fintype.equivOfCardEq <|
    (Module.finrank_eq_card_basis (Pi.basisFun K κ).dualBasis).symm.trans
      (Module.finrank_eq_card_basis B)
  let sel := fun j : κ => (pick (e j)).val
  refine ⟨x, hx, sel, Subtype.val_injective.comp (hp.comp e.injective), ?_,
    fun j => (pick (e j)).property⟩
  apply IsUnit.ne_zero
  apply (A.submatrix sel id).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply sub_eq_zero.mp
  apply hrow
  intro i
  have hz (j : σ) : forms j (u - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    have h := congrFun huv (e.symm j)
    change row (sel (e.symm j)) u = row (sel (e.symm j)) v at h
    simpa [forms, sel] using h
  have hm : row i ∈ Submodule.span K (Set.range forms) := by simp [hfull]
  apply Submodule.span_induction (p := fun f _ => f (u - v) = 0) _ _ _ _ hm
  · rintro _ ⟨j, rfl⟩
    exact hz j
  · simp
  · intro _ _ _ _ h₁ h₂
    simp [h₁, h₂]
  · intro _ _ _ h
    simp [h]

/-- Append one signed coordinate row per column. A true sign adds the row
`-xⱼ ≤ 0`, and a false sign adds `xⱼ ≤ 0`. -/
def orthantCutRows {κ : Type*} [DecidableEq κ] (A : Matrix ι κ K) (positive : κ → Bool) :
    Matrix (ι ⊕ κ) κ K :=
  Matrix.of fun i j => i.elim (fun r => A r j)
    (fun k => if j = k then (if positive k then -1 else 1) else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
@[simp] theorem orthantCutRows_mulVec_inl {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (positive : κ → Bool) (x : κ → K) (i : ι) :
    (orthantCutRows A positive *ᵥ x) (.inl i) = (A *ᵥ x) i := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
@[simp] theorem orthantCutRows_mulVec_inr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (positive : κ → Bool) (x : κ → K) (j : κ) :
    (orthantCutRows A positive *ᵥ x) (.inr j) = if positive j then -x j else x j := by
  simp [orthantCutRows, Matrix.mulVec, dotProduct, ite_mul]

/-- Every feasible system has a feasible point uniquely specified by as many
independent original or signed-coordinate equalities as there are variables.
The choice of orthant only changes row signs; its new right-hand sides are zero. -/
theorem exists_orthant_tight_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (b : ι → K) (hne : ∃ x, A *ᵥ x ≤ b) :
    ∃ (positive : κ → Bool) (x : κ → K), A *ᵥ x ≤ b ∧
      ∃ sel : κ → ι ⊕ κ, Function.Injective sel ∧
        ((orthantCutRows A positive).submatrix sel id).det ≠ 0 ∧
        ∀ j, (orthantCutRows A positive *ᵥ x) (sel j) = (sel j).elim b (fun _ => 0) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let positive := fun j => decide (0 ≤ x₀ j)
  let cut := orthantCutRows A positive
  let rhs : ι ⊕ κ → K := Sum.elim b (fun _ => 0)
  have hfeas : cut *ᵥ x₀ ≤ rhs := by
    intro i
    cases i with
    | inl i => exact hx₀ i
    | inr j =>
      by_cases hj : 0 ≤ x₀ j
      · simp [cut, rhs, positive, hj]
      · simpa [cut, rhs, positive, hj] using (le_of_not_ge hj)
  have hsep (d : κ → K) (hd : cut *ᵥ d = 0) : d = 0 := by
    funext j
    have h := congrFun hd (.inr j)
    cases hj : positive j <;> simpa [cut, hj] using h
  obtain ⟨x, hx, sel, hs, hdet, ht⟩ := exists_feasible_tight_submatrix cut rhs hsep ⟨_, hfeas⟩
  exact ⟨positive, x, fun i => hx (.inl i), sel, hs, hdet, ht⟩

end PolyhedralWitnessBits

/-! Small rational witnesses for finite rational systems over ordered fields. -/




namespace PolyhedralWitnessBits
open UniformDeterminant

variable {K : Type*}

open scoped BigOperators Matrix

/-- A nonempty rational polyhedron over any ordered field contains a rational point.
The height bound uses only the number of variables and the maximum row-entry
height, so it applies even when the number of inequalities is exponential. -/
theorem exists_small_rat_feasible
    {K ι κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (b : ι → ℚ) {B : ℕ} (hB : 1 ≤ B)
    (hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B)
    (hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B)
    (hne : ∃ x : κ → K, (A.map (fun z : ℚ => (z : K))) *ᵥ x ≤ fun i => (b i : K)) :
    ∃ q : κ → ℚ, A *ᵥ q ≤ b ∧ ∀ j,
      (q j).num.natAbs ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ ∧
      (q j).den ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ := by
  classical
  let A' := A.map (fun z : ℚ => (z : K))
  obtain ⟨p, x, hx, sel, _, hdet, ht⟩ := exists_orthant_tight_submatrix A' _ hne
  let M := (orthantCutRows A p).submatrix sel id
  let r : κ → ℚ := fun j => (sel j).elim b (fun _ => 0)
  have hC : M.map (fun z : ℚ => (z : K)) = (orthantCutRows A' p).submatrix sel id := by
    ext i j
    cases hi : sel i with
    | inl k => simp [M, orthantCutRows, hi, A']
    | inr k =>
      by_cases hj : j = k <;> cases hp : p k <;> simp [M, orthantCutRows, hi, hj, hp]
  have hM : ∀ i j, (M i j).num.natAbs ≤ B ∧ (M i j).den ≤ B := by
    intro i j
    cases hi : sel i with
    | inl k => simpa [M, orthantCutRows, hi] using hA k j
    | inr k =>
      by_cases hj : j = k <;> cases hp : p k <;> simpa [M, orthantCutRows, hi, hj, hp] using hB
  have hr : ∀ i, (r i).num.natAbs ≤ B ∧ (r i).den ≤ B := by
    intro i
    cases hi : sel i with
    | inl k => simpa [r, hi] using hb k
    | inr k => simpa [r, hi] using hB
  have hdetQ : M.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← hC, ← Rat.cast_det, hz, Rat.cast_zero]
  have hMx : (M.map (fun z : ℚ => (z : K))) *ᵥ x = fun j => (r j : K) := by
    rw [hC]
    funext i
    change (orthantCutRows A' p *ᵥ x) (sel i) = (r i : K)
    rw [ht i]
    cases hi : sel i <;> simp [r, hi]
  obtain ⟨q, hq⟩ := exists_small_rat_of_tight_system M r hM hr hdetQ x hMx
  refine ⟨q, ?_, fun j => (hq j).2⟩
  intro i
  have hqx : (fun j => (q j : K)) = x := funext fun j => (hq j).1
  have hqi : ((A *ᵥ q) i : K) ≤ (b i : K) := by
    calc
      ((A *ᵥ q) i : K) = (A' *ᵥ x) i := by
        rw [← hqx]
        change ((∑ j, A i j * q j : ℚ) : K) = ∑ j, (A i j : K) * (q j : K)
        push_cast; rfl
      _ ≤ _ := hx i
  exact_mod_cast hqi

section Pins

variable {K ι κ σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype κ] [DecidableEq κ]

def pinRows (A : Matrix ι κ K) (idx : σ → κ) : Matrix (ι ⊕ (σ × Bool)) κ K :=
  Matrix.of fun row j => row.elim (fun i => A i j) (fun p =>
    if j = idx p.1 then (if p.2 then 1 else -1) else 0)

def pinBounds (b : ι → K) (g : σ → K) : ι ⊕ (σ × Bool) → K :=
  Sum.elim b fun p => if p.2 then g p.1 else -g p.1

private theorem pinRows_spec (A : Matrix ι κ K) (b : ι → K) (idx : σ → κ)
    (g : σ → K) (x : κ → K) :
    pinRows A idx *ᵥ x ≤ pinBounds b g ↔ A *ᵥ x ≤ b ∧ ∀ i, x (idx i) = g i := by
  have pos (i : σ) : (pinRows A idx *ᵥ x) (.inr (i,true)) = x (idx i) := by
    simp [pinRows, Matrix.mulVec, dotProduct, ite_mul]
  have neg (i : σ) : (pinRows A idx *ᵥ x) (.inr (i,false)) = -x (idx i) := by
    simp [pinRows, Matrix.mulVec, dotProduct, ite_mul]
  constructor
  · intro h
    refine ⟨fun i => h (.inl i), fun i => le_antisymm ?_ ?_⟩
    · simpa only [pos, pinBounds, Sum.elim_inr, ite_true] using h (.inr (i,true))
    · have hneg := h (.inr (i,false))
      change (pinRows A idx *ᵥ x) (.inr (i,false)) ≤ -g i at hneg
      exact neg_le_neg_iff.mp ((neg i) ▸ hneg)
  · rintro ⟨h, fixed⟩ (i | ⟨i,s⟩)
    · exact h i
    · cases s <;> simp [pos, neg, fixed, pinBounds]

/-- The small rational point can be required to extend predetermined rational
coordinates. Each prescribed equality contributes two unit-coordinate rows. -/
theorem exists_small_rat_feasible_with_fixed [Fintype ι] [Fintype σ]
    (A : Matrix ι κ ℚ) (b : ι → ℚ) (idx : σ → κ) (g : σ → ℚ)
    {B : ℕ} (hB : 1 ≤ B)
    (hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B)
    (hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B)
    (hg : ∀ i, (g i).num.natAbs ≤ B ∧ (g i).den ≤ B)
    (hne : ∃ x : κ → K, (A.map (fun z : ℚ => (z : K))) *ᵥ x ≤ (fun i => (b i : K)) ∧
      ∀ i, x (idx i) = (g i : K)) :
    ∃ q : κ → ℚ, A *ᵥ q ≤ b ∧ (∀ i, q (idx i) = g i) ∧ ∀ j,
      (q j).num.natAbs ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ ∧
      (q j).den ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ := by
  classical
  let M := pinRows A idx
  let r := pinBounds b g
  have hM : ∀ i j, (M i j).num.natAbs ≤ B ∧ (M i j).den ≤ B := by
    rintro (i | ⟨i,s⟩) j
    · exact hA i j
    · by_cases hj : j = idx i <;> cases s <;> simpa [M, pinRows, hj] using hB
  have hr : ∀ i, (r i).num.natAbs ≤ B ∧ (r i).den ≤ B := by
    rintro (i | ⟨i,s⟩)
    · exact hb i
    · cases s <;> simpa [r, pinBounds] using hg i
  have hcastM : M.map (fun z : ℚ => (z : K)) = pinRows (A.map (fun z : ℚ => (z : K))) idx := by
    ext i j
    rcases i with i | ⟨i,s⟩
    · rfl
    · by_cases hj : j = idx i <;> cases s <;> simp [M, pinRows, hj]
  have hcastR : (fun i => (r i : K)) = pinBounds (fun i => (b i : K)) (fun i => (g i : K)) := by
    funext i
    rcases i with i | ⟨i,s⟩
    · rfl
    · cases s <;> simp [r, pinBounds]
  obtain ⟨x, hx, hfixed⟩ := hne
  have hne' : ∃ y : κ → K, M.map (fun z : ℚ => (z : K)) *ᵥ y ≤ (fun i => (r i : K)) := by
    rw [hcastM, hcastR]
    exact ⟨x, (pinRows_spec _ _ _ _ _).mpr ⟨hx, hfixed⟩⟩
  obtain ⟨q, hq, hheight⟩ := exists_small_rat_feasible M r hB hM hr hne'
  obtain ⟨hineq, hpins⟩ := (pinRows_spec _ _ _ _ _).mp hq
  exact ⟨q, hineq, hpins, hheight⟩

end Pins

end PolyhedralWitnessBits

namespace PolyhedralWitnessBits

open scoped BigOperators Matrix
open OrderedFieldRAM StructuredRAM UniformDeterminant Farkas

private theorem row_length_le_flatten {row : List ℚ} {rows : List (List ℚ)} (h : row ∈ rows) :
    row.length ≤ rows.flatten.length := by
  induction rows with
  | nil => simp at h
  | cons l ls ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simpa using (ih h).trans (Nat.le_add_left ls.flatten.length l.length)

/-- Nonempty row count guarantees both dimensions `m` and `d` are bounded by `totalBits (affineInput A b)`. -/
theorem dimensions_le_totalBits {m d : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    m ≤ totalBits (affineInput A b) ∧ d ≤ totalBits (affineInput A b) := by
  let rows := List.ofFn fun i => List.ofFn (A i)
  have hlen : rows.flatten.length + m ≤ totalBits (affineInput A b) := by
    simpa [affineInput, matrixEntries, rows] using entry_count_le_totalBits (affineInput A b)
  have hrow : List.ofFn (A ⟨0, hm⟩) ∈ rows := List.mem_ofFn.mpr ⟨⟨0, hm⟩, rfl⟩
  have hd : d ≤ rows.flatten.length := by simpa using row_length_le_flatten hrow
  omega

/-- Entrywise numerator/denominator bounds from `OrderedFieldRAM.ratBits`. -/
theorem height_le_two_pow_of_ratBits {q : ℚ} {L : ℕ} (h : ratBits q ≤ L) :
    q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L := by
  unfold ratBits at h
  constructor <;> exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Every rational linear system `A x ≤ b` feasible over ANY ordered field extension `K`
admits a rational solution `q : Fin d → ℚ` whose coordinate bit lengths are bounded by
`3 + 2 * (L² + (L + 1)(L + 2)L)` where `L = totalBits (affineInput A b)`. -/
theorem exists_lp_point_polynomial_bits {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hne : ∃ x : Fin d → K, A.map (fun z : ℚ => (z : K)) *ᵥ x ≤ fun i => (b i : K)) :
    let L := totalBits (affineInput A b)
    ∃ q : Fin d → ℚ, A *ᵥ q ≤ b ∧ ∀ j, ratBits (q j) ≤ 3 + 2 * (L * L + (L + 1) * (L + 2) * L) := by
  let L := totalBits (affineInput A b)
  have hA (i : Fin m) (j : Fin d) : ratBits (A i j) ≤ L := by
    apply member_bits_le_totalBits
    apply List.mem_append_left
    exact List.mem_flatten.mpr ⟨List.ofFn (A i), List.mem_ofFn.mpr ⟨i, rfl⟩,
      List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  have hb (i : Fin m) : ratBits (b i) ≤ L :=
    member_bits_le_totalBits (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  obtain ⟨q, hq, hh⟩ := exists_small_rat_feasible A b Nat.one_le_two_pow
    (fun i j => height_le_two_pow_of_ratBits (hA i j)) (fun i => height_le_two_pow_of_ratBits (hb i)) hne
  refine ⟨q, hq, ?_⟩
  intro j
  have hn := log2_le_of_cramer_height (hh j).1
  have hd := log2_le_of_cramer_height (hh j).2
  simp only [Fintype.card_fin, Nat.log2_two_pow] at hn hd
  have hdim : d ≤ L := (dimensions_le_totalBits hm A b).2
  change ratBits (q j) ≤ 3 + 2 * (L * L + (L + 1) * (L + 2) * L)
  calc
    ratBits (q j) ≤ 3 + 2 * (d * d + (L + 1) * (d + 2) * d) := by unfold ratBits; omega
    _ ≤ _ := by gcongr

abbrev CertificateRow (m d : ℕ) := Fin m ⊕ (Option (Fin d) × Bool)

def certificateMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    Matrix (CertificateRow m d) (Fin m) ℚ :=
  Matrix.of fun row i => row.elim (fun j => if i = j then -1 else 0) fun p =>
    let v := p.1.elim (b i) (fun j => A i j)
    if p.2 then v else -v

def certificateRhs {m d : ℕ} : CertificateRow m d → ℚ :=
  Sum.elim (fun _ => 0) fun p =>
    let v := p.1.elim (-1 : ℚ) (fun _ => 0)
    if p.2 then v else -v

private theorem certificateRows_spec {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b y : Fin m → ℚ) :
    certificateMatrix A b *ᵥ y ≤ certificateRhs ↔
      0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 := by
  let M := certificateMatrix A b
  let val (k : Option (Fin d)) := k.elim (b ⬝ᵥ y) ((A.transpose *ᵥ y) ·)
  let rhs (k : Option (Fin d)) := k.elim (-1 : ℚ) (fun _ => 0)
  have row (k : Option (Fin d)) (s : Bool) :
      (M *ᵥ y) (.inr (k, s)) = if s then val k else -val k := by
    cases k <;> cases s <;> simp [M, certificateMatrix, val, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have coord (i : Fin m) : (M *ᵥ y) (.inl i) = -y i := by
    simp [M, certificateMatrix, Matrix.mulVec, dotProduct, ite_mul]
  constructor
  · intro h
    have heq (k : Option (Fin d)) : val k = rhs k := by
      have h1 := h (.inr (k, true))
      have h2 := h (.inr (k, false))
      change (M *ᵥ y) (.inr (k, true)) ≤ rhs k at h1
      change (M *ᵥ y) (.inr (k, false)) ≤ -rhs k at h2
      simp only [row, ite_true, Bool.false_eq_true, ite_false, neg_le_neg_iff] at h1 h2
      exact le_antisymm h1 h2
    refine ⟨?_, funext (fun j => heq (some j)), heq none⟩
    intro i
    have h0 := h (.inl i)
    change (M *ᵥ y) (.inl i) ≤ 0 at h0
    simpa [coord] using h0
  · rintro ⟨h0, hA, hb⟩ (i | ⟨k, s⟩)
    · change (M *ᵥ y) (.inl i) ≤ 0
      simpa [coord] using h0 i
    · change (M *ᵥ y) (.inr (k, s)) ≤ (if s then rhs k else -rhs k)
      rw [row]
      have heq : val k = rhs k := by cases k <;> simp [val, rhs, hA, hb]
      simp [heq]

/-- Sparse normalized Farkas multipliers can be replaced by polynomial-bit rational multipliers
without activating any previously zero coordinate. -/
theorem exists_short_normalized_certificate {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b y : Fin m → ℚ) (hy : 0 ≤ y)
    (hyA : A.transpose *ᵥ y = 0) (hyb : b ⬝ᵥ y = -1) :
    let L := totalBits (affineInput A b)
    ∃ z : Fin m → ℚ, 0 ≤ z ∧ A.transpose *ᵥ z = 0 ∧ b ⬝ᵥ z = -1 ∧
      (∀ i, y i = 0 → z i = 0) ∧
      ∀ i, ratBits (z i) ≤ 3 + 2 * (L * L + (L + 1) * (L + 2) * L) := by
  classical
  let L := totalBits (affineInput A b)
  let B := 2 ^ L
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have hA (i : Fin m) (j : Fin d) : (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B := by
    apply height_le_two_pow_of_ratBits
    apply member_bits_le_totalBits
    apply List.mem_append_left
    exact List.mem_flatten.mpr ⟨List.ofFn (A i), List.mem_ofFn.mpr ⟨i, rfl⟩,
      List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  have hb (i : Fin m) : (b i).num.natAbs ≤ B ∧ (b i).den ≤ B :=
    height_le_two_pow_of_ratBits (member_bits_le_totalBits
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  let M := certificateMatrix A b
  let r : CertificateRow m d → ℚ := certificateRhs
  let zeroRows := {i : Fin m // y i = 0}
  have hM (i : CertificateRow m d) (j : Fin m) :
      (M i j).num.natAbs ≤ B ∧ (M i j).den ≤ B := by
    rcases i with k | ⟨_ | k, s⟩
    · by_cases hj : j = k <;> simpa [M, certificateMatrix, hj] using hB
    · cases s <;> simpa [M, certificateMatrix] using hb j
    · cases s <;> simpa [M, certificateMatrix] using hA j k
  have hr (i : CertificateRow m d) : (r i).num.natAbs ≤ B ∧ (r i).den ≤ B := by
    rcases i with k | ⟨_ | k, s⟩
    · simpa [r, certificateRhs] using hB
    · cases s <;> simpa [r, certificateRhs] using hB
    · cases s <;> simpa [r, certificateRhs] using hB
  have hne : ∃ t : Fin m → ℚ, M.map (fun z : ℚ => (z : ℚ)) *ᵥ t ≤ (fun i => (r i : ℚ)) ∧
      ∀ i : zeroRows, t i.val = (0 : ℚ) := by
    refine ⟨y, ?_, fun i => i.2⟩
    have h := (certificateRows_spec A b y).mpr ⟨hy, hyA, hyb⟩
    simpa [M, r] using h
  have hz0 (_ : zeroRows) : (0 : ℚ).num.natAbs ≤ B ∧ (0 : ℚ).den ≤ B := by simpa using hB
  obtain ⟨z, hz, hp, hh⟩ := exists_small_rat_feasible_with_fixed M r
    (fun i : zeroRows => i.val) (fun _ => 0) hB hM hr hz0 hne
  obtain ⟨hn, hAz, hbz⟩ := (certificateRows_spec A b z).mp hz
  refine ⟨z, hn, hAz, hbz, fun i hi => hp ⟨i, hi⟩, ?_⟩
  intro i
  have hn' := log2_le_of_cramer_height (hh i).1
  have hd' := log2_le_of_cramer_height (hh i).2
  simp only [Fintype.card_fin, B, Nat.log2_two_pow] at hn' hd'
  have hm : m ≤ L := (dimensions_le_totalBits (Nat.zero_lt_of_lt i.isLt) A b).1
  change ratBits (z i) ≤ 3 + 2 * (L * L + (L + 1) * (L + 2) * L)
  calc
    _ ≤ 3 + 2 * (m * m + (L + 1) * (m + 2) * m) := by unfold ratBits; omega
    _ ≤ _ := by gcongr

/-- Explicit polynomial-bit primal or sparse normalized Farkas witness theorem for any rational
linear system `A x ≤ b` with `0 < m`. -/
theorem exists_short_feasibility_output {m d : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    let L := totalBits (affineInput A b)
    let bits := 3 + 2 * (L * L + (L + 1) * (L + 2) * L)
    (∃ x : Fin d → ℚ, A *ᵥ x ≤ b ∧ ∀ j, ratBits (x j) ≤ bits) ∨
    (∃ y : Fin m → ℚ, 0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
      (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1 ∧
      ∀ i, ratBits (y i) ≤ bits) := by
  rcases Farkas.sparse_alternative A b with ⟨x, hx⟩ | ⟨y, hy, hAy, hby, hs⟩
  · left
    exact exists_lp_point_polynomial_bits (K := ℚ) hm A b ⟨x, by simpa using hx⟩
  · obtain ⟨z, hz, hAz, hbz, hsupport, hbits⟩ :=
      exists_short_normalized_certificate A b y hy hAy hby
    refine Or.inr ⟨z, hz, hAz, hbz, ?_, hbits⟩
    apply (Finset.card_le_card ?_).trans hs
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi (hsupport i h)

end PolyhedralWitnessBits

end TruthMines.Core.Optimization
