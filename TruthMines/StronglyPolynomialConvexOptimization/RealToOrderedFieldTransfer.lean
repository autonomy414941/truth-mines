module

public import TruthMines.Core.Optimization.OrderedFieldRAMTransfer
public import TruthMines.StronglyPolynomialConvexOptimization.UniformMonotoneLCPRAMCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Ordered-Field Transfer (`ℝ → IsRealClosed → ∀ K : Type`) for All Optimization Classes

Combines Artin–Schreier real closure (`exists_realClosed_ordered_extension`), Cohen–Hörmander /
Tarski quantifier elimination (`OrderedRingFormula.holds_zero_iff_real`), bounded-step symbolic
`OrderedFieldRAM` unrolling (`orderedFieldRAM_semantic_transfer_real_to_realClosed`), and
homomorphism trace descent (`orderedFieldLP_descent_of_extension`,
`orderedFieldMonotoneLCP_descent_of_extension`,
`orderedFieldMonotoneLCPSignOracle_descent_of_extension`) to formalize the model-theoretic
ordered-field transfer principle of `lp.tex` §2.4 ("Ordered fields") and `quadratic.tex` §6.3:

1. **Program-Preserving `ℝ ↔ ∀ K : Type` Equivalence for LP Feasibility (`Theorem 1.1`)**:
   The *exact same* `OrderedFieldRAM.Program` `p` and step-bound pair `(c, e)` solves normalized
   linear feasibility over every ordered field `K : Type` if and only if it solves normalized
   linear feasibility over `ℝ` (`orderedFieldLPFeasibility_of_real_program`,
   `stronglyPolynomialOrderedFieldLPFeasibility_iff_real`).
2. **Program-Preserving `ℝ ↔ ∀ K : Type` Equivalence for Monotone LCP & Sign Separation
   (`Theorem 6.1`, `quadratic.tex` §6.2–§6.3)**:
   The *exact same* `Program` and `(c, e)` solves `MonotoneLCPOutput` (respectively
   `OrderedFieldMonotoneLCPSignOracleSolver`) over every ordered field `K : Type` if and only if it
   does so over `ℝ` (`orderedFieldMonotoneLCP_of_real_program`,
   `orderedFieldMonotoneLCPSignOracle_of_real_program`,
   `stronglyPolynomialOrderedFieldMonotoneLCP_iff_real`,
   `stronglyPolynomialOrderedFieldMonotoneLCPSignOracle_iff_real`).
3. **Single-Program `ℝ` + `ℚ`-Bit-Bound Synthesis (`uniformSingleProgram*_of_real_and_rationalBits`)**:
   Because `ℝ`-correctness automatically transfers to `K = ℚ`, any single `Program` proved correct
   over `ℝ` whose halting `ℚ`-traces satisfy polynomial `scalarBound` automatically satisfies
   `UniformSingleProgramLPFeasibility`, `UniformSingleProgramMonotoneLCPSignOracle`, and
   `UniformSingleProgramMonotoneLCP`, reducing all five `@[open_question]` flagship targets in
   `Questions.lean` to `ℝ`-correctness and `ℚ` intermediate bit-length bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix TruthMines.Core.Algebra.RealClosed
open TruthMines.Core.Optimization.OrderedFieldRAM
open TruthMines.Core.Optimization.OrderedFieldRAMTransfer
open scoped BigOperators Matrix

/-! ## Section 1: Input Tape Flatten/Decode Bijections (`lpInput` and `lcpInput`) -/

section TapeBijection

private theorem flatten_length_of_const {α : Type*} {d : Nat} :
    ∀ (rows : List (List α)), (∀ l ∈ rows, l.length = d) →
      rows.flatten.length = rows.length * d
  | [], _ => by simp
  | l :: ls, h => by
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      rw [h l (List.mem_cons_self ..),
        flatten_length_of_const ls (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      ring

private theorem flatten_getElem_of_const {α : Type*} {d : Nat} :
    ∀ (rows : List (List α)) (h : ∀ l ∈ rows, l.length = d)
      (i : Nat) (hi : i < rows.length) (j : Nat) (hj : j < d),
      rows.flatten[i * d + j]'(by rw [flatten_length_of_const rows h]; nlinarith) =
        (rows[i]'hi)[j]'(by rw [h _ (List.getElem_mem hi)]; exact hj)
  | [], _, i, hi, _, _ => by simp at hi
  | l :: _, h, 0, _, j, hj => by
      have hl : l.length = d := h l (List.mem_cons_self ..)
      simp only [List.flatten_cons, zero_mul, zero_add]
      rw [List.getElem_append_left (by omega)]
      rfl
  | l :: ls, h, i + 1, hi, j, hj => by
      have hl : l.length = d := h l (List.mem_cons_self ..)
      have hls : ∀ r ∈ ls, r.length = d := fun r hr => h r (List.mem_cons_of_mem _ hr)
      have hi' : i < ls.length := by simpa using hi
      simp only [List.flatten_cons]
      have hge : l.length ≤ (i + 1) * d + j := by rw [hl]; nlinarith
      rw [List.getElem_append_right hge]
      have hidx : (i + 1) * d + j - l.length = i * d + j := by
        rw [hl, Nat.succ_mul]
        omega
      have hget : ls.flatten[(i + 1) * d + j - l.length]'(by
          rw [hidx, flatten_length_of_const ls hls]; nlinarith) =
        ls.flatten[i * d + j]'(by rw [flatten_length_of_const ls hls]; nlinarith) := by
        congr 1
      rw [hget, flatten_getElem_of_const ls hls i hi' j hj]
      rfl

theorem length_matrixEntries {α : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) α) :
    (matrixEntries A).length = m * d := by
  unfold matrixEntries
  rw [flatten_length_of_const (d := d) _ (fun l hl => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    simp)]
  simp

theorem getElem_matrixEntries {α : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) α)
    (i : Fin m) (j : Fin d) :
    (matrixEntries A)[i.val * d + j.val]'(by
      rw [length_matrixEntries]; nlinarith [i.isLt, j.isLt]) = A i j := by
  unfold matrixEntries
  have hconst : ∀ l ∈ (List.ofFn fun r : Fin m => List.ofFn (A r)), l.length = d := by
    intro l hl
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
    simp
  have h := flatten_getElem_of_const (List.ofFn fun r : Fin m => List.ofFn (A r)) hconst
    i.val (by simp) j.val j.isLt
  exact h.trans (by simp)

theorem length_lpInput {K : Type*} [Field K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) :
    (lpInput A b).length = m * d + m := by
  simp [lpInput, length_matrixEntries]

/-- Flat coordinate index of `A i j` in `lpInput A b`. -/
def lpMatIdx {m d : Nat} (i : Fin m) (j : Fin d) : Fin (m * d + m) :=
  ⟨i.val * d + j.val, by nlinarith [i.isLt, j.isLt]⟩

/-- Flat coordinate index of `b i` in `lpInput A b`. -/
def lpRHSIdx {m d : Nat} (i : Fin m) : Fin (m * d + m) :=
  ⟨m * d + i.val, by omega⟩

/-- Decode an `m × d` matrix from a flat input vector `x : Fin (m * d + m) → K`. -/
def decodeLPMatrix {K : Type*} (m d : Nat) (x : Fin (m * d + m) → K) :
    Matrix (Fin m) (Fin d) K :=
  Matrix.of fun i j => x (lpMatIdx i j)

/-- Decode a length-`m` right-hand side vector from `x : Fin (m * d + m) → K`. -/
def decodeLPRHS {K : Type*} (m d : Nat) (x : Fin (m * d + m) → K) : Fin m → K :=
  fun i => x (lpRHSIdx i)

/-- Encode `(A, b)` as a flat vector `Fin (m * d + m) → K`. -/
def encodeLPVec {K : Type*} [Field K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : Fin (m * d + m) → K :=
  fun idx => (lpInput A b)[idx.val]'(by rw [length_lpInput]; exact idx.isLt)

theorem ofFn_encodeLPVec {K : Type*} [Field K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    List.ofFn (encodeLPVec A b) = lpInput A b := by
  refine List.ext_getElem (by simp [length_lpInput]) fun k hk1 hk2 => ?_
  simp [encodeLPVec]

private theorem getElem_lpInput_eq {K : Type*} [Field K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (k : Nat)
    (hk : k < (lpInput A b).length) :
    (lpInput A b)[k]'hk =
      (matrixEntries A ++ List.ofFn b)[k]'(by simpa [lpInput] using hk) :=
  rfl

@[simp]
theorem decodeLPMatrix_encodeLPVec {K : Type*} [Field K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    decodeLPMatrix m d (encodeLPVec A b) = A := by
  ext i j
  dsimp only [decodeLPMatrix, Matrix.of_apply, encodeLPVec]
  rw [getElem_lpInput_eq]
  have hlt : (lpMatIdx i j).val < (matrixEntries A).length := by
    dsimp only [lpMatIdx]
    rw [length_matrixEntries]; nlinarith [i.isLt, j.isLt]
  rw [List.getElem_append_left hlt]
  exact getElem_matrixEntries A i j

@[simp]
theorem decodeLPRHS_encodeLPVec {K : Type*} [Field K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    decodeLPRHS m d (encodeLPVec A b) = b := by
  funext i
  dsimp only [decodeLPRHS, encodeLPVec]
  rw [getElem_lpInput_eq]
  have hge : (matrixEntries A).length ≤ (lpRHSIdx (d := d) i).val := by
    dsimp only [lpRHSIdx]
    rw [length_matrixEntries]; omega
  rw [List.getElem_append_right hge]
  have hsub : (lpRHSIdx (d := d) i).val - (matrixEntries A).length = i.val := by
    dsimp only [lpRHSIdx]
    rw [length_matrixEntries]; omega
  have hget :
      (List.ofFn b)[(lpRHSIdx (d := d) i).val - (matrixEntries A).length]'(by simp [hsub]) =
        (List.ofFn b)[i.val]'(by simp) := by
    congr 1
  rw [hget, List.getElem_ofFn]

theorem lpInput_decode {K : Type*} [Field K] {m d : Nat} (x : Fin (m * d + m) → K) :
    lpInput (decodeLPMatrix m d x) (decodeLPRHS m d x) = List.ofFn x := by
  let A := decodeLPMatrix m d x
  let b := decodeLPRHS m d x
  refine List.ext_getElem (by simp [length_lpInput]) fun k hk1 hk2 => ?_
  have hk_len : k < m * d + m := by simpa using hk2
  rw [List.getElem_ofFn, getElem_lpInput_eq A b k hk1]
  by_cases hmd : k < m * d
  · have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      simp at hmd
    have hlt : k < (matrixEntries A).length := by
      rw [length_matrixEntries]; exact hmd
    rw [List.getElem_append_left hlt]
    let i : Fin m := ⟨k / d, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hmd)⟩
    let j : Fin d := ⟨k % d, Nat.mod_lt k hd_pos⟩
    have hk_eq : i.val * d + j.val = k := by
      dsimp only [i, j]
      have hdiv := Nat.div_add_mod k d
      linarith
    have hget :
        (matrixEntries A)[k]'hlt =
          (matrixEntries A)[i.val * d + j.val]'(by rw [hk_eq]; exact hlt) := by
      congr 1; exact hk_eq.symm
    rw [hget, getElem_matrixEntries]
    dsimp only [A, decodeLPMatrix, Matrix.of_apply, lpMatIdx]
    congr 1
    exact Fin.ext hk_eq
  · have hge : (matrixEntries A).length ≤ k := by
      rw [length_matrixEntries]; omega
    rw [List.getElem_append_right hge]
    let i : Fin m := ⟨k - m * d, by omega⟩
    have hsub : k - (matrixEntries A).length = i.val := by
      dsimp only [i]; rw [length_matrixEntries]
    have hget :
        (List.ofFn b)[k - (matrixEntries A).length]'(by simp [hsub]) =
        (List.ofFn b)[i.val]'(by simp) := by
      congr 1
    rw [hget, List.getElem_ofFn]
    dsimp only [b, decodeLPRHS, lpRHSIdx, i]
    congr 1
    apply Fin.ext
    dsimp only
    omega

theorem lcpInput_eq_lpInput {K : Type*} [Field K] {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    lcpInput M q = lpInput M q := rfl

end TapeBijection

/-! ## Section 2: First-Order Formula Encoding and Transfer for LP Feasibility (`Theorem 1.1`) -/

section LPFeasibilityTransfer

universe u

/-- Symbolic polynomial matrix of indeterminates `X (lpMatIdx i j)`. -/
noncomputable def symLPPolyMatrix (m d : Nat) :
    Matrix (Fin m) (Fin d) (MvPolynomial (Fin (m * d + m)) ℤ) :=
  Matrix.of fun i j => MvPolynomial.X (lpMatIdx i j)

/-- Quantifier-free formula asserting `r ≤ (decodeLPMatrix m d x).rank` via `r × r` minor
determinants. -/
noncomputable def rankAtLeastFormula (m d r : Nat) : OrderedRingFormula (m * d + m) :=
  let P := symLPPolyMatrix m d
  disjList ((Finset.univ : Finset (Fin r → Fin m)).toList.map fun rows =>
    disjList ((Finset.univ : Finset (Fin r → Fin d)).toList.map fun cols =>
      .not (.eqZero (P.submatrix rows cols).det)))

theorem holds_rankAtLeastFormula_iff {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m d r : Nat) (x : Fin (m * d + m) → R) :
    (rankAtLeastFormula m d r).Holds R x ↔ r ≤ (decodeLPMatrix m d x).rank := by
  rw [le_rank_iff_exists_submatrix_det_ne_zero]
  dsimp only [rankAtLeastFormula]
  rw [holds_disjList_iff]
  have hdet_eval : ∀ (rows : Fin r → Fin m) (cols : Fin r → Fin d),
      mvEvalInt x ((symLPPolyMatrix m d).submatrix rows cols).det =
        ((decodeLPMatrix m d x).submatrix rows cols).det := by
    intro rows cols
    rw [RingHom.map_det]
    congr 1
    ext i' j'
    simp [symLPPolyMatrix, decodeLPMatrix, mvEvalInt]
  constructor
  · rintro ⟨φ₁, hmem₁, hholds₁⟩
    obtain ⟨rows, _, rfl⟩ := List.mem_map.mp hmem₁
    rw [holds_disjList_iff] at hholds₁
    obtain ⟨φ₂, hmem₂, hholds₂⟩ := hholds₁
    obtain ⟨cols, _, rfl⟩ := List.mem_map.mp hmem₂
    dsimp only [OrderedRingFormula.Holds] at hholds₂
    rw [hdet_eval] at hholds₂
    exact ⟨rows, cols, hholds₂⟩
  · rintro ⟨rows, cols, hdet⟩
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ rows)), ?_⟩
    rw [holds_disjList_iff]
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ cols)), ?_⟩
    dsimp only [OrderedRingFormula.Holds]
    rwa [hdet_eval]

/-- Quantifier-free formula asserting that the nonzero support of registers `0 .. m - 1` equals `S`. -/
noncomputable def supportEqFormula (m d : Nat) (s : SymState (m * d + m))
    (S : Finset (Fin m)) : OrderedRingFormula (m * d + m) :=
  conjList ((List.finRange m).map fun i =>
    if i ∈ S then SymFrac.neFormula (s.data i.val) (SymFrac.zero _)
    else SymFrac.eqFormula (s.data i.val) (SymFrac.zero _))

/-- Halted-leaf quantifier-free formula for `NormalizedLPFeasibilityOutput`. -/
noncomputable def lpPostSym (m d : Nat) (s : SymState (m * d + m)) (tag : Nat) :
    OrderedRingFormula (m * d + m) :=
  if tag = 0 then
    conjList ((List.finRange m).map fun i =>
      SymFrac.leFormula
        (SymFrac.sumFin d fun j =>
          SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
        (SymFrac.var (lpRHSIdx i)))
  else if tag = 1 then
    let yNonneg := conjList ((List.finRange m).map fun i =>
      SymFrac.leFormula (SymFrac.zero _) (s.data i.val))
    let dualZero := conjList ((List.finRange d).map fun j =>
      SymFrac.eqFormula
        (SymFrac.sumFin m fun i =>
          SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val))
        (SymFrac.zero _))
    let byDot := SymFrac.sumFin m fun i =>
      SymFrac.mul (SymFrac.var (lpRHSIdx i)) (s.data i.val)
    let byNegOne := SymFrac.eqFormula byDot (SymFrac.ofRat _ (-1))
    let byLtZero := SymFrac.ltFormula byDot (SymFrac.zero _)
    let sparseRank := conjList ((Finset.univ : Finset (Finset (Fin m))).toList.map fun S =>
      .imp (supportEqFormula m d s S)
        (if S.card ≤ 1 then .tru else rankAtLeastFormula m d (S.card - 1)))
    conjList [yNonneg, dualZero, byLtZero, sparseRank, byNegOne]
  else
    .fls

private theorem holds_lpPostSym_tag0_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m d : Nat) (x : Fin (m * d + m) → R)
    (s : SymState (m * d + m)) (st : State R) (hm : SymState.Matches x s st) :
    (conjList ((List.finRange m).map fun i =>
      SymFrac.leFormula
        (SymFrac.sumFin d fun j =>
          SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
        (SymFrac.var (lpRHSIdx i)))).Holds R x ↔
      LPFeasible (decodeLPMatrix m d x) (decodeLPRHS m d x) (readVector st 0 d) := by
  let A := decodeLPMatrix m d x
  let b := decodeLPRHS m d x
  have hrow_eval : ∀ i : Fin m,
      (SymFrac.sumFin d fun j : Fin d =>
        SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val)).PosDen x ∧
      (SymFrac.sumFin d fun j : Fin d =>
        SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val)).eval x =
        (A *ᵥ readVector st 0 d) i := by
    intro i
    refine ⟨SymFrac.posDen_sumFin x d _ fun j =>
      SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen j.val), ?_⟩
    rw [SymFrac.eval_sumFin x d _ (fun j =>
      SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen j.val))]
    dsimp only [Matrix.mulVec, dotProduct, readVector, A, decodeLPMatrix]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SymFrac.eval_mul (SymFrac.posDen_var x _) (hm.posDen j.val),
      SymFrac.eval_var, ← hm.data_eq j.val, Matrix.of_apply, zero_add]
  rw [holds_conjList_iff]
  constructor
  · intro hall i
    have hφ := hall _ (List.mem_map_of_mem (List.mem_finRange i))
    rw [SymFrac.holds_leFormula_iff (hrow_eval i).1 (SymFrac.posDen_var x _),
      (hrow_eval i).2, SymFrac.eval_var] at hφ
    exact hφ
  · intro hfeas φ hmem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    rw [SymFrac.holds_leFormula_iff (hrow_eval i).1 (SymFrac.posDen_var x _),
      (hrow_eval i).2, SymFrac.eval_var]
    exact hfeas i

private theorem holds_lpPostSym_tag1_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m d : Nat) (x : Fin (m * d + m) → R)
    (s : SymState (m * d + m)) (st : State R) (hm : SymState.Matches x s st) :
    (let yNonneg := conjList ((List.finRange m).map fun i =>
      SymFrac.leFormula (SymFrac.zero _) (s.data i.val))
     let dualZero := conjList ((List.finRange d).map fun j =>
      SymFrac.eqFormula
        (SymFrac.sumFin m fun i =>
          SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val))
        (SymFrac.zero _))
     let byDot := SymFrac.sumFin m fun i =>
      SymFrac.mul (SymFrac.var (lpRHSIdx i)) (s.data i.val)
     let byNegOne := SymFrac.eqFormula byDot (SymFrac.ofRat _ (-1))
     let byLtZero := SymFrac.ltFormula byDot (SymFrac.zero _)
     let sparseRank := conjList ((Finset.univ : Finset (Finset (Fin m))).toList.map fun S =>
      .imp (supportEqFormula m d s S)
        (if S.card ≤ 1 then .tru else rankAtLeastFormula m d (S.card - 1)))
     conjList [yNonneg, dualZero, byLtZero, sparseRank, byNegOne]).Holds R x ↔
      (LPCertificate (decodeLPMatrix m d x) (decodeLPRHS m d x) (readVector st 0 m) ∧
        decodeLPRHS m d x ⬝ᵥ readVector st 0 m = -1) := by
  let A := decodeLPMatrix m d x
  let b := decodeLPRHS m d x
  let y := readVector st 0 m
  have hy_eq : ∀ i : Fin m, (s.data i.val).eval x = y i := fun i => by
    dsimp only [y, readVector]; rw [zero_add, hm.data_eq i.val]
  have h1_iff :
      (conjList ((List.finRange m).map fun i =>
        SymFrac.leFormula (SymFrac.zero _) (s.data i.val))).Holds R x ↔ 0 ≤ y := by
    rw [holds_conjList_iff]
    constructor
    · intro h i
      have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
      rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hm.posDen i.val),
        SymFrac.eval_zero, hy_eq i] at hi
      exact hi
    · intro h φ hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hm.posDen i.val),
        SymFrac.eval_zero, hy_eq i]
      exact h i
  have hcol_eval : ∀ j : Fin d,
      (SymFrac.sumFin m fun i : Fin m =>
        SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val)).PosDen x ∧
      (SymFrac.sumFin m fun i : Fin m =>
        SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val)).eval x =
        (A.transpose *ᵥ y) j := by
    intro j
    refine ⟨SymFrac.posDen_sumFin x m _ fun i =>
      SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val), ?_⟩
    rw [SymFrac.eval_sumFin x m _ (fun i =>
      SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val))]
    dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, decodeLPMatrix]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SymFrac.eval_mul (SymFrac.posDen_var x _) (hm.posDen i.val),
      SymFrac.eval_var, hy_eq i, Matrix.of_apply]
  have h2_iff :
      (conjList ((List.finRange d).map fun j =>
        SymFrac.eqFormula
          (SymFrac.sumFin m fun i =>
            SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val))
          (SymFrac.zero _))).Holds R x ↔ A.transpose *ᵥ y = 0 := by
    rw [holds_conjList_iff]
    constructor
    · intro h
      funext j
      have hj := h _ (List.mem_map_of_mem (List.mem_finRange j))
      rw [SymFrac.holds_eqFormula_iff (hcol_eval j).1 (SymFrac.posDen_zero x),
        (hcol_eval j).2, SymFrac.eval_zero] at hj
      exact hj
    · intro h φ hmem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      rw [SymFrac.holds_eqFormula_iff (hcol_eval j).1 (SymFrac.posDen_zero x),
        (hcol_eval j).2, SymFrac.eval_zero]
      exact congrFun h j
  let byDot := SymFrac.sumFin m fun i =>
    SymFrac.mul (SymFrac.var (lpRHSIdx i)) (s.data i.val)
  have hpd_by : byDot.PosDen x :=
    SymFrac.posDen_sumFin x m _ fun i =>
      SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val)
  have hev_by : byDot.eval x = b ⬝ᵥ y := by
    dsimp only [byDot, dotProduct, b, decodeLPRHS]
    rw [SymFrac.eval_sumFin x m _ (fun i =>
      SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SymFrac.eval_mul (SymFrac.posDen_var x _) (hm.posDen i.val),
      SymFrac.eval_var, hy_eq i]
  have h3_iff : (SymFrac.ltFormula byDot (SymFrac.zero _)).Holds R x ↔ b ⬝ᵥ y < 0 := by
    rw [SymFrac.holds_ltFormula_iff hpd_by (SymFrac.posDen_zero x), hev_by, SymFrac.eval_zero]
  have h5_iff : (SymFrac.eqFormula byDot (SymFrac.ofRat _ (-1))).Holds R x ↔ b ⬝ᵥ y = -1 := by
    rw [SymFrac.holds_eqFormula_iff hpd_by (SymFrac.posDen_ofRat x (-1)),
      hev_by, SymFrac.eval_ofRat]
    norm_cast
  have hsupp_iff : ∀ S : Finset (Fin m),
      (supportEqFormula m d s S).Holds R x ↔
        S = (Finset.univ.filter fun i : Fin m => y i ≠ 0) := by
    intro S
    dsimp only [supportEqFormula]
    rw [holds_conjList_iff]
    constructor
    · intro hS
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hS _ (List.mem_map_of_mem (List.mem_finRange i))
      by_cases him : i ∈ S
      · rw [ite_eq_left him, SymFrac.holds_neFormula_iff (hm.posDen i.val)
          (SymFrac.posDen_zero x), hy_eq i, SymFrac.eval_zero] at hi
        exact ⟨fun _ => hi, fun _ => him⟩
      · rw [ite_eq_right him, SymFrac.holds_eqFormula_iff (hm.posDen i.val)
          (SymFrac.posDen_zero x), hy_eq i, SymFrac.eval_zero] at hi
        exact ⟨fun h => (him h).elim, fun hne => (hne hi).elim⟩
    · intro hSeq φ hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      by_cases him : i ∈ S
      · rw [ite_eq_left him, SymFrac.holds_neFormula_iff (hm.posDen i.val)
          (SymFrac.posDen_zero x), hy_eq i, SymFrac.eval_zero]
        rw [hSeq] at him
        exact (Finset.mem_filter.mp him).2
      · rw [ite_eq_right him, SymFrac.holds_eqFormula_iff (hm.posDen i.val)
          (SymFrac.posDen_zero x), hy_eq i, SymFrac.eval_zero]
        by_contra hne
        apply him
        rw [hSeq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
  have h4_iff :
      (conjList ((Finset.univ : Finset (Finset (Fin m))).toList.map fun S =>
        .imp (supportEqFormula m d s S)
          (if S.card ≤ 1 then .tru else rankAtLeastFormula m d (S.card - 1)))).Holds R x ↔
      (Finset.univ.filter fun i : Fin m => y i ≠ 0).card ≤ A.rank + 1 := by
    rw [holds_conjList_iff]
    constructor
    · intro hall
      let S₀ := Finset.univ.filter fun i : Fin m => y i ≠ 0
      have hS₀ := hall _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ S₀)))
      dsimp only [OrderedRingFormula.Holds] at hS₀
      have hholds := hS₀ ((hsupp_iff S₀).mpr rfl)
      change S₀.card ≤ A.rank + 1
      by_cases hc1 : S₀.card ≤ 1
      · omega
      · rw [ite_eq_right hc1, holds_rankAtLeastFormula_iff] at hholds
        change S₀.card - 1 ≤ A.rank at hholds
        omega
    · intro hcard φ hmem
      obtain ⟨S, _, rfl⟩ := List.mem_map.mp hmem
      dsimp only [OrderedRingFormula.Holds]
      intro hS
      have hSeq := (hsupp_iff S).mp hS
      by_cases hc1 : S.card ≤ 1
      · rw [ite_eq_left hc1]; trivial
      · rw [ite_eq_right hc1, holds_rankAtLeastFormula_iff]
        rw [hSeq] at hc1 ⊢
        change (Finset.univ.filter fun i : Fin m => y i ≠ 0).card - 1 ≤ A.rank
        omega
  dsimp only [conjList, OrderedRingFormula.Holds, LPCertificate]
  rw [h1_iff, h2_iff, h3_iff, h4_iff, h5_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, _⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩,
    fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5, trivial⟩⟩

theorem holds_lpPostSym_iff {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m d : Nat) (x : Fin (m * d + m) → R)
    (s : SymState (m * d + m)) (tag : Nat) (st : State R)
    (hout : s.output = some tag) (hm : SymState.Matches x s st) :
    (lpPostSym m d s tag).Holds R x ↔
      NormalizedLPFeasibilityOutput (decodeLPMatrix m d x) (decodeLPRHS m d x) st := by
  have hst_out : st.output = some tag := hm.output_eq.trans hout
  by_cases htag0 : tag = 0
  · subst htag0
    dsimp only [lpPostSym, NormalizedLPFeasibilityOutput]
    rw [ite_eq_left rfl, holds_lpPostSym_tag0_iff m d x s st hm]
    simp [hst_out]
  · by_cases htag1 : tag = 1
    · subst htag1
      dsimp only [lpPostSym, NormalizedLPFeasibilityOutput]
      rw [ite_eq_right htag0, ite_eq_left rfl, holds_lpPostSym_tag1_iff m d x s st hm]
      simp [hst_out]
    · dsimp only [lpPostSym, NormalizedLPFeasibilityOutput]
      rw [ite_eq_right htag0, ite_eq_right htag1]
      dsimp only [OrderedRingFormula.Holds]
      simp [hst_out, htag0, htag1]

/-- **Program-Preserving Real-to-Ordered-Field Transfer for LP Feasibility (`lp.tex` §2.4)**:
Any uniform `OrderedFieldRAM.Program` `p` that solves normalized linear feasibility over `ℝ` in at
most `B` steps solves normalized linear feasibility over *every* ordered field `K : Type` in at
most `B` steps. -/
theorem orderedFieldLPFeasibility_of_real_program
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (m d B : Nat)
    (hReal : ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
      ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
        Trace p (start [m, d] (lpInput A b)) k t ∧
        k ≤ B ∧
        NormalizedLPFeasibilityOutput A b (t (Fin.last k)))
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace p (start [m, d] (lpInput A b)) k t ∧
      k ≤ B ∧
      NormalizedLPFeasibilityOutput A b (t (Fin.last k)) := by
  obtain ⟨R, _, _, _, _, f, hf⟩ := exists_realClosed_ordered_extension K
  have hRC :
      ∀ x : Fin (m * d + m) → R, True →
        ∃ (k : Nat) (tr : Fin (k + 1) → State R),
          Trace p (start [m, d] (List.ofFn x)) k tr ∧ k ≤ B ∧
          NormalizedLPFeasibilityOutput (decodeLPMatrix m d x) (decodeLPRHS m d x)
            (tr (Fin.last k)) := by
    rw [orderedFieldRAM_semantic_transfer_real_to_realClosed R p [m, d] (m * d + m) B
      .tru (lpPostSym m d)
      (fun _ => True) (fun _ => True)
      (fun x st => NormalizedLPFeasibilityOutput (decodeLPMatrix m d x) (decodeLPRHS m d x) st)
      (fun x st => NormalizedLPFeasibilityOutput (decodeLPMatrix m d x) (decodeLPRHS m d x) st)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ _ h => by rcases h with ⟨ho, _⟩ | ⟨ho, _⟩ <;> simp [ho])
      (fun _ _ h => by rcases h with ⟨ho, _⟩ | ⟨ho, _⟩ <;> simp [ho])
      (holds_lpPostSym_iff m d)
      (holds_lpPostSym_iff m d)]
    intro x _
    obtain ⟨k, tr, htr, hkB, hout⟩ := hReal (decodeLPMatrix m d x) (decodeLPRHS m d x)
    rw [lpInput_decode] at htr
    exact ⟨k, tr, htr, hkB, hout⟩
  let xR : Fin (m * d + m) → R := encodeLPVec (A.map f) (f ∘ b)
  obtain ⟨k, u, hu, hkB, houtR⟩ := hRC xR trivial
  rw [ofFn_encodeLPVec] at hu
  rw [decodeLPMatrix_encodeLPVec, decodeLPRHS_encodeLPVec] at houtR
  obtain ⟨t, ht, houtK⟩ := orderedFieldLP_descent_of_extension f hf p A b hu houtR
  exact ⟨k, t, ht, hkB, houtK⟩

/-- **Exact Equivalence of Real and Ordered-Field Strongly Polynomial LP Feasibility**:
`StronglyPolynomialOrderedFieldLPFeasibility` holds if and only if
`StronglyPolynomialRealLPFeasibility` holds (witnessed by the exact same `Program` and `(c, e)`). -/
theorem stronglyPolynomialOrderedFieldLPFeasibility_iff_real :
    StronglyPolynomialOrderedFieldLPFeasibility ↔ StronglyPolynomialRealLPFeasibility := by
  refine ⟨stronglyPolynomialRealLPFeasibility_of_orderedField, ?_⟩
  rintro ⟨p, c, e, hReal⟩
  refine ⟨p, c, e, fun K _ _ _ m d hm hd A b => ?_⟩
  exact orderedFieldLPFeasibility_of_real_program K p m d (polyBound c e (m + d))
    (hReal m d hm hd) A b

/-- **Single-Program LP Feasibility Synthesis from `ℝ`-Correctness + `ℚ` Bit Bounds**:
Any single `Program` `p` that solves normalized linear feasibility over `ℝ` in
`≤ polyBound c e (m + d)` steps and satisfies `scalarBound` along its halting traces over `ℚ`
automatically satisfies `UniformSingleProgramLPFeasibility`. -/
theorem uniformSingleProgramLPFeasibility_of_real_and_rationalBits
    (p : Program) (c e bC bE : Nat)
    (hReal : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace p (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          NormalizedLPFeasibilityOutput A b (t (Fin.last k)))
    (hRatBits : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (k : Nat) (t : Fin (k + 1) → State ℚ),
        Trace p (start [m, d] (lpInput A b)) k t →
        k ≤ polyBound c e (m + d) →
        NormalizedLPFeasibilityOutput A b (t (Fin.last k)) →
        ∀ i, scalarBound (polyBound bC bE (totalBits (lpInput A b))) (t i)) :
    UniformSingleProgramLPFeasibility := by
  have hOrd :
      ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
        ∀ (m d : Nat), 0 < m → 0 < d →
          ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K),
            ∃ (k : Nat) (t : Fin (k + 1) → State K),
              Trace p (start [m, d] (lpInput A b)) k t ∧
              k ≤ polyBound c e (m + d) ∧
              NormalizedLPFeasibilityOutput A b (t (Fin.last k)) :=
    fun K _ _ _ m d hm hd A b =>
      orderedFieldLPFeasibility_of_real_program K p m d (polyBound c e (m + d))
        (hReal m d hm hd) A b
  refine ⟨p, c, e, bC, bE, hOrd, fun m d hm hd A b => ?_⟩
  obtain ⟨k, t, ht, hkB, hout⟩ := hOrd ℚ m d hm hd A b
  have hbits := hRatBits m d hm hd A b k t ht hkB hout
  have hout' : LPFeasibilityOutput A b (t (Fin.last k)) := by
    rcases hout with h0 | ⟨h1, hcert, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, hcert⟩
  exact ⟨k, t, ht, hkB, hbits, hout'⟩

end LPFeasibilityTransfer

/-! ## Section 3: First-Order Encoding and Transfer for Monotone LCP & Sign Oracle (`Theorem 6.1`) -/

section MonotoneLCPTransfer

universe u

/-- First-order universal formula asserting `IsMonotoneMatrix (decodeLPMatrix N N x)`. -/
noncomputable def isMonotoneMatrixFormula (N : Nat) : OrderedRingFormula (N * N + N) :=
  iterAll N
    (SymFrac.leFormula (SymFrac.zero _)
      (SymFrac.sumFin N fun i =>
        SymFrac.mul (SymFrac.var (liftInner i))
          (SymFrac.sumFin N fun j =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j)))))

theorem holds_isMonotoneMatrixFormula_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (N : Nat) (x : Fin (N * N + N) → R) :
    (isMonotoneMatrixFormula N).Holds R x ↔ IsMonotoneMatrix (decodeLPMatrix N N x) := by
  dsimp only [isMonotoneMatrixFormula, IsMonotoneMatrix]
  rw [holds_iterAll_iff]
  refine forall_congr' fun z => ?_
  let env := pushEnv x z
  have hpd_inner : ∀ i : Fin N,
      (SymFrac.sumFin N fun j : Fin N =>
        SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
          (SymFrac.var (liftInner j))).PosDen env :=
    fun i => SymFrac.posDen_sumFin env N _ fun j =>
      SymFrac.posDen_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _)
  have hpd_outer :
      (SymFrac.sumFin N fun i : Fin N =>
        SymFrac.mul (SymFrac.var (liftInner i))
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j)))).PosDen env :=
    SymFrac.posDen_sumFin env N _ fun i =>
      SymFrac.posDen_mul (SymFrac.posDen_var env _) (hpd_inner i)
  rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) hpd_outer, SymFrac.eval_zero,
    SymFrac.eval_sumFin env N _ (fun i =>
      SymFrac.posDen_mul (SymFrac.posDen_var env _) (hpd_inner i))]
  suffices
      (∑ i : Fin N,
        (SymFrac.mul (SymFrac.var (liftInner i))
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j)))).eval env) =
      z ⬝ᵥ (decodeLPMatrix N N x *ᵥ z) by
    rw [this]
  dsimp only [dotProduct, Matrix.mulVec, decodeLPMatrix]
  have henv_in : ∀ i : Fin N, env (liftInner i) = z i := pushEnv_liftInner x z
  have henv_out : ∀ idx : Fin (N * N + N), env (liftOuter N idx) = x idx :=
    pushEnv_liftOuter x z
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SymFrac.eval_mul (SymFrac.posDen_var env _) (hpd_inner i), SymFrac.eval_var,
    henv_in,
    SymFrac.eval_sumFin env N _ (fun j =>
      SymFrac.posDen_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SymFrac.eval_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _),
    SymFrac.eval_var, SymFrac.eval_var, henv_out, henv_in, Matrix.of_apply]

/-- Quantifier-free formula asserting `∃ i : Fin N, decodeLPRHS N N x i < 0`. -/
noncomputable def existsNegRHSFormula (N : Nat) : OrderedRingFormula (N * N + N) :=
  disjList ((List.finRange N).map fun i =>
    SymFrac.ltFormula (SymFrac.var (lpRHSIdx i)) (SymFrac.zero _))

theorem holds_existsNegRHSFormula_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (N : Nat) (x : Fin (N * N + N) → R) :
    (existsNegRHSFormula N).Holds R x ↔ ∃ i : Fin N, decodeLPRHS N N x i < 0 := by
  dsimp only [existsNegRHSFormula]
  rw [holds_disjList_iff]
  constructor
  · rintro ⟨φ, hmem, hφ⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    rw [SymFrac.holds_ltFormula_iff (SymFrac.posDen_var x _) (SymFrac.posDen_zero x),
      SymFrac.eval_var, SymFrac.eval_zero] at hφ
    exact ⟨i, hφ⟩
  · rintro ⟨i, hi⟩
    refine ⟨_, List.mem_map_of_mem (List.mem_finRange i), ?_⟩
    rw [SymFrac.holds_ltFormula_iff (SymFrac.posDen_var x _) (SymFrac.posDen_zero x),
      SymFrac.eval_var, SymFrac.eval_zero]
    exact hi

/-- Existential formula asserting `∃ z₁ : Fin N → R, MonotoneLCPLinearFeasible M q z₁`. -/
noncomputable def lcpLinearFeasibleFormula (N : Nat) : OrderedRingFormula (N * N + N) :=
  iterEx N
    (.and
      (conjList ((List.finRange N).map fun i =>
        SymFrac.leFormula (SymFrac.zero _) (SymFrac.var (liftInner i))))
      (conjList ((List.finRange N).map fun i =>
        SymFrac.leFormula (SymFrac.zero _)
          (SymFrac.add
            (SymFrac.sumFin N fun j =>
              SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
                (SymFrac.var (liftInner j)))
            (SymFrac.var (liftOuter N (lpRHSIdx i)))))))

theorem holds_lcpLinearFeasibleFormula_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (N : Nat) (x : Fin (N * N + N) → R) :
    (lcpLinearFeasibleFormula N).Holds R x ↔
      ∃ z₁ : Fin N → R,
        MonotoneLCPLinearFeasible (decodeLPMatrix N N x) (decodeLPRHS N N x) z₁ := by
  dsimp only [lcpLinearFeasibleFormula, MonotoneLCPLinearFeasible]
  rw [holds_iterEx_iff]
  refine exists_congr fun z₁ => ?_
  let env := pushEnv x z₁
  have henv_in : ∀ i : Fin N, env (liftInner i) = z₁ i := pushEnv_liftInner x z₁
  have henv_out : ∀ idx : Fin (N * N + N), env (liftOuter N idx) = x idx :=
    pushEnv_liftOuter x z₁
  dsimp only [OrderedRingFormula.Holds]
  rw [holds_conjList_iff, holds_conjList_iff]
  apply and_congr
  · constructor
    · intro h i
      have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
      rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (SymFrac.posDen_var env _),
        SymFrac.eval_zero, SymFrac.eval_var, henv_in] at hi
      exact hi
    · intro h φ hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (SymFrac.posDen_var env _),
        SymFrac.eval_zero, SymFrac.eval_var, henv_in]
      exact h i
  · have hw_eval : ∀ i : Fin N,
        (SymFrac.add
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j)))
          (SymFrac.var (liftOuter N (lpRHSIdx i)))).PosDen env ∧
        (SymFrac.add
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j)))
          (SymFrac.var (liftOuter N (lpRHSIdx i)))).eval env =
          (decodeLPMatrix N N x *ᵥ z₁ + decodeLPRHS N N x) i := by
      intro i
      have hpd_s :
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j))).PosDen env :=
        SymFrac.posDen_sumFin env N _ fun j =>
          SymFrac.posDen_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _)
      refine ⟨SymFrac.posDen_add hpd_s (SymFrac.posDen_var env _), ?_⟩
      rw [SymFrac.eval_add hpd_s (SymFrac.posDen_var env _),
        SymFrac.eval_sumFin env N _ (fun j =>
          SymFrac.posDen_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _)),
        SymFrac.eval_var, henv_out]
      dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, decodeLPMatrix, decodeLPRHS]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SymFrac.eval_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _),
        SymFrac.eval_var, SymFrac.eval_var, henv_out, henv_in, Matrix.of_apply]
    constructor
    · intro h i
      have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
      rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (hw_eval i).1,
        SymFrac.eval_zero, (hw_eval i).2] at hi
      exact hi
    · intro h φ hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (hw_eval i).1,
        SymFrac.eval_zero, (hw_eval i).2]
      exact h i

/-- Halted-leaf existential formula for `MonotoneLCPSignOracleOutput`. -/
noncomputable def lcpSignPostSym (N : Nat) (s : SymState (N * N + N)) (tag : Nat) :
    OrderedRingFormula (N * N + N) :=
  if tag = 0 then
    let zVar (i : Fin N) : SymFrac ((N * N + N) + N) := SymFrac.var (liftInner i)
    let xReg (i : Fin N) : SymFrac ((N * N + N) + N) := (s.data i.val).rename (liftOuter N)
    let wExpr (i : Fin N) : SymFrac ((N * N + N) + N) :=
      SymFrac.add
        (SymFrac.sumFin N fun j =>
          SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j))) (zVar j))
        (SymFrac.var (liftOuter N (lpRHSIdx i)))
    let zNonneg := conjList ((List.finRange N).map fun i =>
      SymFrac.leFormula (SymFrac.zero _) (zVar i))
    let wNonneg := conjList ((List.finRange N).map fun i =>
      SymFrac.leFormula (SymFrac.zero _) (wExpr i))
    let zwZero := SymFrac.eqFormula
      (SymFrac.sumFin N fun i => SymFrac.mul (zVar i) (wExpr i))
      (SymFrac.zero _)
    let posSep := conjList ((List.finRange N).map fun i =>
      .imp (SymFrac.ltFormula (SymFrac.zero _) (zVar i))
        (SymFrac.leFormula (SymFrac.zero _) (xReg i)))
    let negSep := conjList ((List.finRange N).map fun i =>
      .imp (SymFrac.ltFormula (SymFrac.zero _) (wExpr i))
        (SymFrac.ltFormula (xReg i) (SymFrac.zero _)))
    iterEx N (conjList [zNonneg, wNonneg, zwZero, posSep, negSep])
  else
    .fls

theorem holds_lcpSignPostSym_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (N : Nat) (x : Fin (N * N + N) → R)
    (s : SymState (N * N + N)) (tag : Nat) (st : State R)
    (hout : s.output = some tag) (hm : SymState.Matches x s st) :
    (lcpSignPostSym N s tag).Holds R x ↔
      MonotoneLCPSignOracleOutput (decodeLPMatrix N N x) (decodeLPRHS N N x) st := by
  have hst_out : st.output = some tag := hm.output_eq.trans hout
  let M := decodeLPMatrix N N x
  let q := decodeLPRHS N N x
  by_cases htag0 : tag = 0
  · subst htag0
    dsimp only [lcpSignPostSym, MonotoneLCPSignOracleOutput, MonotoneLCPSolution]
    rw [ite_eq_left rfl, holds_iterEx_iff]
    simp only [hst_out, true_and]
    refine exists_congr fun z₀ => ?_
    let env := pushEnv x z₀
    have henv_in : ∀ i : Fin N, env (liftInner i) = z₀ i := pushEnv_liftInner x z₀
    have henv_out : ∀ idx : Fin (N * N + N), env (liftOuter N idx) = x idx :=
      pushEnv_liftOuter x z₀
    rw [holds_conjList_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hx_comp : env ∘ liftOuter N = x := funext henv_out
    have hxReg : ∀ i : Fin N,
        ((s.data i.val).rename (liftOuter N)).PosDen env ∧
        ((s.data i.val).rename (liftOuter N)).eval env = readVector st 0 N i := by
      intro i
      refine ⟨SymFrac.posDen_rename (liftOuter N) env (s.data i.val)
        (by rw [hx_comp]; exact hm.posDen i.val), ?_⟩
      rw [SymFrac.eval_rename, hx_comp, ← hm.data_eq i.val]
      simp [readVector]
    have hwExpr : ∀ i : Fin N,
        (SymFrac.add
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j)))
          (SymFrac.var (liftOuter N (lpRHSIdx i)))).PosDen env ∧
        (SymFrac.add
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j)))
          (SymFrac.var (liftOuter N (lpRHSIdx i)))).eval env =
          (M *ᵥ z₀ + q) i := by
      intro i
      have hpd_s :
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
              (SymFrac.var (liftInner j))).PosDen env :=
        SymFrac.posDen_sumFin env N _ fun j =>
          SymFrac.posDen_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _)
      refine ⟨SymFrac.posDen_add hpd_s (SymFrac.posDen_var env _), ?_⟩
      rw [SymFrac.eval_add hpd_s (SymFrac.posDen_var env _),
        SymFrac.eval_sumFin env N _ (fun j =>
          SymFrac.posDen_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _)),
        SymFrac.eval_var, henv_out]
      dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, M, q, decodeLPMatrix, decodeLPRHS]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SymFrac.eval_mul (SymFrac.posDen_var env _) (SymFrac.posDen_var env _),
        SymFrac.eval_var, SymFrac.eval_var, henv_out, henv_in, Matrix.of_apply]
    have h1 :
        (conjList ((List.finRange N).map fun i =>
          SymFrac.leFormula (SymFrac.zero _) (SymFrac.var (liftInner i)))).Holds R env ↔
          0 ≤ z₀ := by
      rw [holds_conjList_iff]
      constructor
      · intro h i
        have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (SymFrac.posDen_var env _),
          SymFrac.eval_zero, SymFrac.eval_var, henv_in] at hi
        exact hi
      · intro h φ hmem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (SymFrac.posDen_var env _),
          SymFrac.eval_zero, SymFrac.eval_var, henv_in]
        exact h i
    have h2 :
        (conjList ((List.finRange N).map fun i =>
          SymFrac.leFormula (SymFrac.zero _)
            (SymFrac.add
              (SymFrac.sumFin N fun j =>
                SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
                  (SymFrac.var (liftInner j)))
              (SymFrac.var (liftOuter N (lpRHSIdx i)))))).Holds R env ↔
          0 ≤ M *ᵥ z₀ + q := by
      rw [holds_conjList_iff]
      constructor
      · intro h i
        have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (hwExpr i).1,
          SymFrac.eval_zero, (hwExpr i).2] at hi
        exact hi
      · intro h φ hmem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (hwExpr i).1,
          SymFrac.eval_zero, (hwExpr i).2]
        exact h i
    have hpd_zw :
        (SymFrac.sumFin N fun i : Fin N =>
          SymFrac.mul (SymFrac.var (liftInner i))
            (SymFrac.add
              (SymFrac.sumFin N fun j =>
                SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
                  (SymFrac.var (liftInner j)))
              (SymFrac.var (liftOuter N (lpRHSIdx i))))).PosDen env :=
      SymFrac.posDen_sumFin env N _ fun i =>
        SymFrac.posDen_mul (SymFrac.posDen_var env _) (hwExpr i).1
    have h3 :
        (SymFrac.eqFormula
          (SymFrac.sumFin N fun i =>
            SymFrac.mul (SymFrac.var (liftInner i))
              (SymFrac.add
                (SymFrac.sumFin N fun j =>
                  SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
                    (SymFrac.var (liftInner j)))
                (SymFrac.var (liftOuter N (lpRHSIdx i)))))
          (SymFrac.zero _)).Holds R env ↔
          z₀ ⬝ᵥ (M *ᵥ z₀ + q) = 0 := by
      rw [SymFrac.holds_eqFormula_iff hpd_zw (SymFrac.posDen_zero env),
        SymFrac.eval_sumFin env N _ (fun i =>
          SymFrac.posDen_mul (SymFrac.posDen_var env _) (hwExpr i).1),
        SymFrac.eval_zero]
      suffices
          (∑ i : Fin N,
            (SymFrac.mul (SymFrac.var (liftInner i))
              (SymFrac.add
                (SymFrac.sumFin N fun j =>
                  SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
                    (SymFrac.var (liftInner j)))
                (SymFrac.var (liftOuter N (lpRHSIdx i))))).eval env) =
          z₀ ⬝ᵥ (M *ᵥ z₀ + q) by
        rw [this]
      dsimp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SymFrac.eval_mul (SymFrac.posDen_var env _) (hwExpr i).1,
        SymFrac.eval_var, henv_in, (hwExpr i).2]
    have h4 :
        (conjList ((List.finRange N).map fun i =>
          .imp (SymFrac.ltFormula (SymFrac.zero _) (SymFrac.var (liftInner i)))
            (SymFrac.leFormula (SymFrac.zero _)
              ((s.data i.val).rename (liftOuter N))))).Holds R env ↔
          ∀ i : Fin N, 0 < z₀ i → 0 ≤ readVector st 0 N i := by
      rw [holds_conjList_iff]
      constructor
      · intro h i hzi
        have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
        dsimp only [OrderedRingFormula.Holds] at hi
        rw [SymFrac.holds_ltFormula_iff (SymFrac.posDen_zero env) (SymFrac.posDen_var env _),
          SymFrac.eval_zero, SymFrac.eval_var, henv_in,
          SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (hxReg i).1,
          SymFrac.eval_zero, (hxReg i).2] at hi
        exact hi hzi
      · intro h φ hmem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        dsimp only [OrderedRingFormula.Holds]
        rw [SymFrac.holds_ltFormula_iff (SymFrac.posDen_zero env) (SymFrac.posDen_var env _),
          SymFrac.eval_zero, SymFrac.eval_var, henv_in,
          SymFrac.holds_leFormula_iff (SymFrac.posDen_zero env) (hxReg i).1,
          SymFrac.eval_zero, (hxReg i).2]
        exact h i
    have h5 :
        (conjList ((List.finRange N).map fun i =>
          .imp
            (SymFrac.ltFormula (SymFrac.zero _)
              (SymFrac.add
                (SymFrac.sumFin N fun j =>
                  SymFrac.mul (SymFrac.var (liftOuter N (lpMatIdx i j)))
                    (SymFrac.var (liftInner j)))
                (SymFrac.var (liftOuter N (lpRHSIdx i)))))
            (SymFrac.ltFormula
              ((s.data i.val).rename (liftOuter N))
              (SymFrac.zero _)))).Holds R env ↔
          ∀ i : Fin N, 0 < (M *ᵥ z₀ + q) i → readVector st 0 N i < 0 := by
      rw [holds_conjList_iff]
      constructor
      · intro h i hwi
        have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
        dsimp only [OrderedRingFormula.Holds] at hi
        rw [SymFrac.holds_ltFormula_iff (SymFrac.posDen_zero env) (hwExpr i).1,
          SymFrac.eval_zero, (hwExpr i).2,
          SymFrac.holds_ltFormula_iff (hxReg i).1 (SymFrac.posDen_zero env),
          (hxReg i).2, SymFrac.eval_zero] at hi
        exact hi hwi
      · intro h φ hmem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        dsimp only [OrderedRingFormula.Holds]
        rw [SymFrac.holds_ltFormula_iff (SymFrac.posDen_zero env) (hwExpr i).1,
          SymFrac.eval_zero, (hwExpr i).2,
          SymFrac.holds_ltFormula_iff (hxReg i).1 (SymFrac.posDen_zero env),
          (hxReg i).2, SymFrac.eval_zero]
        exact h i
    rw [h1, h2, h3, h4, h5]
    tauto
  · dsimp only [lcpSignPostSym, MonotoneLCPSignOracleOutput]
    rw [ite_eq_right htag0]
    dsimp only [OrderedRingFormula.Holds]
    simp [hst_out, htag0]

/-- **Program-Preserving Real-to-Ordered-Field Transfer for Monotone LCP Sign Separation
(`quadratic.tex` §6.2–§6.3)**:
Any uniform `Program` `pSign` producing a sign-separating price vector over `ℝ` in at most `B`
steps produces a sign-separating price vector over *every* ordered field `K : Type` in at most `B`
steps. -/
theorem orderedFieldMonotoneLCPSignOracle_of_real_program
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (pSign : Program) (N B : Nat)
    (hReal : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ),
      IsMonotoneMatrix M →
      (∃ i : Fin N, q i < 0) →
      (∃ z₁ : Fin N → ℝ, MonotoneLCPLinearFeasible M q z₁) →
      ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
        Trace pSign (start [N] (lcpInput M q)) k t ∧
        k ≤ B ∧
        MonotoneLCPSignOracleOutput M q (t (Fin.last k)))
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (hM : IsMonotoneMatrix M)
    (hqneg : ∃ i : Fin N, q i < 0)
    (hfeas : ∃ z₁ : Fin N → K, MonotoneLCPLinearFeasible M q z₁) :
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace pSign (start [N] (lcpInput M q)) k t ∧
      k ≤ B ∧
      MonotoneLCPSignOracleOutput M q (t (Fin.last k)) := by
  obtain ⟨R, _, _, _, _, f, hf⟩ := exists_realClosed_ordered_extension K
  let Pre : OrderedRingFormula (N * N + N) :=
    .and (isMonotoneMatrixFormula N)
      (.and (existsNegRHSFormula N) (lcpLinearFeasibleFormula N))
  have hRC :
      ∀ x : Fin (N * N + N) → R,
        (IsMonotoneMatrix (decodeLPMatrix N N x) ∧
          (∃ i : Fin N, decodeLPRHS N N x i < 0) ∧
          (∃ z₁ : Fin N → R,
            MonotoneLCPLinearFeasible (decodeLPMatrix N N x) (decodeLPRHS N N x) z₁)) →
        ∃ (k : Nat) (tr : Fin (k + 1) → State R),
          Trace pSign (start [N] (List.ofFn x)) k tr ∧ k ≤ B ∧
          MonotoneLCPSignOracleOutput (decodeLPMatrix N N x) (decodeLPRHS N N x)
            (tr (Fin.last k)) := by
    rw [orderedFieldRAM_semantic_transfer_real_to_realClosed R pSign [N] (N * N + N) B
      Pre (lcpSignPostSym N)
      (fun x => IsMonotoneMatrix (decodeLPMatrix N N x) ∧
        (∃ i : Fin N, decodeLPRHS N N x i < 0) ∧
        (∃ z₁ : Fin N → R,
          MonotoneLCPLinearFeasible (decodeLPMatrix N N x) (decodeLPRHS N N x) z₁))
      (fun x => IsMonotoneMatrix (decodeLPMatrix N N x) ∧
        (∃ i : Fin N, decodeLPRHS N N x i < 0) ∧
        (∃ z₁ : Fin N → ℝ,
          MonotoneLCPLinearFeasible (decodeLPMatrix N N x) (decodeLPRHS N N x) z₁))
      (fun x st => MonotoneLCPSignOracleOutput (decodeLPMatrix N N x) (decodeLPRHS N N x) st)
      (fun x st => MonotoneLCPSignOracleOutput (decodeLPMatrix N N x) (decodeLPRHS N N x) st)
      (fun x => by
        dsimp only [Pre, OrderedRingFormula.Holds]
        rw [holds_isMonotoneMatrixFormula_iff, holds_existsNegRHSFormula_iff,
          holds_lcpLinearFeasibleFormula_iff])
      (fun x => by
        dsimp only [Pre, OrderedRingFormula.Holds]
        rw [holds_isMonotoneMatrixFormula_iff, holds_existsNegRHSFormula_iff,
          holds_lcpLinearFeasibleFormula_iff])
      (fun _ _ h => by simp [h.1])
      (fun _ _ h => by simp [h.1])
      (holds_lcpSignPostSym_iff N)
      (holds_lcpSignPostSym_iff N)]
    rintro x ⟨hMx, hqx, hfx⟩
    obtain ⟨k, tr, htr, hkB, hout⟩ :=
      hReal (decodeLPMatrix N N x) (decodeLPRHS N N x) hMx hqx hfx
    rw [lcpInput_eq_lpInput, lpInput_decode] at htr
    exact ⟨k, tr, htr, hkB, hout⟩
  refine orderedFieldMonotoneLCPSignOracle_descent_of_extension f hf pSign hM q hqneg hfeas ?_
  intro hMR hqR hfeasR
  let xR : Fin (N * N + N) → R := encodeLPVec (M.map f) (f ∘ q)
  obtain ⟨k, u, hu, hkB, houtR⟩ := hRC xR ⟨by simpa [xR] using hMR,
    by simpa [xR] using hqR, by simpa [xR] using hfeasR⟩
  rw [ofFn_encodeLPVec, ← lcpInput_eq_lpInput] at hu
  rw [decodeLPMatrix_encodeLPVec, decodeLPRHS_encodeLPVec] at houtR
  exact ⟨k, u, hu, hkB, houtR⟩

/-- **Exact Equivalence of Real and Ordered-Field Strongly Polynomial Monotone LCP Sign Oracles**:
`StronglyPolynomialOrderedFieldMonotoneLCPSignOracle` holds if and only if
`StronglyPolynomialRealMonotoneLCPSignOracle` holds (witnessed by the exact same `pSign, c, e`). -/
theorem stronglyPolynomialOrderedFieldMonotoneLCPSignOracle_iff_real :
    StronglyPolynomialOrderedFieldMonotoneLCPSignOracle ↔
      StronglyPolynomialRealMonotoneLCPSignOracle := by
  constructor
  · rintro ⟨pSign, c, e, hOrd⟩
    exact ⟨pSign, c, e, hOrd ℝ⟩
  · rintro ⟨pSign, c, e, hReal⟩
    refine ⟨pSign, c, e, fun K _ _ _ N hN M q hM hq hfeas => ?_⟩
    exact orderedFieldMonotoneLCPSignOracle_of_real_program K pSign N (polyBound c e N)
      (hReal N hN) M q hM hq hfeas

/-- **Single-Program Monotone LCP Sign Oracle Synthesis from `ℝ`-Correctness + `ℚ` Bit Bounds**:
Any single `Program` `pSign` that solves Monotone LCP sign separation over `ℝ` in
`≤ polyBound c e N` steps and satisfies `scalarBound` along its halting traces over `ℚ`
automatically satisfies `UniformSingleProgramMonotoneLCPSignOracle`. -/
theorem uniformSingleProgramMonotoneLCPSignOracle_of_real_and_rationalBits
    (pSign : Program) (c e bC bE : Nat)
    (hReal : ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ),
        IsMonotoneMatrix M →
        (∃ i : Fin N, q i < 0) →
        (∃ z₁ : Fin N → ℝ, MonotoneLCPLinearFeasible M q z₁) →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace pSign (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          MonotoneLCPSignOracleOutput M q (t (Fin.last k)))
    (hRatBits : ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
        IsMonotoneMatrix M →
        (∃ i : Fin N, q i < 0) →
        (∃ z₁ : Fin N → ℚ, MonotoneLCPLinearFeasible M q z₁) →
        ∀ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pSign (start [N] (lcpInput M q)) k t →
          k ≤ polyBound c e N →
          MonotoneLCPSignOracleOutput M q (t (Fin.last k)) →
          ∀ i, scalarBound (polyBound bC bE (totalBits (lcpInput M q))) (t i)) :
    UniformSingleProgramMonotoneLCPSignOracle := by
  have hOrd : OrderedFieldMonotoneLCPSignOracleSolver pSign c e :=
    fun K _ _ _ N hN M q hM hq hfeas =>
      orderedFieldMonotoneLCPSignOracle_of_real_program K pSign N (polyBound c e N)
        (hReal N hN) M q hM hq hfeas
  refine ⟨pSign, c, e, bC, bE, hOrd, fun N hN M q hM hq hfeas => ?_⟩
  obtain ⟨k, t, ht, hkB, hout⟩ := hOrd ℚ N hN M q hM hq hfeas
  exact ⟨k, t, ht, hkB, hRatBits N hN M q hM hq hfeas k t ht hkB hout, hout⟩

/-- Halted-leaf quantifier-free formula for direct `MonotoneLCPOutput`. -/
noncomputable def lcpPostSym (N : Nat) (s : SymState (N * N + N)) (tag : Nat) :
    OrderedRingFormula (N * N + N) :=
  if tag = 0 then
    let wExpr (i : Fin N) : SymFrac (N * N + N) :=
      SymFrac.add
        (SymFrac.sumFin N fun j =>
          SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
        (SymFrac.var (lpRHSIdx i))
    let zNonneg := conjList ((List.finRange N).map fun i =>
      SymFrac.leFormula (SymFrac.zero _) (s.data i.val))
    let wNonneg := conjList ((List.finRange N).map fun i =>
      SymFrac.leFormula (SymFrac.zero _) (wExpr i))
    let zwZero := SymFrac.eqFormula
      (SymFrac.sumFin N fun i => SymFrac.mul (s.data i.val) (wExpr i))
      (SymFrac.zero _)
    conjList [zNonneg, wNonneg, zwZero]
  else if tag = 1 then
    let uNonneg := conjList ((List.finRange N).map fun i =>
      SymFrac.leFormula (SymFrac.zero _) (s.data i.val))
    let mtuNonpos := conjList ((List.finRange N).map fun j =>
      SymFrac.leFormula
        (SymFrac.sumFin N fun i =>
          SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val))
        (SymFrac.zero _))
    let quNeg := SymFrac.ltFormula
      (SymFrac.sumFin N fun i =>
        SymFrac.mul (SymFrac.var (lpRHSIdx i)) (s.data i.val))
      (SymFrac.zero _)
    conjList [uNonneg, mtuNonpos, quNeg]
  else
    .fls

theorem holds_lcpPostSym_iff
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (N : Nat) (x : Fin (N * N + N) → R)
    (s : SymState (N * N + N)) (tag : Nat) (st : State R)
    (hout : s.output = some tag) (hm : SymState.Matches x s st) :
    (lcpPostSym N s tag).Holds R x ↔
      MonotoneLCPOutput (decodeLPMatrix N N x) (decodeLPRHS N N x) st := by
  have hst_out : st.output = some tag := hm.output_eq.trans hout
  let M := decodeLPMatrix N N x
  let q := decodeLPRHS N N x
  let z := readVector st 0 N
  have hz_eq : ∀ i : Fin N, (s.data i.val).eval x = z i := fun i => by
    dsimp only [z, readVector]; rw [zero_add, hm.data_eq i.val]
  by_cases htag0 : tag = 0
  · subst htag0
    dsimp only [lcpPostSym, MonotoneLCPOutput]
    rw [ite_eq_left rfl, holds_conjList_iff]
    have hrhs_iff :
        ((st.output = some 0 ∧ MonotoneLCPSolution M q z) ∨
          (st.output = some 1 ∧ MonotoneLCPCertificate M q z)) ↔
        MonotoneLCPSolution M q z := by
      simp [hst_out]
    rw [hrhs_iff]
    dsimp only [MonotoneLCPSolution]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hwExpr : ∀ i : Fin N,
        (SymFrac.add
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
          (SymFrac.var (lpRHSIdx i))).PosDen x ∧
        (SymFrac.add
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
          (SymFrac.var (lpRHSIdx i))).eval x = (M *ᵥ z + q) i := by
      intro i
      have hpd_s :
          (SymFrac.sumFin N fun j : Fin N =>
            SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val)).PosDen x :=
        SymFrac.posDen_sumFin x N _ fun j =>
          SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen j.val)
      refine ⟨SymFrac.posDen_add hpd_s (SymFrac.posDen_var x _), ?_⟩
      rw [SymFrac.eval_add hpd_s (SymFrac.posDen_var x _),
        SymFrac.eval_sumFin x N _ (fun j =>
          SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen j.val)),
        SymFrac.eval_var]
      dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, M, q, decodeLPMatrix, decodeLPRHS]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SymFrac.eval_mul (SymFrac.posDen_var x _) (hm.posDen j.val),
        SymFrac.eval_var, hz_eq j, Matrix.of_apply]
    have h1 :
        (conjList ((List.finRange N).map fun i =>
          SymFrac.leFormula (SymFrac.zero _) (s.data i.val))).Holds R x ↔ 0 ≤ z := by
      rw [holds_conjList_iff]
      constructor
      · intro h i
        have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hm.posDen i.val),
          SymFrac.eval_zero, hz_eq i] at hi
        exact hi
      · intro h φ hmem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hm.posDen i.val),
          SymFrac.eval_zero, hz_eq i]
        exact h i
    have h2 :
        (conjList ((List.finRange N).map fun i =>
          SymFrac.leFormula (SymFrac.zero _)
            (SymFrac.add
              (SymFrac.sumFin N fun j =>
                SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
              (SymFrac.var (lpRHSIdx i))))).Holds R x ↔ 0 ≤ M *ᵥ z + q := by
      rw [holds_conjList_iff]
      constructor
      · intro h i
        have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hwExpr i).1,
          SymFrac.eval_zero, (hwExpr i).2] at hi
        exact hi
      · intro h φ hmem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hwExpr i).1,
          SymFrac.eval_zero, (hwExpr i).2]
        exact h i
    have hpd_zw :
        (SymFrac.sumFin N fun i : Fin N =>
          SymFrac.mul (s.data i.val)
            (SymFrac.add
              (SymFrac.sumFin N fun j =>
                SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
              (SymFrac.var (lpRHSIdx i)))).PosDen x :=
      SymFrac.posDen_sumFin x N _ fun i =>
        SymFrac.posDen_mul (hm.posDen i.val) (hwExpr i).1
    have h3 :
        (SymFrac.eqFormula
          (SymFrac.sumFin N fun i =>
            SymFrac.mul (s.data i.val)
              (SymFrac.add
                (SymFrac.sumFin N fun j =>
                  SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
                (SymFrac.var (lpRHSIdx i))))
          (SymFrac.zero _)).Holds R x ↔ z ⬝ᵥ (M *ᵥ z + q) = 0 := by
      rw [SymFrac.holds_eqFormula_iff hpd_zw (SymFrac.posDen_zero x),
        SymFrac.eval_sumFin x N _ (fun i =>
          SymFrac.posDen_mul (hm.posDen i.val) (hwExpr i).1),
        SymFrac.eval_zero]
      suffices
          (∑ i : Fin N,
            (SymFrac.mul (s.data i.val)
              (SymFrac.add
                (SymFrac.sumFin N fun j =>
                  SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data j.val))
                (SymFrac.var (lpRHSIdx i)))).eval x) = z ⬝ᵥ (M *ᵥ z + q) by
        rw [this]
      dsimp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SymFrac.eval_mul (hm.posDen i.val) (hwExpr i).1, hz_eq i, (hwExpr i).2]
    rw [h1, h2, h3]
  · by_cases htag1 : tag = 1
    · subst htag1
      dsimp only [lcpPostSym, MonotoneLCPOutput]
      rw [ite_eq_right htag0, ite_eq_left rfl, holds_conjList_iff]
      have hrhs_iff :
          ((st.output = some 0 ∧ MonotoneLCPSolution M q z) ∨
            (st.output = some 1 ∧ MonotoneLCPCertificate M q z)) ↔
          MonotoneLCPCertificate M q z := by
        simp [hst_out]
      rw [hrhs_iff]
      dsimp only [MonotoneLCPCertificate]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have h1 :
          (conjList ((List.finRange N).map fun i =>
            SymFrac.leFormula (SymFrac.zero _) (s.data i.val))).Holds R x ↔ 0 ≤ z := by
        rw [holds_conjList_iff]
        constructor
        · intro h i
          have hi := h _ (List.mem_map_of_mem (List.mem_finRange i))
          rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hm.posDen i.val),
            SymFrac.eval_zero, hz_eq i] at hi
          exact hi
        · intro h φ hmem
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
          rw [SymFrac.holds_leFormula_iff (SymFrac.posDen_zero x) (hm.posDen i.val),
            SymFrac.eval_zero, hz_eq i]
          exact h i
      have h2 :
          (conjList ((List.finRange N).map fun j =>
            SymFrac.leFormula
              (SymFrac.sumFin N fun i =>
                SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val))
              (SymFrac.zero _))).Holds R x ↔ M.transpose *ᵥ z ≤ 0 := by
        rw [holds_conjList_iff]
        constructor
        · intro h j
          have hj := h _ (List.mem_map_of_mem (List.mem_finRange j))
          have hpd :
              (SymFrac.sumFin N fun i : Fin N =>
                SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val)).PosDen x :=
            SymFrac.posDen_sumFin x N _ fun i =>
              SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val)
          rw [SymFrac.holds_leFormula_iff hpd (SymFrac.posDen_zero x),
            SymFrac.eval_sumFin x N _ (fun i =>
              SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val)),
            SymFrac.eval_zero] at hj
          convert hj using 1
          dsimp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, decodeLPMatrix]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SymFrac.eval_mul (SymFrac.posDen_var x _) (hm.posDen i.val),
            SymFrac.eval_var, hz_eq i, Matrix.of_apply]
        · intro h φ hmem
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
          have hpd :
              (SymFrac.sumFin N fun i : Fin N =>
                SymFrac.mul (SymFrac.var (lpMatIdx i j)) (s.data i.val)).PosDen x :=
            SymFrac.posDen_sumFin x N _ fun i =>
              SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val)
          rw [SymFrac.holds_leFormula_iff hpd (SymFrac.posDen_zero x),
            SymFrac.eval_sumFin x N _ (fun i =>
              SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val)),
            SymFrac.eval_zero]
          convert h j using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SymFrac.eval_mul (SymFrac.posDen_var x _) (hm.posDen i.val),
            SymFrac.eval_var, hz_eq i]
          rfl
      have hpd_qu :
          (SymFrac.sumFin N fun i : Fin N =>
            SymFrac.mul (SymFrac.var (lpRHSIdx i)) (s.data i.val)).PosDen x :=
        SymFrac.posDen_sumFin x N _ fun i =>
          SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val)
      have h3 :
          (SymFrac.ltFormula
            (SymFrac.sumFin N fun i =>
              SymFrac.mul (SymFrac.var (lpRHSIdx i)) (s.data i.val))
            (SymFrac.zero _)).Holds R x ↔ q ⬝ᵥ z < 0 := by
        rw [SymFrac.holds_ltFormula_iff hpd_qu (SymFrac.posDen_zero x),
          SymFrac.eval_sumFin x N _ (fun i =>
            SymFrac.posDen_mul (SymFrac.posDen_var x _) (hm.posDen i.val)),
          SymFrac.eval_zero]
        suffices
            (∑ i : Fin N,
              (SymFrac.mul (SymFrac.var (lpRHSIdx i)) (s.data i.val)).eval x) = q ⬝ᵥ z by
          rw [this]
        dsimp only [dotProduct, q, decodeLPRHS]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [SymFrac.eval_mul (SymFrac.posDen_var x _) (hm.posDen i.val),
          SymFrac.eval_var, hz_eq i]
      rw [h1, h2, h3]
    · dsimp only [lcpPostSym, MonotoneLCPOutput]
      rw [ite_eq_right htag0, ite_eq_right htag1]
      dsimp only [OrderedRingFormula.Holds]
      simp [hst_out, htag0, htag1]

/-- **Program-Preserving Real-to-Ordered-Field Transfer for Direct Monotone LCP (`Theorem 6.1`)**:
Any uniform `Program` `p` that solves real Monotone LCP over `ℝ` in at most `B` steps solves
Monotone LCP over *every* ordered field `K : Type` in at most `B` steps. -/
theorem orderedFieldMonotoneLCP_of_real_program
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (N B : Nat)
    (hReal : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ),
      IsMonotoneMatrix M →
      ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
        Trace p (start [N] (lcpInput M q)) k t ∧
        k ≤ B ∧
        MonotoneLCPOutput M q (t (Fin.last k)))
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) (hM : IsMonotoneMatrix M) :
    ∃ (k : Nat) (t : Fin (k + 1) → State K),
      Trace p (start [N] (lcpInput M q)) k t ∧
      k ≤ B ∧
      MonotoneLCPOutput M q (t (Fin.last k)) := by
  obtain ⟨R, _, _, _, _, f, hf⟩ := exists_realClosed_ordered_extension K
  have hRC :
      ∀ x : Fin (N * N + N) → R,
        IsMonotoneMatrix (decodeLPMatrix N N x) →
        ∃ (k : Nat) (tr : Fin (k + 1) → State R),
          Trace p (start [N] (List.ofFn x)) k tr ∧ k ≤ B ∧
          MonotoneLCPOutput (decodeLPMatrix N N x) (decodeLPRHS N N x) (tr (Fin.last k)) := by
    rw [orderedFieldRAM_semantic_transfer_real_to_realClosed R p [N] (N * N + N) B
      (isMonotoneMatrixFormula N) (lcpPostSym N)
      (fun x => IsMonotoneMatrix (decodeLPMatrix N N x))
      (fun x => IsMonotoneMatrix (decodeLPMatrix N N x))
      (fun x st => MonotoneLCPOutput (decodeLPMatrix N N x) (decodeLPRHS N N x) st)
      (fun x st => MonotoneLCPOutput (decodeLPMatrix N N x) (decodeLPRHS N N x) st)
      (holds_isMonotoneMatrixFormula_iff N)
      (holds_isMonotoneMatrixFormula_iff N)
      (fun _ _ h => by rcases h with ⟨ho, _⟩ | ⟨ho, _⟩ <;> simp [ho])
      (fun _ _ h => by rcases h with ⟨ho, _⟩ | ⟨ho, _⟩ <;> simp [ho])
      (holds_lcpPostSym_iff N)
      (holds_lcpPostSym_iff N)]
    intro x hMx
    obtain ⟨k, tr, htr, hkB, hout⟩ := hReal (decodeLPMatrix N N x) (decodeLPRHS N N x) hMx
    rw [lcpInput_eq_lpInput, lpInput_decode] at htr
    exact ⟨k, tr, htr, hkB, hout⟩
  refine orderedFieldMonotoneLCP_descent_of_extension f hf p hM q ?_
  intro hMR
  let xR : Fin (N * N + N) → R := encodeLPVec (M.map f) (f ∘ q)
  obtain ⟨k, u, hu, hkB, houtR⟩ := hRC xR (by simpa [xR] using hMR)
  rw [ofFn_encodeLPVec, ← lcpInput_eq_lpInput] at hu
  rw [decodeLPMatrix_encodeLPVec, decodeLPRHS_encodeLPVec] at houtR
  exact ⟨k, u, hu, hkB, houtR⟩

/-- **Exact Equivalence of Real and Ordered-Field Strongly Polynomial Monotone LCP**:
`StronglyPolynomialOrderedFieldMonotoneLCP` holds if and only if
`StronglyPolynomialRealMonotoneLCP` holds (witnessed by the exact same `p, c, e`). -/
theorem stronglyPolynomialOrderedFieldMonotoneLCP_iff_real :
    StronglyPolynomialOrderedFieldMonotoneLCP ↔ StronglyPolynomialRealMonotoneLCP := by
  refine ⟨stronglyPolynomialRealMonotoneLCP_of_orderedField, ?_⟩
  rintro ⟨p, c, e, hReal⟩
  refine ⟨p, c, e, fun K _ _ _ N hN M q hM => ?_⟩
  exact orderedFieldMonotoneLCP_of_real_program K p N (polyBound c e N) (hReal N hN) M q hM

/-- **Single-Program Monotone LCP Synthesis from `ℝ`-Correctness + `ℚ` Bit Bounds**:
Any single `Program` `p` that solves real Monotone LCP over `ℝ` in `≤ polyBound c e N` steps and
satisfies `scalarBound` along its halting traces over `ℚ` automatically satisfies
`UniformSingleProgramMonotoneLCP`. -/
theorem uniformSingleProgramMonotoneLCP_of_real_and_rationalBits
    (p : Program) (c e bC bE : Nat)
    (hReal : ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ),
        IsMonotoneMatrix M →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℝ),
          Trace p (start [N] (lcpInput M q)) k t ∧
          k ≤ polyBound c e N ∧
          MonotoneLCPOutput M q (t (Fin.last k)))
    (hRatBits : ∀ (N : Nat), 0 < N →
      ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
        IsMonotoneMatrix M →
        ∀ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace p (start [N] (lcpInput M q)) k t →
          k ≤ polyBound c e N →
          MonotoneLCPOutput M q (t (Fin.last k)) →
          ∀ i, scalarBound (polyBound bC bE (totalBits (lcpInput M q))) (t i)) :
    UniformSingleProgramMonotoneLCP := by
  have hOrd :
      ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
        ∀ (N : Nat), 0 < N →
          ∀ (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K),
            IsMonotoneMatrix M →
            ∃ (k : Nat) (t : Fin (k + 1) → State K),
              Trace p (start [N] (lcpInput M q)) k t ∧
              k ≤ polyBound c e N ∧
              MonotoneLCPOutput M q (t (Fin.last k)) :=
    fun K _ _ _ N hN M q hM =>
      orderedFieldMonotoneLCP_of_real_program K p N (polyBound c e N) (hReal N hN) M q hM
  refine ⟨p, c, e, bC, bE, hOrd, fun N hN M q hM => ?_⟩
  obtain ⟨k, t, ht, hkB, hout⟩ := hOrd ℚ N hN M q hM
  exact ⟨k, t, ht, hkB, hRatBits N hN M q hM k t ht hkB hout, hout⟩

end MonotoneLCPTransfer

end TruthMines.StronglyPolynomialConvexOptimization
