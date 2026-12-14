module

public import TruthMines.StronglyPolynomialConvexOptimization.UniformConvexQPRAMCompiler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field RAM Compiler for Linear Optimization (`Corollary 1.2`)

Compiles any uniform `OrderedFieldRAM.Program` deciding linear inequality feasibility `A x ≤ b`
(`pLP`, `Theorem 1.1`) into a single explicit uniform `OrderedFieldRAM.Program`
(`compileLPOptimization pLP cLP eLP`) solving Linear Optimization `max {cᵀ x : A x ≤ b}` over `ℚ`
(with polynomial intermediate bit-length bounds), over `ℝ`, and over every ordered field `K : Type`:

1. **Ordered-Field Joint Primal-Dual Reduction & Ray Extraction
   (`lpJointMatrix`, `lpJointRHS`, `lpJoint_feasible_iff`, `lpJoint_ray_of_certificate`,
   `totalBits_lpJoint_le`)**:
   Encodes primal feasibility `A x ≤ b`, dual feasibility `y ≥ 0 ∧ Aᵀ y = c`, and nonpositive
   duality gap `bᵀ y - cᵀ x ≤ 0` as a single `(2m + 2d + 1) × (d + m)` linear feasibility query.
   When `A x₀ ≤ b` is feasible, any primal witness `(x, y)` of the joint system has zero duality gap
   `cᵀ x = bᵀ y`, whereas any Farkas certificate `s` of the joint system automatically forces the
   gap multiplier `θ` to vanish and yields a unit-gain recession ray `v = (cᵀ w)⁻¹ • w` with
   `A v ≤ 0` and `cᵀ v = 1`.
2. **Two-Call Uniform `OrderedFieldRAM` Compiler (`compileLPOptimization`,
   `compileLPOptimization_trace`,
   `stronglyPolynomialOrderedFieldLPOptimization_of_feasibility`,
   `stronglyPolynomialRealLPOptimization_of_feasibility`,
   `stronglyPolynomialRationalLPOptimization_of_feasibility`)**:
   Preserves `(m, d, A, b, c)` in the odd register bank, runs `pLP` on `(A, b)` (exporting the
   sparse Farkas certificate on `tag = 0` if infeasible), dynamically clears the `Footprint`-bounded
   even bank, assembles and runs `pLP` on `(lpJointMatrix A b c, lpJointRHS b c)`, and exports
   either `(x, y, cᵀ x)` (`tag = 1`) or `(x₀, v)` (`tag = 2`) with polynomial rational bit bounds
   via `ratBits_partial_dot_le` and `ratBits_div_le`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open scoped Matrix
open TruthMines.Core.Optimization.OrderedFieldRAM
open TruthMines.Core.Optimization.StructuredRAM

/-! ## Ordered-Field Joint Primal-Dual LP System and Unboundedness Ray Extraction -/

section JointPrimalDual

/-- Tape length of `lpOptInput A b c = lpInput A b ++ List.ofFn c`. -/
theorem lpOptInput_length {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (c : Fin d → K) :
    (lpOptInput A b c).length = m * d + m + d := by
  simp [lpOptInput, lpInput_length]

theorem lpOptInput_getElem?_A {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (c : Fin d → K) {k j : Nat} (hk : k < m) (hj : j < d) :
    (lpOptInput A b c)[k * d + j]? = some (A ⟨k, hk⟩ ⟨j, hj⟩) := by
  have hlt : k * d + j < m * d + m := by
    have : k * d + j < (k + 1) * d := by rw [Nat.succ_mul]; omega
    have : (k + 1) * d ≤ m * d := Nat.mul_le_mul_right d hk
    omega
  unfold lpOptInput
  rw [List.getElem?_append_left (by rw [lpInput_length]; exact hlt)]
  exact lpInput_getElem?_A A b hk hj

theorem lpOptInput_getElem?_b {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (c : Fin d → K) {k : Nat} (hk : k < m) :
    (lpOptInput A b c)[m * d + k]? = some (b ⟨k, hk⟩) := by
  unfold lpOptInput
  rw [List.getElem?_append_left (by rw [lpInput_length]; omega)]
  exact lpInput_getElem?_b A b hk

theorem lpOptInput_getElem?_c {K : Type*} {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (c : Fin d → K) {j : Nat} (hj : j < d) :
    (lpOptInput A b c)[(m * d + m) + j]? = some (c ⟨j, hj⟩) := by
  unfold lpOptInput
  have hlen : (lpInput A b).length = m * d + m := lpInput_length A b
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  simp [hj]

/-- Total bit length of `lpInput A b` is bounded by `totalBits (lpOptInput A b c)`. -/
theorem totalBits_initialLP_le_opt {m d : Nat}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ) :
    totalBits (lpInput A b) ≤ totalBits (lpOptInput A b c) := by
  unfold lpOptInput
  rw [totalBits_append]
  exact Nat.le_add_right _ _

/-- Joint primal-dual constraint matrix of dimension `(((m + m) + d) + d + 1) × (d + m)` in
variables `z = (x, y)`:
* rows `0 .. m - 1`: `A x ≤ b`,
* rows `m .. 2m - 1`: `-y ≤ 0`,
* rows `2m .. 2m + d - 1`: `Aᵀ y ≤ c`,
* rows `2m + d .. 2m + 2d - 1`: `-Aᵀ y ≤ -c`,
* row `2m + 2d`: `-cᵀ x + bᵀ y ≤ 0`. -/
def lpJointMatrix {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K) :
    Matrix (Fin ((((m + m) + d) + d) + 1)) (Fin (d + m)) K :=
  Matrix.of fun r col =>
    if hr1 : r.val < m then
      if hc : col.val < d then A ⟨r.val, hr1⟩ ⟨col.val, hc⟩ else 0
    else if _hr2 : r.val < m + m then
      if _hc : col.val < d then 0
      else if col.val - d = r.val - m then -1 else 0
    else if hr3 : r.val < (m + m) + d then
      if hc : col.val < d then 0
      else A ⟨col.val - d, by omega⟩ ⟨r.val - (m + m), by omega⟩
    else if hr4 : r.val < ((m + m) + d) + d then
      if hc : col.val < d then 0
      else -A ⟨col.val - d, by omega⟩ ⟨r.val - ((m + m) + d), by omega⟩
    else
      if hc : col.val < d then -c ⟨col.val, hc⟩
      else b ⟨col.val - d, by omega⟩

/-- Right-hand side vector `(b, 0, c, -c, 0)` of the joint primal-dual LP system. -/
def lpJointRHS {K : Type*} [Zero K] [Neg K] {m d : Nat}
    (b : Fin m → K) (c : Fin d → K) : Fin ((((m + m) + d) + d) + 1) → K :=
  fun r =>
    if hr1 : r.val < m then b ⟨r.val, hr1⟩
    else if _hr2 : r.val < m + m then 0
    else if hr3 : r.val < (m + m) + d then c ⟨r.val - (m + m), by omega⟩
    else if hr4 : r.val < ((m + m) + d) + d then -c ⟨r.val - ((m + m) + d), by omega⟩
    else 0

theorem lpJointMatrix_row1_left {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hr1 : r < m)
    (hcol : col < d + m) (hc : col < d) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = A ⟨r, hr1⟩ ⟨col, hc⟩ := by
  unfold lpJointMatrix; simp only [Matrix.of_apply, dite_eq_left hr1, dite_eq_left hc]

theorem lpJointMatrix_row1_right {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hr1 : r < m)
    (hcol : col < d + m) (hc : d ≤ col) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = 0 := by
  have hnc : ¬ (col < d) := by omega
  unfold lpJointMatrix; simp only [Matrix.of_apply, dite_eq_left hr1, dite_eq_right hnc]

theorem lpJointMatrix_row2_left {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hlo : m ≤ r) (hr2 : r < m + m)
    (hcol : col < d + m) (hc : col < d) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = 0 := by
  have hnr1 : ¬ (r < m) := by omega
  unfold lpJointMatrix; simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_left hr2, dite_eq_left hc]

theorem lpJointMatrix_row2_right {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hlo : m ≤ r) (hr2 : r < m + m)
    (hcol : col < d + m) (hc : d ≤ col) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = if col - d = r - m then -1 else 0 := by
  have hnr1 : ¬ (r < m) := by omega
  have hnc : ¬ (col < d) := by omega
  unfold lpJointMatrix; simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_left hr2, dite_eq_right hnc]

theorem lpJointMatrix_row3_left {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hlo : m + m ≤ r) (hr3 : r < (m + m) + d)
    (hcol : col < d + m) (hc : col < d) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = 0 := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  unfold lpJointMatrix
  simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_left hr3, dite_eq_left hc]

theorem lpJointMatrix_row3_right {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hlo : m + m ≤ r) (hr3 : r < (m + m) + d)
    (hcol : col < d + m) (hc : d ≤ col) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ =
      A ⟨col - d, by omega⟩ ⟨r - (m + m), by omega⟩ := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  have hnc : ¬ (col < d) := by omega
  unfold lpJointMatrix
  simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_left hr3, dite_eq_right hnc]

theorem lpJointMatrix_row4_left {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hlo : (m + m) + d ≤ r)
    (hr4 : r < ((m + m) + d) + d) (hcol : col < d + m) (hc : col < d) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = 0 := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  have hnr3 : ¬ (r < (m + m) + d) := by omega
  unfold lpJointMatrix
  simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_right hnr3, dite_eq_left hr4, dite_eq_left hc]

theorem lpJointMatrix_row4_right {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (hlo : (m + m) + d ≤ r)
    (hr4 : r < ((m + m) + d) + d) (hcol : col < d + m) (hc : d ≤ col) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ =
      -A ⟨col - d, by omega⟩ ⟨r - ((m + m) + d), by omega⟩ := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  have hnr3 : ¬ (r < (m + m) + d) := by omega
  have hnc : ¬ (col < d) := by omega
  unfold lpJointMatrix
  simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_right hnr3, dite_eq_left hr4, dite_eq_right hnc]

theorem lpJointMatrix_row5_left {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (heq : r = ((m + m) + d) + d)
    (hcol : col < d + m) (hc : col < d) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = -c ⟨col, hc⟩ := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  have hnr3 : ¬ (r < (m + m) + d) := by omega
  have hnr4 : ¬ (r < ((m + m) + d) + d) := by omega
  unfold lpJointMatrix
  simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_right hnr3, dite_eq_right hnr4, dite_eq_left hc]

theorem lpJointMatrix_row5_right {K : Type*} [Zero K] [One K] [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    {r col : Nat} (hr : r < (((m + m) + d) + d) + 1) (heq : r = ((m + m) + d) + d)
    (hcol : col < d + m) (hc : d ≤ col) :
    lpJointMatrix A b c ⟨r, hr⟩ ⟨col, hcol⟩ = b ⟨col - d, by omega⟩ := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  have hnr3 : ¬ (r < (m + m) + d) := by omega
  have hnr4 : ¬ (r < ((m + m) + d) + d) := by omega
  have hnc : ¬ (col < d) := by omega
  unfold lpJointMatrix
  simp only [Matrix.of_apply, dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_right hnr3, dite_eq_right hnr4, dite_eq_right hnc]

theorem lpJointRHS_row1 {K : Type*} [Zero K] [Neg K] {m d : Nat}
    (b : Fin m → K) (c : Fin d → K) {r : Nat}
    (hr : r < (((m + m) + d) + d) + 1) (hr1 : r < m) :
    lpJointRHS b c ⟨r, hr⟩ = b ⟨r, hr1⟩ := by
  unfold lpJointRHS; simp only [dite_eq_left hr1]

theorem lpJointRHS_row2 {K : Type*} [Zero K] [Neg K] {m d : Nat}
    (b : Fin m → K) (c : Fin d → K) {r : Nat}
    (hr : r < (((m + m) + d) + d) + 1) (hlo : m ≤ r) (hr2 : r < m + m) :
    lpJointRHS b c ⟨r, hr⟩ = 0 := by
  have hnr1 : ¬ (r < m) := by omega
  unfold lpJointRHS; simp only [dite_eq_right hnr1, dite_eq_left hr2]

theorem lpJointRHS_row3 {K : Type*} [Zero K] [Neg K] {m d : Nat}
    (b : Fin m → K) (c : Fin d → K) {r : Nat}
    (hr : r < (((m + m) + d) + d) + 1) (hlo : m + m ≤ r) (hr3 : r < (m + m) + d) :
    lpJointRHS b c ⟨r, hr⟩ = c ⟨r - (m + m), by omega⟩ := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  unfold lpJointRHS; simp only [dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_left hr3]

theorem lpJointRHS_row4 {K : Type*} [Zero K] [Neg K] {m d : Nat}
    (b : Fin m → K) (c : Fin d → K) {r : Nat}
    (hr : r < (((m + m) + d) + d) + 1) (hlo : (m + m) + d ≤ r) (hr4 : r < ((m + m) + d) + d) :
    lpJointRHS b c ⟨r, hr⟩ = -c ⟨r - ((m + m) + d), by omega⟩ := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  have hnr3 : ¬ (r < (m + m) + d) := by omega
  unfold lpJointRHS; simp only [dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_right hnr3, dite_eq_left hr4]

theorem lpJointRHS_row5 {K : Type*} [Zero K] [Neg K] {m d : Nat}
    (b : Fin m → K) (c : Fin d → K) {r : Nat}
    (hr : r < (((m + m) + d) + d) + 1) (heq : r = ((m + m) + d) + d) :
    lpJointRHS b c ⟨r, hr⟩ = 0 := by
  have hnr1 : ¬ (r < m) := by omega
  have hnr2 : ¬ (r < m + m) := by omega
  have hnr3 : ¬ (r < (m + m) + d) := by omega
  have hnr4 : ¬ (r < ((m + m) + d) + d) := by omega
  unfold lpJointRHS; simp only [dite_eq_right hnr1, dite_eq_right hnr2, dite_eq_right hnr3, dite_eq_right hnr4]

/-- Extract the primal slice `x : Fin d → K` from a joint vector `z : Fin (d + m) → K`. -/
def unpackJointPrimal {K : Type*} {m d : Nat} (z : Fin (d + m) → K) : Fin d → K :=
  fun j => z ⟨j.val, by omega⟩

/-- Extract the dual slice `y : Fin m → K` from a joint vector `z : Fin (d + m) → K`. -/
def unpackJointDual {K : Type*} {m d : Nat} (z : Fin (d + m) → K) : Fin m → K :=
  fun i => z ⟨d + i.val, by omega⟩

private theorem sum_fin_add_split {K : Type*} [AddCommMonoid K] {a b : Nat}
    (f : Fin (a + b) → K) :
    (∑ u : Fin (a + b), f u) =
      (∑ j : Fin a, f ⟨j.val, by omega⟩) + (∑ i : Fin b, f ⟨a + i.val, by omega⟩) := by
  refine (Fin.sum_univ_add (a := a) (b := b) f).trans ?_
  congr 1

/-- Weak LP duality: `A x ≤ b`, `0 ≤ y`, and `Aᵀ y = c` imply `cᵀ x ≤ bᵀ y`. -/
theorem lp_weak_duality {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m d : Nat} {A : Matrix (Fin m) (Fin d) K} {b y : Fin m → K} {c x : Fin d → K}
    (hx : LPFeasible A b x) (hy : 0 ≤ y) (hdual : A.transpose *ᵥ y = c) :
    c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  calc
    c ⬝ᵥ x = (A.transpose *ᵥ y) ⬝ᵥ x := by rw [hdual]
    _ = y ⬝ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    _ ≤ y ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx hy
    _ = b ⬝ᵥ y := dotProduct_comm _ _

/-- Feasibility of `z` for `(lpJointMatrix A b c, lpJointRHS b c)` is equivalent to primal
feasibility `A x ≤ b`, dual feasibility `0 ≤ y ∧ Aᵀ y = c`, and zero duality gap `cᵀ x = bᵀ y`. -/
theorem lpJoint_feasible_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    (z : Fin (d + m) → K) :
    LPFeasible (lpJointMatrix A b c) (lpJointRHS b c) z ↔
      LPFeasible A b (unpackJointPrimal z) ∧
        0 ≤ unpackJointDual z ∧
        A.transpose *ᵥ unpackJointDual z = c ∧
        c ⬝ᵥ unpackJointPrimal z = b ⬝ᵥ unpackJointDual z := by
  let x := unpackJointPrimal z
  let y := unpackJointDual z
  have hrow_A (i : Fin m) :
      ((lpJointMatrix A b c) *ᵥ z) ⟨i.val, by omega⟩ = (A *ᵥ x) i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add_split]
    have h1 : (∑ j : Fin d, lpJointMatrix A b c ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
        z ⟨j.val, by omega⟩) = ∑ j : Fin d, A i j * x j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lpJointMatrix_row1_left A b c _ i.isLt _ j.isLt]
      rfl
    have h2 : (∑ k : Fin m, lpJointMatrix A b c ⟨i.val, by omega⟩ ⟨d + k.val, by omega⟩ *
        z ⟨d + k.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [lpJointMatrix_row1_right A b c _ i.isLt _ (by omega), zero_mul]
    rw [h1, h2, add_zero]

  have hrow_negY (i : Fin m) :
      ((lpJointMatrix A b c) *ᵥ z) ⟨m + i.val, by omega⟩ = -y i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add_split]
    have h1 : (∑ j : Fin d, lpJointMatrix A b c ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩ *
        z ⟨j.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [lpJointMatrix_row2_left A b c _ (by omega) (by omega) _ j.isLt, zero_mul]
    have h2 : (∑ k : Fin m, lpJointMatrix A b c ⟨m + i.val, by omega⟩ ⟨d + k.val, by omega⟩ *
        z ⟨d + k.val, by omega⟩) = -y i := by
      have hterm : ∀ k : Fin m,
          lpJointMatrix A b c ⟨m + i.val, by omega⟩ ⟨d + k.val, by omega⟩ *
            z ⟨d + k.val, by omega⟩ = if k = i then -y i else 0 := by
        intro k
        rw [lpJointMatrix_row2_right A b c _ (by omega) (by omega) _ (by omega)]
        by_cases hki : k = i
        · subst hki; simp [y, unpackJointDual]
        · have hne : (d + k.val) - d ≠ (m + i.val) - m := by
            have : k.val ≠ i.val := fun h => hki (Fin.ext h)
            omega
          rw [ite_eq_right hne, ite_eq_right hki, zero_mul]
      simp [hterm]
    rw [h1, h2, zero_add]
  have hrow_AT_pos (j : Fin d) :
      ((lpJointMatrix A b c) *ᵥ z) ⟨(m + m) + j.val, by omega⟩ = (A.transpose *ᵥ y) j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add_split]
    have h1 : (∑ u : Fin d, lpJointMatrix A b c ⟨(m + m) + j.val, by omega⟩ ⟨u.val, by omega⟩ *
        z ⟨u.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [lpJointMatrix_row3_left A b c _ (by omega) (by omega) _ u.isLt, zero_mul]
    have h2 : (∑ k : Fin m, lpJointMatrix A b c ⟨(m + m) + j.val, by omega⟩ ⟨d + k.val, by omega⟩ *
        z ⟨d + k.val, by omega⟩) = ∑ k : Fin m, A k j * y k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lpJointMatrix_row3_right A b c _ (by omega) (by omega) _ (by omega)]
      have hk : (⟨d + k.val - d, by omega⟩ : Fin m) = k := by ext; simp
      have hj : (⟨(m + m) + j.val - (m + m), by omega⟩ : Fin d) = j := by ext; simp
      rw [hk, hj]; rfl
    rw [h1, h2, zero_add]; rfl
  have hrow_AT_neg (j : Fin d) :
      ((lpJointMatrix A b c) *ᵥ z) ⟨((m + m) + d) + j.val, by omega⟩ =
        -(A.transpose *ᵥ y) j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add_split]
    have h1 : (∑ u : Fin d,
        lpJointMatrix A b c ⟨((m + m) + d) + j.val, by omega⟩ ⟨u.val, by omega⟩ *
          z ⟨u.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [lpJointMatrix_row4_left A b c _ (by omega) (by omega) _ u.isLt, zero_mul]
    have h2 : (∑ k : Fin m,
        lpJointMatrix A b c ⟨((m + m) + d) + j.val, by omega⟩ ⟨d + k.val, by omega⟩ *
          z ⟨d + k.val, by omega⟩) = -(∑ k : Fin m, A k j * y k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lpJointMatrix_row4_right A b c _ (by omega) (by omega) _ (by omega), neg_mul]
      have hk : (⟨d + k.val - d, by omega⟩ : Fin m) = k := by ext; simp
      have hj : (⟨((m + m) + d) + j.val - ((m + m) + d), by omega⟩ : Fin d) = j := by ext; simp
      rw [hk, hj]; rfl
    rw [h1, h2, zero_add]; rfl
  have hrow_gap :
      ((lpJointMatrix A b c) *ᵥ z) ⟨((m + m) + d) + d, by omega⟩ =
        -(c ⬝ᵥ x) + (b ⬝ᵥ y) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_add_split]
    have h1 : (∑ j : Fin d,
        lpJointMatrix A b c ⟨((m + m) + d) + d, by omega⟩ ⟨j.val, by omega⟩ *
          z ⟨j.val, by omega⟩) = -(∑ j : Fin d, c j * x j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lpJointMatrix_row5_left A b c _ rfl _ j.isLt, neg_mul]; rfl
    have h2 : (∑ k : Fin m,
        lpJointMatrix A b c ⟨((m + m) + d) + d, by omega⟩ ⟨d + k.val, by omega⟩ *
          z ⟨d + k.val, by omega⟩) = ∑ k : Fin m, b k * y k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lpJointMatrix_row5_right A b c _ rfl _ (by omega)]
      have hk : (⟨d + k.val - d, by omega⟩ : Fin m) = k := by ext; simp
      rw [hk]; rfl
    rw [h1, h2]
  constructor
  · intro hfeas
    have hx_feas : LPFeasible A b x := fun i => by
      have hi := hfeas ⟨i.val, by omega⟩
      rw [hrow_A i, lpJointRHS_row1 b c _ i.isLt] at hi
      exact hi
    have hy_nonneg : 0 ≤ y := fun i => by
      have hi := hfeas ⟨m + i.val, by omega⟩
      rw [hrow_negY i, lpJointRHS_row2 b c _ (by omega) (by omega)] at hi
      change (0 : K) ≤ y i
      linarith
    have hdual : A.transpose *ᵥ y = c := by
      funext j
      have hpos := hfeas ⟨(m + m) + j.val, by omega⟩
      rw [hrow_AT_pos j, lpJointRHS_row3 b c _ (by omega) (by omega)] at hpos
      have hj1 : (⟨(m + m) + j.val - (m + m), by omega⟩ : Fin d) = j := by ext; simp
      rw [hj1] at hpos
      have hneg := hfeas ⟨((m + m) + d) + j.val, by omega⟩
      rw [hrow_AT_neg j, lpJointRHS_row4 b c _ (by omega) (by omega)] at hneg
      have hj2 : (⟨((m + m) + d) + j.val - ((m + m) + d), by omega⟩ : Fin d) = j := by ext; simp
      rw [hj2] at hneg
      linarith
    have hgap_le : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
      have hg := hfeas ⟨((m + m) + d) + d, by omega⟩
      rw [hrow_gap, lpJointRHS_row5 b c _ rfl] at hg
      linarith
    have hweak := lp_weak_duality hx_feas hy_nonneg hdual
    exact ⟨hx_feas, hy_nonneg, hdual, le_antisymm hweak hgap_le⟩
  · rintro ⟨hx_feas, hy_nonneg, hdual, hgap_eq⟩ r
    by_cases hr1 : r.val < m
    · have hr_eq : r = ⟨r.val, by omega⟩ := rfl
      rw [hr_eq, hrow_A ⟨r.val, hr1⟩, lpJointRHS_row1 b c _ hr1]
      exact hx_feas ⟨r.val, hr1⟩
    · by_cases hr2 : r.val < m + m
      · let i : Fin m := ⟨r.val - m, by omega⟩
        have hr_eq : r = ⟨m + i.val, by omega⟩ := by ext; dsimp [i]; omega
        rw [hr_eq, hrow_negY i, lpJointRHS_row2 b c _ (by omega) (by omega)]
        have hi0 : (0 : K) ≤ y i := hy_nonneg i
        linarith
      · by_cases hr3 : r.val < (m + m) + d
        · let j : Fin d := ⟨r.val - (m + m), by omega⟩
          have hr_eq : r = ⟨(m + m) + j.val, by omega⟩ := by ext; dsimp [j]; omega
          rw [hr_eq, hrow_AT_pos j, hdual, lpJointRHS_row3 b c _ (by omega) (by omega)]
          have hj1 : (⟨(m + m) + j.val - (m + m), by omega⟩ : Fin d) = j := by ext; simp
          rw [hj1]
        · by_cases hr4 : r.val < ((m + m) + d) + d
          · let j : Fin d := ⟨r.val - ((m + m) + d), by omega⟩
            have hr_eq : r = ⟨((m + m) + d) + j.val, by omega⟩ := by ext; dsimp [j]; omega
            rw [hr_eq, hrow_AT_neg j, hdual, lpJointRHS_row4 b c _ (by omega) (by omega)]
            have hj2 : (⟨((m + m) + d) + j.val - ((m + m) + d), by omega⟩ : Fin d) = j := by
              ext; simp
            rw [hj2]
          · have hr_val : r.val = ((m + m) + d) + d := by have := r.isLt; omega
            have hr_eq : r = ⟨((m + m) + d) + d, by omega⟩ := Fin.ext hr_val
            rw [hr_eq, hrow_gap, hgap_eq, lpJointRHS_row5 b c _ rfl]
            change -(b ⬝ᵥ y) + b ⬝ᵥ y ≤ 0
            linarith

/-- Raw unboundedness direction `w_j = s_{2m + d + j} - s_{2m + j}` extracted from a Farkas
certificate `s` of `(lpJointMatrix A b c, lpJointRHS b c)`. -/
def lpJointRayDir {K : Type*} [Sub K] {m d : Nat}
    (s : Fin ((((m + m) + d) + d) + 1) → K) : Fin d → K :=
  fun j => s ⟨((m + m) + d) + j.val, by omega⟩ - s ⟨(m + m) + j.val, by omega⟩

/-- Whenever `A x₀ ≤ b` is feasible and `s` is a Farkas certificate for
`(lpJointMatrix A b c, lpJointRHS b c)`, the gap multiplier vanishes automatically, `w = lpJointRayDir s`
satisfies `A *ᵥ w ≤ 0` and `0 < c ⬝ᵥ w`, and `(c ⬝ᵥ w)⁻¹ • w` is a normalized improving ray
(`A *ᵥ v ≤ 0 ∧ c ⬝ᵥ v = 1`). -/
theorem lpJoint_ray_of_certificate {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m d : Nat} {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c x₀ : Fin d → K}
    (hx₀ : LPFeasible A b x₀)
    {s : Fin ((((m + m) + d) + d) + 1) → K}
    (hs : LPCertificate (lpJointMatrix A b c) (lpJointRHS b c) s) :
    let w := lpJointRayDir s
    0 < c ⬝ᵥ w ∧
      A *ᵥ ((c ⬝ᵥ w)⁻¹ • w) ≤ 0 ∧
      c ⬝ᵥ ((c ⬝ᵥ w)⁻¹ • w) = 1 := by
  rcases hs with ⟨hs_nonneg, hMTs, hRhsNeg, _⟩
  let l : Fin m → K := fun i => s ⟨i.val, by omega⟩
  let μ : Fin m → K := fun i => s ⟨m + i.val, by omega⟩
  let sPos : Fin d → K := fun j => s ⟨(m + m) + j.val, by omega⟩
  let sNeg : Fin d → K := fun j => s ⟨((m + m) + d) + j.val, by omega⟩
  let θ : K := s ⟨((m + m) + d) + d, by omega⟩
  let f : Fin d → K := fun j => sPos j - sNeg j
  have hl_nonneg : 0 ≤ l := fun i => hs_nonneg ⟨i.val, by omega⟩
  have hμ_nonneg : 0 ≤ μ := fun i => hs_nonneg ⟨m + i.val, by omega⟩
  have hθ_nonneg : (0 : K) ≤ θ := hs_nonneg ⟨((m + m) + d) + d, by omega⟩
  have hsplit_rows (g : Fin ((((m + m) + d) + d) + 1) → K) :
      (∑ r : Fin ((((m + m) + d) + d) + 1), g r) =
        (∑ i : Fin m, g ⟨i.val, by omega⟩) +
        (∑ i : Fin m, g ⟨m + i.val, by omega⟩) +
        (∑ j : Fin d, g ⟨(m + m) + j.val, by omega⟩) +
        (∑ j : Fin d, g ⟨((m + m) + d) + j.val, by omega⟩) +
        g ⟨((m + m) + d) + d, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    have h4 : (∑ r : Fin (((m + m) + d) + d), g r.castSucc) =
        (∑ r : Fin ((m + m) + d), g ⟨r.val, by omega⟩) +
        (∑ j : Fin d, g ⟨((m + m) + d) + j.val, by omega⟩) :=
      sum_fin_add_split (a := (m + m) + d) (b := d) (fun r => g r.castSucc)
    have h3 : (∑ r : Fin ((m + m) + d), g ⟨r.val, by omega⟩) =
        (∑ r : Fin (m + m), g ⟨r.val, by omega⟩) +
        (∑ j : Fin d, g ⟨(m + m) + j.val, by omega⟩) :=
      sum_fin_add_split (a := m + m) (b := d) (fun r => g ⟨r.val, by omega⟩)
    have h2 : (∑ r : Fin (m + m), g ⟨r.val, by omega⟩) =
        (∑ i : Fin m, g ⟨i.val, by omega⟩) +
        (∑ i : Fin m, g ⟨m + i.val, by omega⟩) :=
      sum_fin_add_split (a := m) (b := m) (fun r => g ⟨r.val, by omega⟩)
    rw [h4, h3, h2]
    rfl
  have hdual : A.transpose *ᵥ l = θ • c := by
    funext j
    have hcol := congrFun hMTs ⟨j.val, by omega⟩
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hcol
    rw [hsplit_rows] at hcol
    have h1 : (∑ i : Fin m, lpJointMatrix A b c ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
        s ⟨i.val, by omega⟩) = (A.transpose *ᵥ l) j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lpJointMatrix_row1_left A b c _ i.isLt _ j.isLt]; rfl
    have h2 : (∑ i : Fin m, lpJointMatrix A b c ⟨m + i.val, by omega⟩ ⟨j.val, by omega⟩ *
        s ⟨m + i.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lpJointMatrix_row2_left A b c _ (by omega) (by omega) _ j.isLt, zero_mul]
    have h3 : (∑ u : Fin d, lpJointMatrix A b c ⟨(m + m) + u.val, by omega⟩ ⟨j.val, by omega⟩ *
        s ⟨(m + m) + u.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [lpJointMatrix_row3_left A b c _ (by omega) (by omega) _ j.isLt, zero_mul]
    have h4 : (∑ u : Fin d, lpJointMatrix A b c ⟨((m + m) + d) + u.val, by omega⟩ ⟨j.val, by omega⟩ *
        s ⟨((m + m) + d) + u.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [lpJointMatrix_row4_left A b c _ (by omega) (by omega) _ j.isLt, zero_mul]
    have h5 : lpJointMatrix A b c ⟨((m + m) + d) + d, by omega⟩ ⟨j.val, by omega⟩ *
        s ⟨((m + m) + d) + d, by omega⟩ = -(c j * θ) := by
      rw [lpJointMatrix_row5_left A b c _ rfl _ j.isLt, neg_mul]
    rw [h1, h2, h3, h4, h5] at hcol
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hprimal : A *ᵥ f + θ • b = μ := by
    funext k
    have hcol := congrFun hMTs ⟨d + k.val, by omega⟩
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hcol
    rw [hsplit_rows] at hcol
    have h1 : (∑ i : Fin m, lpJointMatrix A b c ⟨i.val, by omega⟩ ⟨d + k.val, by omega⟩ *
        s ⟨i.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lpJointMatrix_row1_right A b c _ i.isLt _ (by omega), zero_mul]
    have h2 : (∑ i : Fin m, lpJointMatrix A b c ⟨m + i.val, by omega⟩ ⟨d + k.val, by omega⟩ *
        s ⟨m + i.val, by omega⟩) = -μ k := by
      have hterm : ∀ i : Fin m,
          lpJointMatrix A b c ⟨m + i.val, by omega⟩ ⟨d + k.val, by omega⟩ *
            s ⟨m + i.val, by omega⟩ = if i = k then -μ k else 0 := by
        intro i
        rw [lpJointMatrix_row2_right A b c _ (by omega) (by omega) _ (by omega)]
        by_cases hik : i = k
        · subst hik; simp [μ]
        · have hne : (d + k.val) - d ≠ (m + i.val) - m := by
            have : i.val ≠ k.val := fun h => hik (Fin.ext h)
            omega
          rw [ite_eq_right hne, ite_eq_right hik, zero_mul]
      simp [hterm]
    have h3 : (∑ j : Fin d, lpJointMatrix A b c ⟨(m + m) + j.val, by omega⟩ ⟨d + k.val, by omega⟩ *
        s ⟨(m + m) + j.val, by omega⟩) = ∑ j : Fin d, A k j * sPos j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lpJointMatrix_row3_right A b c _ (by omega) (by omega) _ (by omega)]
      have hk_eq : (⟨d + k.val - d, by omega⟩ : Fin m) = k := by ext; simp
      have hj_eq : (⟨(m + m) + j.val - (m + m), by omega⟩ : Fin d) = j := by ext; simp
      rw [hk_eq, hj_eq]
    have h4 : (∑ j : Fin d, lpJointMatrix A b c ⟨((m + m) + d) + j.val, by omega⟩ ⟨d + k.val, by omega⟩ *
        s ⟨((m + m) + d) + j.val, by omega⟩) = -(∑ j : Fin d, A k j * sNeg j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lpJointMatrix_row4_right A b c _ (by omega) (by omega) _ (by omega), neg_mul]
      have hk_eq : (⟨d + k.val - d, by omega⟩ : Fin m) = k := by ext; simp
      have hj_eq : (⟨((m + m) + d) + j.val - ((m + m) + d), by omega⟩ : Fin d) = j := by ext; simp
      rw [hk_eq, hj_eq]
    have h5 : lpJointMatrix A b c ⟨((m + m) + d) + d, by omega⟩ ⟨d + k.val, by omega⟩ *
        s ⟨((m + m) + d) + d, by omega⟩ = b k * θ := by
      rw [lpJointMatrix_row5_right A b c _ rfl _ (by omega)]
      have hk_eq : (⟨d + k.val - d, by omega⟩ : Fin m) = k := by ext; simp
      rw [hk_eq]
    rw [h1, h2, h3, h4, h5] at hcol
    have hAf : (A *ᵥ f) k = (∑ j : Fin d, A k j * sPos j) - (∑ j : Fin d, A k j * sNeg j) := by
      simp only [Matrix.mulVec, dotProduct, f, mul_sub, Finset.sum_sub_distrib]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAf]
    linarith
  have hneg : b ⬝ᵥ l + c ⬝ᵥ f < 0 := by
    simp only [dotProduct] at hRhsNeg
    rw [hsplit_rows] at hRhsNeg
    have h1 : (∑ i : Fin m, lpJointRHS b c ⟨i.val, by omega⟩ * s ⟨i.val, by omega⟩) = b ⬝ᵥ l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lpJointRHS_row1 b c _ i.isLt]
    have h2 : (∑ i : Fin m, lpJointRHS b c ⟨m + i.val, by omega⟩ * s ⟨m + i.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lpJointRHS_row2 b c _ (by omega) (by omega), zero_mul]
    have h3 : (∑ j : Fin d, lpJointRHS b c ⟨(m + m) + j.val, by omega⟩ *
        s ⟨(m + m) + j.val, by omega⟩) = ∑ j : Fin d, c j * sPos j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lpJointRHS_row3 b c _ (by omega) (by omega)]
      have hj_eq : (⟨(m + m) + j.val - (m + m), by omega⟩ : Fin d) = j := by ext; simp
      rw [hj_eq]
    have h4 : (∑ j : Fin d, lpJointRHS b c ⟨((m + m) + d) + j.val, by omega⟩ *
        s ⟨((m + m) + d) + j.val, by omega⟩) = -(∑ j : Fin d, c j * sNeg j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lpJointRHS_row4 b c _ (by omega) (by omega), neg_mul]
      have hj_eq : (⟨((m + m) + d) + j.val - ((m + m) + d), by omega⟩ : Fin d) = j := by ext; simp
      rw [hj_eq]
    have h5 : lpJointRHS b c ⟨((m + m) + d) + d, by omega⟩ *
        s ⟨((m + m) + d) + d, by omega⟩ = 0 := by
      rw [lpJointRHS_row5 b c _ rfl, zero_mul]
    rw [h1, h2, h3, h4, h5] at hRhsNeg
    have hcf : c ⬝ᵥ f = (∑ j : Fin d, c j * sPos j) - (∑ j : Fin d, c j * sNeg j) := by
      simp only [dotProduct, f, mul_sub, Finset.sum_sub_distrib]

    linarith
  have hprod : l ⬝ᵥ μ = θ * (b ⬝ᵥ l + c ⬝ᵥ f) := by
    rw [← hprimal, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdual,
      smul_dotProduct, dotProduct_smul, dotProduct_comm l b, smul_eq_mul, smul_eq_mul]
    ring
  have hθ0 : θ = 0 := by
    by_contra hne
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nonneg (Ne.symm hne)
    have hlt : θ * (b ⬝ᵥ l + c ⬝ᵥ f) < 0 := mul_neg_of_pos_of_neg hθ_pos hneg
    have hge : 0 ≤ l ⬝ᵥ μ := dotProduct_nonneg_of_nonneg hl_nonneg hμ_nonneg
    linarith
  rw [hθ0, zero_smul] at hdual hprimal
  rw [add_zero] at hprimal
  have hbl_nonneg : 0 ≤ b ⬝ᵥ l := by
    simpa only [zero_dotProduct] using lp_weak_duality hx₀ hl_nonneg hdual
  have hcf_neg : c ⬝ᵥ f < 0 := by linarith
  let w := lpJointRayDir s
  have hw_eq : w = -f := by
    funext j
    simp [w, lpJointRayDir, f, sPos, sNeg]
  have hcw_pos : 0 < c ⬝ᵥ w := by
    rw [hw_eq, dotProduct_neg]
    linarith
  have hAw_nonpos : A *ᵥ w ≤ 0 := by
    rw [hw_eq, Matrix.mulVec_neg, hprimal]
    exact fun i => neg_nonpos.mpr (hμ_nonneg i)
  refine ⟨hcw_pos, ?_, ?_⟩
  · rw [Matrix.mulVec_smul]
    exact fun i => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcw_pos.le) (hAw_nonpos i)
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hcw_pos.ne']

/-- Polynomial bit-length bound for the assembled joint primal-dual LP tape over `ℚ`. -/
theorem totalBits_lpJoint_le {m d : Nat} (_hm : 0 < m) (_hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ) :
    totalBits (lpInput (lpJointMatrix A b c) (lpJointRHS b c)) ≤
      polyBound 16 3 (totalBits (lpOptInput A b c)) := by
  let T := totalBits (lpOptInput A b c)
  let M_j := (((m + m) + d) + d) + 1
  let D_j := d + m
  have hmd_le_len : m + d ≤ (lpOptInput A b c).length := by
    rw [lpOptInput_length]; omega
  have hmd_le_T : m + d ≤ T := hmd_le_len.trans (entry_count_le_totalBits (lpOptInput A b c))
  have hA_bits (k : Fin m) (j : Fin d) : ratBits (A k j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lpOptInput_getElem?_A A b c k.isLt j.isLt))
  have hb_bits (k : Fin m) : ratBits (b k) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lpOptInput_getElem?_b A b c k.isLt))
  have hc_bits (j : Fin d) : ratBits (c j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lpOptInput_getElem?_c A b c j.isLt))
  have hentry : ∀ q ∈ lpInput (lpJointMatrix A b c) (lpJointRHS b c), ratBits q ≤ T + 3 := by
    intro q hq
    unfold lpInput at hq
    rcases List.mem_append.mp hq with hM | hrhs
    · unfold matrixEntries at hM
      rcases List.mem_flatten.mp hM with ⟨rowL, hrowL, hq_row⟩
      rcases List.mem_ofFn.mp hrowL with ⟨r, rfl⟩
      rcases List.mem_ofFn.mp hq_row with ⟨col, rfl⟩
      unfold lpJointMatrix
      simp only [Matrix.of_apply]
      split_ifs with hr1 hc1 hr2 hc2 hdiag hr3 hc3 hr4 hc4 hc5
      · exact (hA_bits _ _).trans (Nat.le_add_right T 3)
      · rw [ratBits_zero]; omega
      · rw [ratBits_zero]; omega
      · rw [ratBits_neg_one]; omega
      · rw [ratBits_zero]; omega
      · rw [ratBits_zero]; omega
      · exact (hA_bits _ _).trans (Nat.le_add_right T 3)
      · rw [ratBits_zero]; omega
      · rw [ratBits_neg]; exact (hA_bits _ _).trans (Nat.le_add_right T 3)
      · rw [ratBits_neg]; exact (hc_bits _).trans (Nat.le_add_right T 3)
      · exact (hb_bits _).trans (Nat.le_add_right T 3)
    · rcases List.mem_ofFn.mp hrhs with ⟨r, rfl⟩
      unfold lpJointRHS
      split_ifs
      · exact (hb_bits _).trans (Nat.le_add_right T 3)
      · rw [ratBits_zero]; omega
      · exact (hc_bits _).trans (Nat.le_add_right T 3)
      · rw [ratBits_neg]; exact (hc_bits _).trans (Nat.le_add_right T 3)
      · rw [ratBits_zero]; omega
  have hsum_list : ∀ {xs : List Nat} {B : Nat}, (∀ x ∈ xs, x ≤ B) → xs.sum ≤ xs.length * B := by
    intro xs B h
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := h a (List.mem_cons_self ..)
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega
  have hsum : totalBits (lpInput (lpJointMatrix A b c) (lpJointRHS b c)) ≤
      (M_j * D_j + M_j) * (T + 3) := by
    unfold totalBits
    have hmap : ∀ x ∈ (lpInput (lpJointMatrix A b c) (lpJointRHS b c)).map ratBits,
        x ≤ T + 3 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact hentry q hq
    simpa [List.length_map, lpInput_length, M_j, D_j] using hsum_list hmap
  have hMj_le : M_j ≤ 2 * (T + 1) := by dsimp [M_j]; omega
  have hDj1_le : D_j + 1 ≤ T + 1 := by dsimp [D_j]; omega
  have hlen_le : M_j * D_j + M_j ≤ 4 * (T + 1) ^ 2 := by
    calc
      M_j * D_j + M_j = M_j * (D_j + 1) := by ring
      _ ≤ (2 * (T + 1)) * (T + 1) := Nat.mul_le_mul hMj_le hDj1_le
      _ ≤ 4 * (T + 1) ^ 2 := by nlinarith
  have hT3 : T + 3 ≤ 4 * (T + 1) := by omega
  calc
    totalBits (lpInput (lpJointMatrix A b c) (lpJointRHS b c))
      ≤ (M_j * D_j + M_j) * (T + 3) := hsum
    _ ≤ (4 * (T + 1) ^ 2) * (4 * (T + 1)) := Nat.mul_le_mul hlen_le hT3
    _ = polyBound 16 3 T := by unfold polyBound; ring

end JointPrimalDual

/-! ## Odd-Bank Caller Frame, Initial LP Assembly, and Footprint-Driven Even-Bank Reset -/

section OptFrameBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem step_addrCopy_opt {P : K → Prop} (dst src : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrCopy dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src), Block.Eval.op_addrCopy s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_addrConst_opt {P : K → Prop} (dst val : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrConst dst val)) s 1 t ∧
      t.data = s.data ∧ t.index dst = val ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst val, Block.Eval.op_addrConst s dst val hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_incr_opt {P : K → Prop} (dst src : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.incr dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src + 1 ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src + 1), Block.Eval.op_incr s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

/-- Odd caller frame state for `compileLPOptimization`, storing `(m, d)` and all derived block
offsets in odd index registers `11 .. 29, 41 .. 49` and `lpOptInput A b c` in odd scalar registers
`(2 * L₀ + 11) + 2 * j` (`L₀ = m * d + m + d`). -/
structure LPOptFrameState {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (c : Fin d → K) (P : K → Prop) (t : Memory K) : Prop where
  allData : t.AllData P
  dataZero3 : t.data 3 = 0
  indexZero3 : t.index 3 = 0
  idxM : t.index 11 = m
  idxD : t.index 13 = d
  idxMD : t.index 15 = m * d
  idxLP : t.index 17 = m * d + m
  idxL0 : t.index 19 = m * d + m + d
  idxBaseOdd : t.index 21 = 2 * (m * d + m + d) + 11
  idxX0Odd : t.index 23 = (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 10
  idxOutOdd : t.index 25 = (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 2 * d + 20
  idxDJoint : t.index 27 = d + m
  idxMJoint : t.index 29 = (((m + m) + d) + d) + 1
  idx2M : t.index 41 = m + m
  idx2MD : t.index 43 = (m + m) + d
  idx2M2D : t.index 45 = ((m + m) + d) + d
  idxDM1 : t.index 47 = (d + m) + 1
  idx2D : t.index 49 = d + d
  savedTape : ∀ j < m * d + m + d,
    t.data ((2 * (m * d + m + d) + 11) + 2 * j) =
      (start [m, d] (lpOptInput A b c)).data j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LPOptFrameState.preserve_scratch {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {c : Fin d → K} {P Q : K → Prop} {s t : Memory K}
    (hs : LPOptFrameState A b c P s) (hall : t.AllData Q)
    (hd : ∀ i, i % 2 = 1 → i ≠ 1 → i ≠ 5 → i ≠ 7 → i ≠ 9 → t.data i = s.data i)
    (hi : ∀ r, r % 2 = 1 → r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 31 → r ≠ 33 → r ≠ 35 → r ≠ 37 → r ≠ 39 →
      t.index r = s.index r) :
    LPOptFrameState A b c Q t :=
  { allData := hall
    dataZero3 := (hd 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hs.dataZero3
    indexZero3 := (hi 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.indexZero3
    idxM := (hi 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxM
    idxD := (hi 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxD
    idxMD := (hi 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxMD
    idxLP := (hi 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxLP
    idxL0 := (hi 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxL0
    idxBaseOdd := (hi 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxBaseOdd
    idxX0Odd := (hi 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxX0Odd
    idxOutOdd := (hi 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxOutOdd
    idxDJoint := (hi 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxDJoint
    idxMJoint := (hi 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxMJoint
    idx2M := (hi 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idx2M
    idx2MD := (hi 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idx2MD
    idx2M2D := (hi 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idx2M2D
    idxDM1 := (hi 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idxDM1
    idx2D := (hi 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hs.idx2D
    savedTape := fun j hj =>
      (hd _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hs.savedTape j hj) }

/-- Invariant recording that `x₀ : Fin d → K` is saved at `x0Odd + 2 * j` (`x0Odd = s.index 23`). -/
def SavedOptX0 {d : Nat} (x₀ : Fin d → K) (s : Memory K) : Prop :=
  ∀ (j : Nat) (hj : j < d), s.data (s.index 23 + 2 * j) = x₀ ⟨j, hj⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem SavedOptX0.of_odd_preserve {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {c x₀ : Fin d → K} {P Q : K → Prop} {s t : Memory K}
    (hs : LPOptFrameState A b c P s) (ht : LPOptFrameState A b c Q t)
    (hx0 : SavedOptX0 x₀ s)
    (hd : ∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → idx ≠ 7 → idx ≠ 9 →
      t.data idx = s.data idx) :
    SavedOptX0 x₀ t := by
  intro j hj
  rw [ht.idxX0Odd]
  have hx := hx0 j hj
  rw [hs.idxX0Odd] at hx
  rw [hd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hx]

private theorem addConstBlock_eval {P : K → Prop} (n dst : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (addConstBlock n dst) s n t ∧
      t.data = s.data ∧ t.index dst = s.index dst + n ∧
      ∀ r, r ≠ dst → t.index r = s.index r := by
  induction n generalizing s with
  | zero => exact ⟨s, .skip hs, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    let s₁ := s.putIndex dst (s.index dst + 1)
    have h1 := Block.Eval.op_incr (safe := Memory.AllData P) s dst dst hs hs
    obtain ⟨t, hrest, hdat, hdst, hoth⟩ := ih s₁ hs
    refine ⟨t, by simpa [addConstBlock, Nat.add_comm 1 n] using h1.seq hrest,
      hdat, ?_, fun r hr => (hoth r hr).trans (by simp [s₁, hr])⟩
    rw [hdst]; simp [s₁]; omega

private theorem opt_L0_le_S2 (m d : Nat) :
    m * d + m + d ≤ (m + d + 1) ^ 2 := by
  nlinarith

private theorem opt_one_le_S2 (m d : Nat) :
    1 ≤ (m + d + 1) ^ 2 :=
  Nat.one_le_pow 2 (m + d + 1) (by omega)

private theorem opt_m_le_S2 (m d : Nat) :
    m ≤ (m + d + 1) ^ 2 := by
  rw [pow_two]; nlinarith

private theorem opt_d_le_S2 (m d : Nat) :
    d ≤ (m + d + 1) ^ 2 := by
  rw [pow_two]; nlinarith

private theorem opt_mul_step_le_S2 (m d : Nat) :
    m * (d * 4 + 5) + 3 ≤ 9 * (m + d + 1) ^ 2 := by
  rw [pow_two]; nlinarith

def initLPOptDimsPart1 : Block :=
  .seq (.op (.addrConst 3 0))
  (.seq (.op (.addrCopy 11 0))
  (.seq (.op (.addrCopy 13 1))
  (.seq (Frame.addrMul 15 11 13 5 7)
  (.seq (.op (.addrCopy 17 15))
  (.seq (Frame.addrAdd 17 11 5)
  (.seq (.op (.addrCopy 19 17))
  (.seq (Frame.addrAdd 19 13 5)
  (.seq (Frame.addrDouble 21 19 5)
    (addConstBlock 11 21)))))))))

private theorem initLPOptDimsPart1_correct {P : K → Prop} {m d : Nat}
    (s₀ : Memory K) (hm : s₀.index 0 = m) (hd : s₀.index 1 = d)
    (hs₀ : s₀.AllData P) :
    ∃ s11 k, k ≤ polyBound 50 2 (m + d) ∧
      Block.Eval (Memory.AllData P) initLPOptDimsPart1 s₀ k s11 ∧
      s11.data = s₀.data ∧
      s11.index 3 = 0 ∧
      s11.index 11 = m ∧
      s11.index 13 = d ∧
      s11.index 15 = m * d ∧
      s11.index 17 = m * d + m ∧
      s11.index 19 = m * d + m + d ∧
      s11.index 21 = 2 * (m * d + m + d) + 11 ∧
      (∀ r, r ≠ 3 → r ≠ 5 → r ≠ 7 → r ≠ 11 → r ≠ 13 → r ≠ 15 → r ≠ 17 → r ≠ 19 → r ≠ 21 →
        s11.index r = s₀.index r) := by
  obtain ⟨s1, e1, hd1, hi3_1, ho1⟩ := step_addrConst_opt 3 0 s₀ hs₀
  obtain ⟨s3, e3, hd3, hi11_3, ho3⟩ := step_addrCopy_opt 11 0 s1 e1.safe_end
  rw [ho1 0 (by decide), hm] at hi11_3
  obtain ⟨s4, e4, hd4, hi13_4, ho4⟩ := step_addrCopy_opt 13 1 s3 e3.safe_end
  rw [ho3 1 (by decide), ho1 1 (by decide), hd] at hi13_4
  have hs4_11 : s4.index 11 = m := (ho4 11 (by decide)).trans hi11_3
  obtain ⟨s5, k5, hk5, e5, hd5, hi15_5, ho5⟩ :=
    Frame.addrMul_correct (dst := 15) (a := 11) (b := 13) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s4 e4.safe_end
  rw [hs4_11, hi13_4] at hk5 hi15_5
  obtain ⟨s6, e6, hd6, hi17_6, ho6⟩ := step_addrCopy_opt 17 15 s5 e5.safe_end
  rw [hi15_5] at hi17_6
  have hs6_11 : s6.index 11 = m :=
    (ho6 11 (by decide)).trans ((ho5 11 (by decide) (by decide) (by decide)).trans hs4_11)
  obtain ⟨s7, k7, hk7, e7, hd7, hi17_7, ho7⟩ :=
    Frame.addrAdd_correct (dst := 17) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) s6 e6.safe_end
  rw [hs6_11] at hk7; rw [hi17_6, hs6_11] at hi17_7
  obtain ⟨s8, e8, hd8, hi19_8, ho8⟩ := step_addrCopy_opt 19 17 s7 e7.safe_end
  rw [hi17_7] at hi19_8
  have hs8_13 : s8.index 13 = d := by
    rw [ho8 13 (by decide), ho7 13 (by decide) (by decide), ho6 13 (by decide),
      ho5 13 (by decide) (by decide) (by decide), hi13_4]
  obtain ⟨s9, k9, hk9, e9, hd9, hi19_9, ho9⟩ :=
    Frame.addrAdd_correct (dst := 19) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) s8 e8.safe_end
  rw [hs8_13] at hk9; rw [hi19_8, hs8_13] at hi19_9
  obtain ⟨s10, k10, hk10, e10, hd10, hi21_10, ho10⟩ :=
    Frame.addrDouble_correct (dst := 21) (src := 19) (tmp := 5)
      (by decide) (by decide) (by decide) s9 e9.safe_end
  rw [hi19_9] at hk10 hi21_10
  obtain ⟨s11, e11, hd11, hi21_11, ho11⟩ := addConstBlock_eval 11 21 s10 e10.safe_end
  rw [hi21_10] at hi21_11
  have hdata : s11.data = s₀.data := by
    rw [hd11, hd10, hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd1]
  have heval11 : Block.Eval (Memory.AllData P) initLPOptDimsPart1 s₀
      (1 + (1 + (1 + (k5 + (1 + (k7 + (1 + (k9 + (k10 + 11))))))))) s11 :=
    e1.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq e11))))))))
  refine ⟨s11, 1 + (1 + (1 + (k5 + (1 + (k7 + (1 + (k9 + (k10 + 11)))))))), ?_,
    heval11, hdata, ?_, ?_, ?_, ?_, ?_, ?_, hi21_11, ?_⟩
  · have hS1 := opt_one_le_S2 m d
    have hL := opt_L0_le_S2 m d
    have hm_le := opt_m_le_S2 m d
    have hd_le := opt_d_le_S2 m d
    have hk5' : k5 ≤ 9 * (m + d + 1) ^ 2 := hk5.trans (opt_mul_step_le_S2 m d)
    unfold polyBound
    linarith only [hk5', hk7, hk9, hk10, hL, hm_le, hd_le, hS1]
  · rw [ho11 3 (by decide), ho10 3 (by decide) (by decide), ho9 3 (by decide) (by decide),
      ho8 3 (by decide), ho7 3 (by decide) (by decide), ho6 3 (by decide),
      ho5 3 (by decide) (by decide) (by decide), ho4 3 (by decide), ho3 3 (by decide), hi3_1]
  · rw [ho11 11 (by decide), ho10 11 (by decide) (by decide), ho9 11 (by decide) (by decide),
      ho8 11 (by decide), ho7 11 (by decide) (by decide), hs6_11]
  · rw [ho11 13 (by decide), ho10 13 (by decide) (by decide), ho9 13 (by decide) (by decide),
      hs8_13]
  · rw [ho11 15 (by decide), ho10 15 (by decide) (by decide), ho9 15 (by decide) (by decide),
      ho8 15 (by decide), ho7 15 (by decide) (by decide), ho6 15 (by decide), hi15_5]
  · rw [ho11 17 (by decide), ho10 17 (by decide) (by decide), ho9 17 (by decide) (by decide),
      ho8 17 (by decide), hi17_7]
  · rw [ho11 19 (by decide), ho10 19 (by decide) (by decide), hi19_9]
  · intro r h3 h5 h7 h11 h13 h15 h17 h19 h21
    rw [ho11 r h21, ho10 r h21 h5, ho9 r h19 h5, ho8 r h19, ho7 r h17 h5, ho6 r h17,
      ho5 r h15 h5 h7, ho4 r h13, ho3 r h11, ho1 r h3]

def initLPOptDimsPart2a : Block :=
  .seq (Frame.addrDouble 39 19 5)
  (.seq (.op (.addrCopy 23 21))
  (.seq (Frame.addrAdd 23 39 5)
  (.seq (addConstBlock 10 23)
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (.op (.addrCopy 25 23))
  (.seq (Frame.addrAdd 25 39 5)
  (.seq (addConstBlock 10 25)
  (.seq (.op (.addrCopy 27 13))
    (Frame.addrAdd 27 11 5)))))))))

private theorem initLPOptDimsPart2a_correct {P : K → Prop} {m d : Nat}
    (s11 : Memory K) (hs11 : s11.AllData P)
    (hi11 : s11.index 11 = m) (hi13 : s11.index 13 = d)
    (hi19 : s11.index 19 = m * d + m + d)
    (hi21 : s11.index 21 = 2 * (m * d + m + d) + 11) :
    ∃ a10 k, k ≤ polyBound 70 2 (m + d) ∧
      Block.Eval (Memory.AllData P) initLPOptDimsPart2a s11 k a10 ∧
      a10.data = s11.data ∧
      a10.index 23 = (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 10 ∧
      a10.index 25 = (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 2 * d + 20 ∧
      a10.index 27 = d + m ∧
      (∀ r, r ≠ 5 → r ≠ 23 → r ≠ 25 → r ≠ 27 → r ≠ 39 → a10.index r = s11.index r) := by
  obtain ⟨a1, k1, hk1, e1, hd1, hi39_1, ho1⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 19) (tmp := 5)
      (by decide) (by decide) (by decide) s11 hs11
  rw [hi19] at hk1 hi39_1
  obtain ⟨a2, e2, hd2, hi23_2, ho2⟩ := step_addrCopy_opt 23 21 a1 e1.safe_end
  rw [ho1 21 (by decide) (by decide), hi21] at hi23_2
  have ha2_39 : a2.index 39 = 2 * (m * d + m + d) := (ho2 39 (by decide)).trans hi39_1
  obtain ⟨a3, k3, hk3, e3, hd3, hi23_3, ho3⟩ :=
    Frame.addrAdd_correct (dst := 23) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) a2 e2.safe_end
  rw [ha2_39] at hk3; rw [hi23_2, ha2_39] at hi23_3
  obtain ⟨a4, e4, hd4, hi23_4, ho4⟩ := addConstBlock_eval 10 23 a3 e3.safe_end
  rw [hi23_3] at hi23_4
  have ha4_13 : a4.index 13 = d := by
    rw [ho4 13 (by decide), ho3 13 (by decide) (by decide), ho2 13 (by decide),
      ho1 13 (by decide) (by decide), hi13]
  obtain ⟨a5, k5, hk5, e5, hd5, hi39_5, ho5⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) a4 e4.safe_end
  rw [ha4_13] at hk5 hi39_5
  obtain ⟨a6, e6, hd6, hi25_6, ho6⟩ := step_addrCopy_opt 25 23 a5 e5.safe_end
  rw [ho5 23 (by decide) (by decide), hi23_4] at hi25_6
  have ha6_39 : a6.index 39 = 2 * d := (ho6 39 (by decide)).trans hi39_5
  obtain ⟨a7, k7, hk7, e7, hd7, hi25_7, ho7⟩ :=
    Frame.addrAdd_correct (dst := 25) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) a6 e6.safe_end
  rw [ha6_39] at hk7; rw [hi25_6, ha6_39] at hi25_7
  obtain ⟨a8, e8, hd8, hi25_8, ho8⟩ := addConstBlock_eval 10 25 a7 e7.safe_end
  rw [hi25_7] at hi25_8
  have ha8_11 : a8.index 11 = m := by
    rw [ho8 11 (by decide), ho7 11 (by decide) (by decide), ho6 11 (by decide),
      ho5 11 (by decide) (by decide), ho4 11 (by decide), ho3 11 (by decide) (by decide),
      ho2 11 (by decide), ho1 11 (by decide) (by decide), hi11]
  have ha8_13 : a8.index 13 = d := by
    rw [ho8 13 (by decide), ho7 13 (by decide) (by decide), ho6 13 (by decide),
      ho5 13 (by decide) (by decide), ha4_13]
  obtain ⟨a9, e9, hd9, hi27_9, ho9⟩ := step_addrCopy_opt 27 13 a8 e8.safe_end
  rw [ha8_13] at hi27_9
  have ha9_11 : a9.index 11 = m := (ho9 11 (by decide)).trans ha8_11
  obtain ⟨a10, k10, hk10, e10, hd10, hi27_10, ho10⟩ :=
    Frame.addrAdd_correct (dst := 27) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) a9 e9.safe_end
  rw [ha9_11] at hk10; rw [hi27_9, ha9_11] at hi27_10
  have hdata : a10.data = s11.data := by
    rw [hd10, hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1]
  have heval : Block.Eval (Memory.AllData P) initLPOptDimsPart2a s11
      (k1 + (1 + (k3 + (10 + (k5 + (1 + (k7 + (10 + (1 + k10))))))))) a10 :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10))))))))
  refine ⟨a10, k1 + (1 + (k3 + (10 + (k5 + (1 + (k7 + (10 + (1 + k10)))))))), ?_,
    heval, hdata, ?_, ?_, hi27_10, ?_⟩
  · have hS1 := opt_one_le_S2 m d
    have hL := opt_L0_le_S2 m d
    have hm_le := opt_m_le_S2 m d
    have hd_le := opt_d_le_S2 m d
    unfold polyBound
    linarith only [hk1, hk3, hk5, hk7, hk10, hL, hm_le, hd_le, hS1]
  · rw [ho10 23 (by decide) (by decide), ho9 23 (by decide), ho8 23 (by decide),
      ho7 23 (by decide) (by decide), ho6 23 (by decide), ho5 23 (by decide) (by decide), hi23_4]
  · rw [ho10 25 (by decide) (by decide), ho9 25 (by decide), hi25_8]; omega
  · intro r h5 h23 h25 h27 h39
    rw [ho10 r h27 h5, ho9 r h27, ho8 r h25, ho7 r h25 h5, ho6 r h25,
      ho5 r h39 h5, ho4 r h23, ho3 r h23 h5, ho2 r h23, ho1 r h39 h5]

def initLPOptDimsPart2b : Block :=
  .seq (.op (.incr 47 27))
  (.seq (.op (.addrCopy 49 13))
  (.seq (Frame.addrAdd 49 13 5)
  (.seq (.op (.addrCopy 41 11))
  (.seq (Frame.addrAdd 41 11 5)
  (.seq (.op (.addrCopy 43 41))
  (.seq (Frame.addrAdd 43 13 5)
  (.seq (.op (.addrCopy 45 43))
  (.seq (Frame.addrAdd 45 13 5)
    (.op (.incr 29 45))))))))))

private theorem initLPOptDimsPart2b_correct {P : K → Prop} {m d : Nat}
    (a10 : Memory K) (ha10 : a10.AllData P)
    (hi11 : a10.index 11 = m) (hi13 : a10.index 13 = d)
    (hi27 : a10.index 27 = d + m) :
    ∃ a20 k, k ≤ polyBound 60 2 (m + d) ∧
      Block.Eval (Memory.AllData P) initLPOptDimsPart2b a10 k a20 ∧
      a20.data = a10.data ∧
      a20.index 29 = (((m + m) + d) + d) + 1 ∧
      a20.index 41 = m + m ∧
      a20.index 43 = (m + m) + d ∧
      a20.index 45 = ((m + m) + d) + d ∧
      a20.index 47 = (d + m) + 1 ∧
      a20.index 49 = d + d ∧
      (∀ r, r ≠ 5 → r ≠ 29 → r ≠ 41 → r ≠ 43 → r ≠ 45 → r ≠ 47 → r ≠ 49 →
        a20.index r = a10.index r) := by
  obtain ⟨a11, e11, hd11, hi47_11, ho11⟩ := step_incr_opt 47 27 a10 ha10
  rw [hi27] at hi47_11
  have ha11_13 : a11.index 13 = d := (ho11 13 (by decide)).trans hi13
  obtain ⟨a12, e12, hd12, hi49_12, ho12⟩ := step_addrCopy_opt 49 13 a11 e11.safe_end
  rw [ha11_13] at hi49_12
  have ha12_13 : a12.index 13 = d := (ho12 13 (by decide)).trans ha11_13
  obtain ⟨a13, k13, hk13, e13, hd13, hi49_13, ho13⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) a12 e12.safe_end
  rw [ha12_13] at hk13; rw [hi49_12, ha12_13] at hi49_13
  have ha13_11 : a13.index 11 = m := by
    rw [ho13 11 (by decide) (by decide), ho12 11 (by decide), ho11 11 (by decide), hi11]
  have ha13_13 : a13.index 13 = d := (ho13 13 (by decide) (by decide)).trans ha12_13
  obtain ⟨a14, e14, hd14, hi41_14, ho14⟩ := step_addrCopy_opt 41 11 a13 e13.safe_end
  rw [ha13_11] at hi41_14
  have ha14_11 : a14.index 11 = m := (ho14 11 (by decide)).trans ha13_11
  obtain ⟨a15, k15, hk15, e15, hd15, hi41_15, ho15⟩ :=
    Frame.addrAdd_correct (dst := 41) (addend := 11) (tmp := 5)
      (by decide) (by decide) (by decide) a14 e14.safe_end
  rw [ha14_11] at hk15; rw [hi41_14, ha14_11] at hi41_15
  obtain ⟨a16, e16, hd16, hi43_16, ho16⟩ := step_addrCopy_opt 43 41 a15 e15.safe_end
  rw [hi41_15] at hi43_16
  have ha16_13 : a16.index 13 = d := by
    rw [ho16 13 (by decide), ho15 13 (by decide) (by decide), ho14 13 (by decide), ha13_13]
  obtain ⟨a17, k17, hk17, e17, hd17, hi43_17, ho17⟩ :=
    Frame.addrAdd_correct (dst := 43) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) a16 e16.safe_end
  rw [ha16_13] at hk17; rw [hi43_16, ha16_13] at hi43_17
  obtain ⟨a18, e18, hd18, hi45_18, ho18⟩ := step_addrCopy_opt 45 43 a17 e17.safe_end
  rw [hi43_17] at hi45_18
  have ha18_13 : a18.index 13 = d :=
    (ho18 13 (by decide)).trans ((ho17 13 (by decide) (by decide)).trans ha16_13)
  obtain ⟨a19, k19, hk19, e19, hd19, hi45_19, ho19⟩ :=
    Frame.addrAdd_correct (dst := 45) (addend := 13) (tmp := 5)
      (by decide) (by decide) (by decide) a18 e18.safe_end
  rw [ha18_13] at hk19; rw [hi45_18, ha18_13] at hi45_19
  obtain ⟨a20, e20, hd20, hi29_20, ho20⟩ := step_incr_opt 29 45 a19 e19.safe_end
  rw [hi45_19] at hi29_20
  have hdata : a20.data = a10.data := by
    rw [hd20, hd19, hd18, hd17, hd16, hd15, hd14, hd13, hd12, hd11]
  have heval : Block.Eval (Memory.AllData P) initLPOptDimsPart2b a10
      (1 + (1 + (k13 + (1 + (k15 + (1 + (k17 + (1 + (k19 + 1))))))))) a20 :=
    e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq e20))))))))
  refine ⟨a20, 1 + (1 + (k13 + (1 + (k15 + (1 + (k17 + (1 + (k19 + 1)))))))), ?_,
    heval, hdata, hi29_20, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hS1 := opt_one_le_S2 m d
    have hm_le := opt_m_le_S2 m d
    have hd_le := opt_d_le_S2 m d
    unfold polyBound
    linarith only [hk13, hk15, hk17, hk19, hm_le, hd_le, hS1]
  · rw [ho20 41 (by decide), ho19 41 (by decide) (by decide), ho18 41 (by decide),
      ho17 41 (by decide) (by decide), ho16 41 (by decide), hi41_15]
  · rw [ho20 43 (by decide), ho19 43 (by decide) (by decide), ho18 43 (by decide), hi43_17]
  · rw [ho20 45 (by decide), hi45_19]
  · rw [ho20 47 (by decide), ho19 47 (by decide) (by decide), ho18 47 (by decide),
      ho17 47 (by decide) (by decide), ho16 47 (by decide), ho15 47 (by decide) (by decide),
      ho14 47 (by decide), ho13 47 (by decide) (by decide), ho12 47 (by decide), hi47_11]
  · rw [ho20 49 (by decide), ho19 49 (by decide) (by decide), ho18 49 (by decide),
      ho17 49 (by decide) (by decide), ho16 49 (by decide), ho15 49 (by decide) (by decide),
      ho14 49 (by decide), hi49_13]
  · intro r h5 h29 h41 h43 h45 h47 h49
    rw [ho20 r h29, ho19 r h45 h5, ho18 r h45, ho17 r h43 h5, ho16 r h43, ho15 r h41 h5,
      ho14 r h41, ho13 r h49 h5, ho12 r h49, ho11 r h47]

def initLPOptDimsPart2 : Block :=
  .seq initLPOptDimsPart2a initLPOptDimsPart2b

private theorem initLPOptDimsPart2_correct {P : K → Prop} {m d : Nat}
    (s11 : Memory K) (hs11 : s11.AllData P)
    (hi11 : s11.index 11 = m) (hi13 : s11.index 13 = d)
    (hi19 : s11.index 19 = m * d + m + d)
    (hi21 : s11.index 21 = 2 * (m * d + m + d) + 11) :
    ∃ s31 k, k ≤ polyBound 130 2 (m + d) ∧
      Block.Eval (Memory.AllData P) initLPOptDimsPart2 s11 k s31 ∧
      s31.data = s11.data ∧
      s31.index 23 = (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 10 ∧
      s31.index 25 = (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 2 * d + 20 ∧
      s31.index 27 = d + m ∧
      s31.index 29 = (((m + m) + d) + d) + 1 ∧
      s31.index 41 = m + m ∧
      s31.index 43 = (m + m) + d ∧
      s31.index 45 = ((m + m) + d) + d ∧
      s31.index 47 = (d + m) + 1 ∧
      s31.index 49 = d + d ∧
      (∀ r, r ≠ 5 → r ≠ 23 → r ≠ 25 → r ≠ 27 → r ≠ 29 → r ≠ 39 →
        r ≠ 41 → r ≠ 43 → r ≠ 45 → r ≠ 47 → r ≠ 49 → s31.index r = s11.index r) := by
  obtain ⟨a10, ka, hka, ea, hda, hi23, hi25, hi27, hoa⟩ :=
    initLPOptDimsPart2a_correct s11 hs11 hi11 hi13 hi19 hi21
  have ha10_11 : a10.index 11 = m :=
    (hoa 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi11
  have ha10_13 : a10.index 13 = d :=
    (hoa 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi13
  obtain ⟨a20, kb, hkb, eb, hdb, hi29, hi41, hi43, hi45, hi47, hi49, hob⟩ :=
    initLPOptDimsPart2b_correct a10 ea.safe_end ha10_11 ha10_13 hi27
  refine ⟨a20, ka + kb, ?_, ea.seq eb, hdb.trans hda,
    (hob 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hi23,
    (hob 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hi25,
    (hob 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hi27,
    hi29, hi41, hi43, hi45, hi47, hi49,
    fun r h5 h23 h25 h27 h29 h39 h41 h43 h45 h47 h49 =>
      (hob r h5 h29 h41 h43 h45 h47 h49).trans (hoa r h5 h23 h25 h27 h39)⟩
  unfold polyBound at hka hkb ⊢
  linarith only [hka, hkb]

/-- Initialize the odd frame registers `11 .. 29, 41 .. 49`, save `lpOptInput A b c` into strided
odd scalar registers, and clear the entire even scalar and address banks. -/
def initLPOptFrameBlock : Block :=
  .seq initLPOptDimsPart1
    (.seq initLPOptDimsPart2
      (.seq (Frame.saveTapeToOddBank 19 21)
        (.seq (.op (.addrCopy 39 23))
          (Frame.clearEvenBank 39))))

theorem initLPOptFrameBlock_correct {P : K → Prop} {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    (hP0 : P 0) (hs₀ : (start [m, d] (lpOptInput A b c)).memory.AllData P) :
    ∃ t k, k ≤ polyBound 450 2 (m + d) ∧
      Block.Eval (Memory.AllData P) initLPOptFrameBlock
        (start [m, d] (lpOptInput A b c)).memory k t ∧
      LPOptFrameState A b c P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) := by
  let s₀ := (start [m, d] (lpOptInput A b c)).memory
  obtain ⟨s11, kA, hkA, eA, hd11, _hi3, hi11, hi13, hi15, hi17, hi19, hi21, hoA⟩ :=
    initLPOptDimsPart1_correct (m := m) (d := d) s₀ rfl rfl hs₀
  obtain ⟨s31, kB, hkB, eB, hd31, hi23, hi25, hi27, hi29, hi41, hi43, hi45, hi47, hi49, hoB⟩ :=
    initLPOptDimsPart2_correct s11 eA.safe_end hi11 hi13 hi19 hi21
  have hs31_data : s31.data = s₀.data := hd31.trans hd11
  have hs31_19 : s31.index 19 = m * d + m + d :=
    (hoB 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi19
  have hs31_21 : s31.index 21 = 2 * (m * d + m + d) + 11 :=
    (hoB 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi21
  obtain ⟨s32, k32, hk32, e32, _, hsaved32, hfar32, ho32⟩ :=
    Frame.saveTapeToOddBank_correct (lenReg := 19) (baseReg := 21)
      (by decide) (by decide) (by decide) (by decide)
      s31 (by rw [hs31_19, hs31_21]; omega) hP0 eB.safe_end
  rw [hs31_19] at hk32
  rw [hs31_19, hs31_21] at hsaved32 hfar32
  obtain ⟨s33, e33, hd33, hi39_33, ho33⟩ := step_addrCopy_opt 39 23 s32 e32.safe_end
  rw [ho32 23 (by decide) (by decide), hi23] at hi39_33
  obtain ⟨t, k34, hk34, e34, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) s33 hP0 e33.safe_end
  rw [hi39_33] at hk34 heven_lt heven_ge
  have hkeepI (r : Nat) (hodd : r % 2 = 1) (h3 : r ≠ 3) (h5 : r ≠ 5) (h7 : r ≠ 7)
      (h39 : r ≠ 39) : t.index r = s31.index r := by
    rw [hoddI_t r hodd h3 h5 h7, ho33 r h39, ho32 r h5 h7]
  have hkeepA (r : Nat) (hodd : r % 2 = 1) (h3 : r ≠ 3) (h5 : r ≠ 5) (h7 : r ≠ 7)
      (h23 : r ≠ 23) (h25 : r ≠ 25) (h27 : r ≠ 27) (h29 : r ≠ 29) (h39 : r ≠ 39)
      (h41 : r ≠ 41) (h43 : r ≠ 43) (h45 : r ≠ 45) (h47 : r ≠ 47) (h49 : r ≠ 49) :
      t.index r = s11.index r :=
    (hkeepI r hodd h3 h5 h7 h39).trans
      (hoB r h5 h23 h25 h27 h29 h39 h41 h43 h45 h47 h49)
  have ht_frame : LPOptFrameState A b c P t :=
    { allData := e34.safe_end
      dataZero3 := hd3_t
      indexZero3 := hi3_t
      idxM := (hkeepA 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hi11
      idxD := (hkeepA 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hi13
      idxMD := (hkeepA 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hi15
      idxLP := (hkeepA 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hi17
      idxL0 := (hkeepA 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hi19
      idxBaseOdd := (hkeepA 21 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hi21
      idxX0Odd := (hkeepI 23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi23
      idxOutOdd := (hkeepI 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi25
      idxDJoint := (hkeepI 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi27
      idxMJoint := (hkeepI 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi29
      idx2M := (hkeepI 41 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi41
      idx2MD := (hkeepI 43 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi43
      idx2M2D := (hkeepI 45 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi45
      idxDM1 := (hkeepI 47 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi47
      idx2D := (hkeepI 49 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi49
      savedTape := fun j hj => by
        have hdecomp : (2 * (m * d + m + d) + 11) + 2 * j = 2 * ((m * d + m + d) + j + 5) + 1 := by
          omega
        rw [hdecomp, hoddD_t ((m * d + m + d) + j + 5) (by omega), hd33, ← hdecomp,
          hsaved32 j hj, hs31_data]
        rfl }
  have heven_all (i : Nat) : t.data (2 * i) = 0 ∧ t.index (2 * i) = 0 := by
    by_cases hlt : i < (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 10
    · exact heven_lt i hlt
    · obtain ⟨hd_eq, hi_eq⟩ := heven_ge i (Nat.le_of_not_lt hlt)
      refine ⟨?_, ?_⟩
      · rw [hd_eq, hd33, hfar32 (2 * i) (by omega), hs31_data]
        have hlen : (lpOptInput A b c).length = m * d + m + d := lpOptInput_length A b c
        have hnone : (lpOptInput A b c)[2 * i]? = none :=
          List.getElem?_eq_none (by rw [hlen]; omega)
        change ((lpOptInput A b c)[2 * i]?).getD 0 = 0
        simp [hnone]
      · rw [hi_eq, ho33 (2 * i) (by omega), ho32 (2 * i) (by omega) (by omega),
          hoB (2 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega),
          hoA (2 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]
        have hnone : ([m, d] : List Nat)[2 * i]? = none := List.getElem?_eq_none (by simp; omega)
        change (([m, d] : List Nat)[2 * i]?).getD 0 = 0
        simp [hnone]
  have hevalAll : Block.Eval (Memory.AllData P) initLPOptFrameBlock s₀
      (kA + (kB + (k32 + (1 + k34)))) t :=
    eA.seq (eB.seq (e32.seq (e33.seq e34)))
  refine ⟨t, kA + (kB + (k32 + (1 + k34))), ?_, hevalAll, ht_frame, heven_all⟩
  have hL := opt_L0_le_S2 m d
  have hS1 := opt_one_le_S2 m d
  unfold polyBound at hkA hkB ⊢
  linarith only [hkA, hkB, hk32, hk34, hL, hS1]

/-- Assemble `start [m, d] (lpInput A b)` into the even register bank prior to Call 1. -/
def assembleInitialLPForOpt : Block :=
  .seq (Frame.copyStrided2 21 3 17 false)
    (.seq (Frame.addrDouble 0 11 5)
      (Frame.addrDouble 2 13 5))

theorem assembleInitialLPForOpt_correct {P : K → Prop} {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    (s : Memory K) (hframe : LPOptFrameState A b c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 40 2 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleInitialLPForOpt s k t ∧
      LPOptFrameState A b c P t ∧
      Call.pack (start [m, d] (lpInput A b)).memory (Call.oddFrame t) = t := by
  obtain ⟨m1, k1, hk1, e1, hcp1, hrest1, ho1⟩ :=
    Frame.copyStrided2_correct (srcReg := 21) (dstReg := 3) (countReg := 17) (negate := false)
      (by decide) (by decide) (by decide) s
      (by rw [hframe.idxBaseOdd, hframe.indexZero3]; omega)
      (fun a _ => by rw [hframe.idxBaseOdd]; omega)
      (fun a _ => by rw [hframe.indexZero3]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hframe.allData
  rw [hframe.idxLP] at hk1 hcp1 hrest1
  rw [hframe.idxBaseOdd] at hcp1
  rw [hframe.indexZero3] at hcp1 hrest1
  have hm1_11 : m1.index 11 = m :=
    (ho1 11 (by decide) (by decide) (by decide)).trans hframe.idxM
  obtain ⟨m2, k2, hk2, e2, hd2, hi0_2, ho2⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_11] at hk2 hi0_2
  have hm2_13 : m2.index 13 = d :=
    (ho2 13 (by decide) (by decide)).trans
      ((ho1 13 (by decide) (by decide) (by decide)).trans hframe.idxD)
  obtain ⟨t, k3, hk3, e3, hd3, hi2_3, ho3⟩ :=
    Frame.addrDouble_correct (dst := 2) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_13] at hk3 hi2_3
  have ht_data : t.data = m1.data := hd3.trans hd2
  have ht_frame : LPOptFrameState A b c P t :=
    LPOptFrameState.preserve_scratch hframe e3.safe_end
      (fun i hodd h1 _ _ _ => by
        rw [ht_data]
        exact hrest1 i h1 (fun j _ => by omega))
      (fun r hodd h5 h7 h9 _ _ _ _ _ => by
        rw [ho3 r (by omega) h5, ho2 r (by omega) h5, ho1 r h5 h7 h9])
  have hpack : Call.pack (start [m, d] (lpInput A b)).memory (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      rw [ht_data]
      by_cases hlt : idx < m * d + m
      · have h1 := hcp1 idx hlt
        simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at h1
        rw [h1, hframe.savedTape idx (by omega)]
        have hlen : (lpInput A b).length = m * d + m := lpInput_length A b
        change ((lpOptInput A b c)[idx]?).getD 0 = ((lpInput A b)[idx]?).getD 0
        unfold lpOptInput
        rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
      · rw [hrest1 (2 * idx) (by omega) (fun j hj => by omega), (heven idx).1]
        have hlen : (lpInput A b).length = m * d + m := lpInput_length A b
        have hnone : (lpInput A b)[idx]? = none := List.getElem?_eq_none (by rw [hlen]; omega)
        change 0 = ((lpInput A b)[idx]?).getD 0
        simp [hnone]
    · intro idx
      rcases idx with _ | _ | idx'
      · rw [ho3 0 (by decide) (by decide), hi0_2]; rfl
      · rw [Nat.mul_one, hi2_3]; rfl
      · rw [ho3 (2 * (idx' + 2)) (by omega) (by omega),
          ho2 (2 * (idx' + 2)) (by omega) (by omega),
          ho1 (2 * (idx' + 2)) (by omega) (by omega) (by omega),
          (heven (idx' + 2)).2]
        rfl
  refine ⟨t, k1 + (k2 + k3), ?_, e1.seq (e2.seq e3), ht_frame, hpack⟩
  have hL : m * d + m ≤ (m + d + 1) ^ 2 := (Nat.le_add_right _ d).trans (opt_L0_le_S2 m d)
  have hS1 := opt_one_le_S2 m d
  have hm_le := opt_m_le_S2 m d
  have hd_le := opt_d_le_S2 m d
  unfold polyBound
  linarith only [hk1, hk2, hk3, hL, hm_le, hd_le, hS1]

/-- Save `x₀ = readVector s 0 d` from `even[0 .. d - 1]` into `x0Odd + 2 * j` (`x0Odd = index[23]`). -/
def saveOptX0 : Block :=
  Frame.copyStrided2 3 23 13 false

theorem saveOptX0_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (s : Memory K) (hframe : LPOptFrameState A b c P s) :
    ∃ t k, k ≤ polyBound 14 1 (m + d) ∧
      Block.Eval (Memory.AllData P) saveOptX0 s k t ∧
      LPOptFrameState A b c P t ∧
      SavedOptX0 (fun i : Fin d => s.data (2 * i.val)) t ∧
      (∀ idx, t.data (2 * idx) = s.data (2 * idx) ∧ t.index (2 * idx) = s.index (2 * idx)) := by
  obtain ⟨t, k, hk, e, hcp, hrest, ho⟩ :=
    Frame.copyStrided2_correct (srcReg := 3) (dstReg := 23) (countReg := 13) (negate := false)
      (by decide) (by decide) (by decide) s
      (by rw [hframe.indexZero3, hframe.idxX0Odd]; omega)
      (fun a _ => by rw [hframe.indexZero3]; omega)
      (fun a _ => by rw [hframe.idxX0Odd]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hframe.allData
  rw [hframe.idxD] at hk hcp hrest
  rw [hframe.indexZero3] at hcp
  rw [hframe.idxX0Odd] at hcp hrest
  have ht_frame : LPOptFrameState A b c P t :=
    { allData := e.safe_end
      dataZero3 := (hrest 3 (by decide) (fun j _ => by omega)).trans hframe.dataZero3
      indexZero3 := (ho 3 (by decide) (by decide) (by decide)).trans hframe.indexZero3
      idxM := (ho 11 (by decide) (by decide) (by decide)).trans hframe.idxM
      idxD := (ho 13 (by decide) (by decide) (by decide)).trans hframe.idxD
      idxMD := (ho 15 (by decide) (by decide) (by decide)).trans hframe.idxMD
      idxLP := (ho 17 (by decide) (by decide) (by decide)).trans hframe.idxLP
      idxL0 := (ho 19 (by decide) (by decide) (by decide)).trans hframe.idxL0
      idxBaseOdd := (ho 21 (by decide) (by decide) (by decide)).trans hframe.idxBaseOdd
      idxX0Odd := (ho 23 (by decide) (by decide) (by decide)).trans hframe.idxX0Odd
      idxOutOdd := (ho 25 (by decide) (by decide) (by decide)).trans hframe.idxOutOdd
      idxDJoint := (ho 27 (by decide) (by decide) (by decide)).trans hframe.idxDJoint
      idxMJoint := (ho 29 (by decide) (by decide) (by decide)).trans hframe.idxMJoint
      idx2M := (ho 41 (by decide) (by decide) (by decide)).trans hframe.idx2M
      idx2MD := (ho 43 (by decide) (by decide) (by decide)).trans hframe.idx2MD
      idx2M2D := (ho 45 (by decide) (by decide) (by decide)).trans hframe.idx2M2D
      idxDM1 := (ho 47 (by decide) (by decide) (by decide)).trans hframe.idxDM1
      idx2D := (ho 49 (by decide) (by decide) (by decide)).trans hframe.idx2D
      savedTape := fun j hj =>
        (hrest _ (by omega) (fun u _ => by omega)).trans (hframe.savedTape j hj) }
  have hsaved : SavedOptX0 (fun i : Fin d => s.data (2 * i.val)) t := by
    intro j hj
    rw [ht_frame.idxX0Odd]
    have h1 := hcp j hj
    simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at h1
    exact h1
  refine ⟨t, k, ?_, e, ht_frame, hsaved, fun idx =>
    ⟨hrest (2 * idx) (by omega) (fun j _ => by omega),
      ho (2 * idx) (by omega) (by omega) (by omega)⟩⟩
  unfold polyBound
  rw [pow_one]
  omega

/-- Reset the even register bank up to `clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP` after
Call 1 while preserving `LPOptFrameState` and `SavedOptX0`. -/
def resetOptEvenBank (pLP : Program) (cLP eLP : Nat) : Block :=
  .seq (.op (.addrCopy 35 27))
  (.seq (.op (.incr 35 35))
  (.seq (Frame.addrPowConst (clearExp eLP) 37 35 39 5 7)
  (.seq (.op (.addrConst 35 (clearCoef pLP cLP eLP)))
  (.seq (Frame.addrMul 39 35 37 5 7)
    (Frame.clearEvenBank 39)))))

theorem resetOptEvenBank_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (pLP : Program) (cLP eLP : Nat) (hP0 : P 0)
    (s : Memory K) (hframe : LPOptFrameState A b c P s)
    (hfar_zero : ∀ i, clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP ≤ i →
      s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k,
      k ≤ polyBound (resetBoundCoef pLP cLP eLP) (clearExp eLP + 1) (m + d) ∧
      Block.Eval (Memory.AllData P) (resetOptEvenBank pLP cLP eLP) s k t ∧
      LPOptFrameState A b c P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) ∧
      (∀ j, 2 * j + 1 ≠ 3 → t.data (2 * j + 1) = s.data (2 * j + 1)) := by
  let S := m + d + 1
  let E := clearExp eLP
  let C := clearCoef pLP cLP eLP
  obtain ⟨m1, e1, hd1, hi35_1, ho1⟩ := step_addrCopy_opt 35 27 s hframe.allData
  rw [hframe.idxDJoint] at hi35_1
  obtain ⟨m2, e2, hd2, hi35_2, ho2⟩ := step_incr_opt 35 35 m1 e1.safe_end
  have hm2_35 : m2.index 35 = S := by dsimp [S]; rw [hi35_2, hi35_1]; omega
  obtain ⟨m3, k3, hk3, e3, hd3, hi37_3, ho3⟩ :=
    Frame.addrPowConst_correct (e := E) (dst := 37) (base := 35) (acc := 39)
      (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_35] at hk3 hi37_3
  obtain ⟨m4, e4, hd4, hi35_4, ho4⟩ := step_addrConst_opt 35 C m3 e3.safe_end
  have hm4_37 : m4.index 37 = S ^ E := (ho4 37 (by decide)).trans hi37_3
  obtain ⟨m5, k5, hk5, e5, hd5, hi39_5, ho5⟩ :=
    Frame.addrMul_correct (dst := 39) (a := 35) (b := 37) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) m4 e4.safe_end
  rw [hi35_4, hm4_37] at hk5 hi39_5
  obtain ⟨t, k6, hk6, e6, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) m5 hP0 e5.safe_end
  rw [hi39_5] at hk6 heven_lt heven_ge
  have hm5_data : m5.data = s.data := hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1)))
  have hkeepI (r : Nat) (hodd : r % 2 = 1) (hr3 : r ≠ 3) (hr5 : r ≠ 5) (hr7 : r ≠ 7)
      (hr35 : r ≠ 35) (hr37 : r ≠ 37) (hr39 : r ≠ 39) : t.index r = s.index r := by
    rw [hoddI_t r hodd hr3 hr5 hr7, ho5 r hr39 hr5 hr7, ho4 r hr35,
      ho3 r hr37 hr39 hr5 hr7, ho2 r hr35, ho1 r hr35]
  have ht_oddD_no3 (j : Nat) (hj3 : 2 * j + 1 ≠ 3) : t.data (2 * j + 1) = s.data (2 * j + 1) :=
    (hoddD_t j hj3).trans (congrFun hm5_data (2 * j + 1))
  have ht_frame : LPOptFrameState A b c P t :=
    LPOptFrameState.preserve_scratch hframe e6.safe_end
      (fun idx hodd _ _ _ _ => by
        by_cases h3 : idx = 3
        · subst h3; exact hd3_t.trans hframe.dataZero3.symm
        · have hdecomp : 2 * (idx / 2) + 1 = idx := by omega
          rw [← hdecomp] at h3 ⊢
          exact ht_oddD_no3 (idx / 2) h3)
      (fun r hodd hr5 hr7 _ _ _ hr35 hr37 hr39 => by
        by_cases hr3 : r = 3
        · subst hr3; exact hi3_t.trans hframe.indexZero3.symm
        · exact hkeepI r hodd hr3 hr5 hr7 hr35 hr37 hr39)
  have heven_all (i : Nat) : t.data (2 * i) = 0 ∧ t.index (2 * i) = 0 := by
    by_cases hlt : i < C * S ^ E
    · exact heven_lt i hlt
    · obtain ⟨hd_eq, hi_eq⟩ := heven_ge i (Nat.le_of_not_lt hlt)
      obtain ⟨hfd, hfi⟩ := hfar_zero i (Nat.le_of_not_lt hlt)
      refine ⟨?_, ?_⟩
      · rw [hd_eq, hm5_data, hfd]
      · rw [hi_eq, ho5 (2 * i) (by omega) (by omega) (by omega), ho4 (2 * i) (by omega),
          ho3 (2 * i) (by omega) (by omega) (by omega) (by omega),
          ho2 (2 * i) (by omega), ho1 (2 * i) (by omega), hfi]
  refine ⟨t, 1 + (1 + (k3 + (1 + (k5 + k6)))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))), ht_frame, heven_all, ht_oddD_no3⟩
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE1 : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hSE_succ : S ^ E ≤ S ^ (E + 1) := Nat.pow_le_pow_right hS1 (Nat.le_succ E)
  have hSE1_pos : 1 ≤ S ^ (E + 1) := Nat.one_le_pow (E + 1) S hS1
  have hpow_S1 : (S + 1) ^ (E + 1) ≤ 2 ^ (E + 1) * S ^ (E + 1) := by
    calc
      (S + 1) ^ (E + 1) ≤ (2 * S) ^ (E + 1) := Nat.pow_le_pow_left (by omega) (E + 1)
      _ = 2 ^ (E + 1) * S ^ (E + 1) := Nat.mul_pow 2 S (E + 1)
  have hk3_bound : k3 ≤ ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) := by
    have hinner : (S + 1) ^ (E + 1) * 9 + 5 ≤ (2 ^ (E + 1) * 9 + 5) * S ^ (E + 1) := by
      calc
        (S + 1) ^ (E + 1) * 9 + 5
          ≤ (2 ^ (E + 1) * S ^ (E + 1)) * 9 + 5 * S ^ (E + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right 9 hpow_S1) (by omega)
        _ = (2 ^ (E + 1) * 9 + 5) * S ^ (E + 1) := by ring
    calc
      k3 ≤ (E + 1) * ((S + 1) ^ (E + 1) * 9 + 5) := hk3
      _ ≤ (E + 1) * ((2 ^ (E + 1) * 9 + 5) * S ^ (E + 1)) := Nat.mul_le_mul_left (E + 1) hinner
      _ = ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) := (Nat.mul_assoc _ _ _).symm
  have hk5_bound : k5 ≤ (9 * C + 3) * S ^ (E + 1) := by
    have hfac : S ^ E * 4 + 5 ≤ 9 * S ^ E := by omega
    calc
      k5 ≤ C * (S ^ E * 4 + 5) + 3 := hk5
      _ ≤ C * (9 * S ^ E) + 3 * S ^ E := Nat.add_le_add (Nat.mul_le_mul_left C hfac) (by omega)
      _ = (9 * C + 3) * S ^ E := by ring
      _ ≤ (9 * C + 3) * S ^ (E + 1) := Nat.mul_le_mul_left _ hSE_succ
  have hk6_bound : k6 ≤ (7 * C + 5) * S ^ (E + 1) := by
    calc
      k6 ≤ (C * S ^ E) * 7 + 5 := hk6
      _ ≤ (7 * C) * S ^ E + 5 * S ^ E := by
        refine Nat.add_le_add ?_ (by omega)
        rw [Nat.mul_comm (C * S ^ E) 7, ← Nat.mul_assoc]
      _ = (7 * C + 5) * S ^ E := by ring
      _ ≤ (7 * C + 5) * S ^ (E + 1) := Nat.mul_le_mul_left _ hSE_succ
  change 1 + (1 + (k3 + (1 + (k5 + k6)))) ≤ resetBoundCoef pLP cLP eLP * S ^ (E + 1)
  unfold resetBoundCoef
  have hconst : 3 ≤ 4 * S ^ (E + 1) := by omega
  calc
    1 + (1 + (k3 + (1 + (k5 + k6)))) = k3 + k5 + k6 + 3 := by omega
    _ ≤ ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) + (9 * C + 3) * S ^ (E + 1) +
        (7 * C + 5) * S ^ (E + 1) + 4 * S ^ (E + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hk3_bound hk5_bound) hk6_bound) hconst
    _ = (16 * C + (E + 1) * (2 ^ (E + 1) * 9 + 5) + 12) * S ^ (E + 1) := by ring

end OptFrameBlocks

/-! ## Even-Bank Assembly of `(lpJointMatrix A b c, lpJointRHS b c)` -/

section JointAssembly

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem flatten_inj_opt {D r₁ c₁ r₂ c₂ : Nat} (hc₁ : c₁ < D) (hc₂ : c₂ < D)
    (h : r₁ * D + c₁ = r₂ * D + c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hm : (r₁ + 1) * D ≤ r₂ * D := Nat.mul_le_mul_right D hlt
    rw [Nat.succ_mul] at hm; omega
  · exact ⟨rfl, by omega⟩
  · have hm : (r₂ + 1) * D ≤ r₁ * D := Nat.mul_le_mul_right D hgt
    rw [Nat.succ_mul] at hm; omega

private theorem two_mul_inj_opt {a b : Nat} (h : 2 * a = 2 * b) : a = b := by omega

private theorem odd_ne_two_mul_opt {idx x : Nat} (hodd : idx % 2 = 1) : idx ≠ 2 * x := by omega

private theorem step_const_opt {P : K → Prop} (dst : Nat) (q : ℚ) (s : Memory K)
    (hs : s.AllData P) (hq : P (q : K)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.const dst q)) s 1 t ∧
      t.data = Function.update s.data dst (q : K) ∧ t.index = s.index :=
  ⟨s.putData dst (q : K), Block.Eval.op_const s dst q hs (hs.putData dst hq), rfl, rfl⟩

private theorem step_sub_opt {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hs : s.AllData P) (hres : P (s.data a - s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.sub dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a - s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a - s.data b), Block.Eval.op_sub s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem step_add_opt {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hs : s.AllData P) (hres : P (s.data a + s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.add dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a + s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a + s.data b), Block.Eval.op_add s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem step_mul_opt {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hs : s.AllData P) (hres : P (s.data a * s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.mul dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a * s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a * s.data b), Block.Eval.op_mul s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem step_div_opt {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hbnz : s.data b ≠ 0) (hs : s.AllData P) (hres : P (s.data a / s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.div dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a / s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a / s.data b),
    Block.Eval.op_div s dst a b hbnz hs (hs.putData dst hres), rfl, rfl⟩

private theorem step_load_opt {P : K → Prop} (dst addr : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.load dst addr)) s 1 t ∧
      t.data = Function.update s.data dst (s.data (s.index addr)) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data (s.index addr)),
    Block.Eval.op_load s dst addr hs (hs.putData dst (hs (s.index addr))), rfl, rfl⟩

private theorem step_store_opt {P : K → Prop} (addr src : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.store addr src)) s 1 t ∧
      t.data = Function.update s.data (s.index addr) (s.data src) ∧ t.index = s.index :=
  ⟨s.putData (s.index addr) (s.data src),
    Block.Eval.op_store s addr src hs (hs.putData (s.index addr) (hs src)), rfl, rfl⟩

private theorem writeEvenCell_bound_opt {k r str col m d : Nat}
    (hk : k ≤ (r + 1) * (str + 1) * 16 + (col + 1) * 14 + 12)
    (hr : r ≤ (((m + m) + d) + d) + 1) (hstr : str = d + m)
    (hcol : col ≤ (((m + m) + d) + d) + 1) :
    k ≤ 110 * (m + d + 1) ^ 2 := by
  rw [pow_two]
  nlinarith

private theorem loadSavedEntry_bound_opt {k off r col m d : Nat}
    (hk : k ≤ (r + 1) * (d + 1) * 16 +
      (col + off + (2 * (m * d + m + d) + 11) + 1) * 14 + 20)
    (hoff : off ≤ m * d + m + d) (hr : r ≤ m) (hcol : col ≤ m + d) :
    k ≤ 250 * (m + d + 1) ^ 2 := by
  rw [pow_two]
  nlinarith

private theorem jointABody_step_bound {m d k j k1 k4 k6 k9 kw1 kw2 kw3 : Nat}
    (hk : k < m) (hj : j < d)
    (hk1 : k1 ≤ 250 * (m + d + 1) ^ 2)
    (hk4 : k4 ≤ k * 4 + 2)
    (hk6 : k6 ≤ j * 4 + 2)
    (hk9 : k9 ≤ j * 4 + 2)
    (hkw1 : kw1 ≤ 110 * (m + d + 1) ^ 2)
    (hkw2 : kw2 ≤ 110 * (m + d + 1) ^ 2)
    (hkw3 : kw3 ≤ 110 * (m + d + 1) ^ 2) :
    k1 + (1 + (kw1 + (1 + (k4 + (1 + (k6 + (kw2 + (1 + (k9 + kw3))))))))) ≤
      polyBound 620 2 (m + d) := by
  unfold polyBound
  rw [pow_two] at *
  nlinarith

private theorem ite_pos_opt {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  split_ifs; rfl

private theorem ite_neg_opt {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split_ifs; rfl

private theorem forRowsCols_opt_bound {m d k : Nat}
    (hk : k ≤ m * (d * (polyBound 620 2 (m + d) + 3) + 5) + 2) :
    k ≤ polyBound 640 4 (m + d) := by
  unfold polyBound at hk ⊢
  have h1 : m ≤ m + d + 1 := by omega
  have h2 : d ≤ m + d + 1 := by omega
  have hS : 1 ≤ m + d + 1 := by omega
  have hpow2 : 1 ≤ (m + d + 1) ^ 2 := Nat.one_le_pow 2 (m + d + 1) hS
  have hpow3 : (m + d + 1) ^ 2 ≤ (m + d + 1) * (m + d + 1) ^ 2 := by
    have := Nat.mul_le_mul_right ((m + d + 1) ^ 2) hS
    rwa [Nat.one_mul] at this
  have hd_in : d * (620 * (m + d + 1) ^ 2 + 3) + 5 ≤ 628 * (m + d + 1) ^ 3 := by
    calc
      d * (620 * (m + d + 1) ^ 2 + 3) + 5
        ≤ d * (623 * (m + d + 1) ^ 2) + 5 * (m + d + 1) ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left d (by omega)) (by omega)
      _ ≤ (m + d + 1) * (623 * (m + d + 1) ^ 2) + 5 * ((m + d + 1) * (m + d + 1) ^ 2) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_left 5 hpow3)
      _ = 628 * (m + d + 1) ^ 3 := by ring
  have hpow4 : 1 ≤ (m + d + 1) ^ 4 := Nat.one_le_pow 4 (m + d + 1) hS
  calc
    k ≤ m * (d * (620 * (m + d + 1) ^ 2 + 3) + 5) + 2 := hk
    _ ≤ (m + d + 1) * (628 * (m + d + 1) ^ 3) + 2 * (m + d + 1) ^ 4 :=
      Nat.add_le_add (Nat.mul_le_mul h1 hd_in) (by omega)
    _ ≤ 640 * (m + d + 1) ^ 4 := by
      have : (m + d + 1) * (628 * (m + d + 1) ^ 3) = 628 * (m + d + 1) ^ 4 := by ring
      omega

private def DonePair (k col r j : Nat) : Prop :=
  r < k ∨ (r = k ∧ j < col)

def jointABody1 : Block :=
  .seq (loadSavedEntry 3 31 33 13 21 1)
  (.seq (.op (.sub 5 3 1))
  (.seq (writeEvenCell 31 33 27 1)
  (.seq (.op (.addrCopy 39 13))
    (Frame.addrAdd 39 31 5))))

private theorem jointABody1_correct {P : K → Prop} {m d k j : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hk : k < m) (hj : j < d) (hPneg : ∀ x, P x → P (-x))
    (m_st : Memory K) (hfr : LPOptFrameState A b c P m_st)
    (hk31 : m_st.index 31 = k) (hj33 : m_st.index 33 = j) :
    ∃ m5 ka, ka ≤ polyBound 370 2 (m + d) ∧
      Block.Eval (Memory.AllData P) jointABody1 m_st ka m5 ∧
      m5.data 1 = A ⟨k, hk⟩ ⟨j, hj⟩ ∧
      m5.data 5 = -A ⟨k, hk⟩ ⟨j, hj⟩ ∧
      m5.index 39 = d + k ∧
      (∀ idx, m5.data (2 * idx) =
        if idx = k * (d + m) + j then A ⟨k, hk⟩ ⟨j, hj⟩ else m_st.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 5 → m5.data idx = m_st.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 35 → r ≠ 37 → r ≠ 39 → m5.index r = m_st.index r) := by
  obtain ⟨m1, k1, hk1, e1, hd1, ho1⟩ :=
    loadSavedEntry_correct (offBaseReg := 3) (rowReg := 31) (colReg := 33) (colsReg := 13)
      (baseOddReg := 21) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) m_st hfr.allData
  rw [hfr.indexZero3, hk31, hj33, hfr.idxD, hfr.idxBaseOdd] at hk1 hd1
  have hvalA : m_st.data ((2 * (m * d + m + d) + 11) + 2 * (0 + (k * d + j))) =
      A ⟨k, hk⟩ ⟨j, hj⟩ := by
    rw [Nat.zero_add, hfr.savedTape (k * d + j) (by
      have : k * d + j < (k + 1) * d := by rw [Nat.succ_mul]; omega
      have : (k + 1) * d ≤ m * d := Nat.mul_le_mul_right d hk
      omega)]
    change ((lpOptInput A b c)[k * d + j]?).getD 0 = A ⟨k, hk⟩ ⟨j, hj⟩
    rw [lpOptInput_getElem?_A A b c hk hj]; rfl
  rw [hvalA] at hd1
  have hm1_d3 : m1.data 3 = 0 := by
    rw [hd1, Function.update_of_ne (by decide), hfr.dataZero3]
  have hm1_d1 : m1.data 1 = A ⟨k, hk⟩ ⟨j, hj⟩ := by rw [hd1, Function.update_self]
  have hPA : P (A ⟨k, hk⟩ ⟨j, hj⟩) := by rw [← hm1_d1]; exact e1.safe_end 1
  obtain ⟨m2, e2, hd2, hi2⟩ := step_sub_opt 5 3 1 m1 e1.safe_end
    (by rw [hm1_d3, hm1_d1, zero_sub]; exact hPneg _ hPA)
  rw [hm1_d3, hm1_d1, zero_sub] at hd2
  have hm2_31 : m2.index 31 = k := by
    rw [hi2, ho1 31 (by decide) (by decide) (by decide) (by decide), hk31]
  have hm2_33 : m2.index 33 = j := by
    rw [hi2, ho1 33 (by decide) (by decide) (by decide) (by decide), hj33]
  have hm2_27 : m2.index 27 = d + m := by
    rw [hi2, ho1 27 (by decide) (by decide) (by decide) (by decide), hfr.idxDJoint]
  have hm2_d1 : m2.data 1 = A ⟨k, hk⟩ ⟨j, hj⟩ := by
    rw [hd2, Function.update_of_ne (by decide), hm1_d1]
  obtain ⟨m3, kw1, hkw1, ew1, hd3, how1⟩ :=
    writeEvenCell_correct (rowReg := 31) (colReg := 33) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_31, hm2_33, hm2_27] at hkw1 hd3
  rw [hm2_d1] at hd3
  obtain ⟨m4, e4, hd4, hi39_4, ho4⟩ := step_addrCopy_opt 39 13 m3 ew1.safe_end
  have hm3_13 : m3.index 13 = d := by
    rw [how1 13 (by decide) (by decide) (by decide) (by decide), hi2,
      ho1 13 (by decide) (by decide) (by decide) (by decide), hfr.idxD]
  rw [hm3_13] at hi39_4
  have hm4_31 : m4.index 31 = k :=
    (ho4 31 (by decide)).trans
      ((how1 31 (by decide) (by decide) (by decide) (by decide)).trans hm2_31)
  obtain ⟨m5, k4, hk4, e5, hd5, hi39_5, ho5⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 31) (tmp := 5)
      (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hm4_31] at hk4; rw [hi39_4, hm4_31] at hi39_5
  have hm5_data : m5.data = m3.data := hd5.trans hd4
  have heval : Block.Eval (Memory.AllData P) jointABody1 m_st (k1 + (1 + (kw1 + (1 + k4)))) m5 :=
    e1.seq (e2.seq (ew1.seq (e4.seq e5)))
  refine ⟨m5, k1 + (1 + (kw1 + (1 + k4))), ?_, heval, ?_, ?_, hi39_5, ?_, ?_, ?_⟩
  · have hk1' := loadSavedEntry_bound_opt hk1 (Nat.zero_le _) (Nat.le_of_lt hk) (by omega)
    have hkw1' := writeEvenCell_bound_opt hkw1 (by omega) rfl (by omega)
    have hm_le := opt_m_le_S2 m d
    have hS1 := opt_one_le_S2 m d
    unfold polyBound
    linarith only [hk1', hkw1', hk4, hk, hm_le, hS1]
  · rw [hm5_data, hd3, Function.update_of_ne (by omega), hm2_d1]
  · rw [hm5_data, hd3, Function.update_of_ne (by omega), hd2, Function.update_self]
  · intro idx
    rw [hm5_data]
    by_cases he : idx = k * (d + m) + j
    · subst he; rw [ite_pos_opt rfl, hd3, Function.update_self]
    · rw [ite_neg_opt he, hd3, Function.update_of_ne (by omega), hd2,
        Function.update_of_ne (by omega), hd1, Function.update_of_ne (by omega)]
  · intro idx hodd h1 h5
    rw [hm5_data, hd3, Function.update_of_ne (odd_ne_two_mul_opt hodd),
      hd2, Function.update_of_ne h5, hd1, Function.update_of_ne h1]
  · intro r h5 h7 h35 h37 h39
    rw [ho5 r h39 h5, ho4 r h39, how1 r h5 h7 h35 h37, hi2, ho1 r h5 h7 h35 h37]

def jointABody2 : Block :=
  .seq (.op (.addrCopy 9 41))
  (.seq (Frame.addrAdd 9 33 5)
  (.seq (writeEvenCell 9 39 27 1)
  (.seq (.op (.addrCopy 9 43))
  (.seq (Frame.addrAdd 9 33 5)
    (writeEvenCell 9 39 27 5)))))

private theorem jointABody2_correct {P : K → Prop} {m d k j : Nat}
    (hk : k < m) (hj : j < d)
    (m5 : Memory K) (hm5 : m5.AllData P)
    (hi33 : m5.index 33 = j) (hi39 : m5.index 39 = d + k)
    (hi27 : m5.index 27 = d + m)
    (hi41 : m5.index 41 = m + m) (hi43 : m5.index 43 = (m + m) + d) :
    ∃ m11 kb, kb ≤ polyBound 250 2 (m + d) ∧
      Block.Eval (Memory.AllData P) jointABody2 m5 kb m11 ∧
      (∀ idx, m11.data (2 * idx) =
        if idx = (((m + m) + d) + j) * (d + m) + (d + k) then m5.data 5
        else if idx = ((m + m) + j) * (d + m) + (d + k) then m5.data 1
        else m5.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → m11.data idx = m5.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → r ≠ 37 → m11.index r = m5.index r) := by
  obtain ⟨m6, e6, hd6, hi9_6, ho6⟩ := step_addrCopy_opt 9 41 m5 hm5
  rw [hi41] at hi9_6
  have hm6_33 : m6.index 33 = j := (ho6 33 (by decide)).trans hi33
  obtain ⟨m7, k6, hk6, e7, hd7, hi9_7, ho7⟩ :=
    Frame.addrAdd_correct (dst := 9) (addend := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m6 e6.safe_end
  rw [hm6_33] at hk6; rw [hi9_6, hm6_33] at hi9_7
  have hm7_39 : m7.index 39 = d + k :=
    (ho7 39 (by decide) (by decide)).trans ((ho6 39 (by decide)).trans hi39)
  have hm7_27 : m7.index 27 = d + m :=
    (ho7 27 (by decide) (by decide)).trans ((ho6 27 (by decide)).trans hi27)
  have hm7_data : m7.data = m5.data := hd7.trans hd6
  obtain ⟨m8, kw2, hkw2, ew2, hd8, how2⟩ :=
    writeEvenCell_correct (rowReg := 9) (colReg := 39) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) m7 e7.safe_end
  rw [hi9_7, hm7_39, hm7_27] at hkw2 hd8
  rw [show m7.data 1 = m5.data 1 by rw [hm7_data]] at hd8
  obtain ⟨m9, e9, hd9, hi9_9, ho9⟩ := step_addrCopy_opt 9 43 m8 ew2.safe_end
  have hm8_43 : m8.index 43 = (m + m) + d := by
    rw [how2 43 (by decide) (by decide) (by decide) (by decide),
      ho7 43 (by decide) (by decide), ho6 43 (by decide), hi43]
  rw [hm8_43] at hi9_9
  have hm9_33 : m9.index 33 = j :=
    (ho9 33 (by decide)).trans
      ((how2 33 (by decide) (by decide) (by decide) (by decide)).trans
        ((ho7 33 (by decide) (by decide)).trans hm6_33))
  obtain ⟨m10, k9, hk9, e10, hd10, hi9_10, ho10⟩ :=
    Frame.addrAdd_correct (dst := 9) (addend := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m9 e9.safe_end
  rw [hm9_33] at hk9; rw [hi9_9, hm9_33] at hi9_10
  have hm10_39 : m10.index 39 = d + k :=
    (ho10 39 (by decide) (by decide)).trans
      ((ho9 39 (by decide)).trans
        ((how2 39 (by decide) (by decide) (by decide) (by decide)).trans hm7_39))
  have hm10_27 : m10.index 27 = d + m :=
    (ho10 27 (by decide) (by decide)).trans
      ((ho9 27 (by decide)).trans
        ((how2 27 (by decide) (by decide) (by decide) (by decide)).trans hm7_27))
  have hm10_data : m10.data = m8.data := hd10.trans hd9
  have hm10_d5 : m10.data 5 = m5.data 5 := by
    rw [hm10_data, hd8, Function.update_of_ne (by omega), hm7_data]
  obtain ⟨m11, kw3, hkw3, ew3, hd11, how3⟩ :=
    writeEvenCell_correct (rowReg := 9) (colReg := 39) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) m10 e10.safe_end
  rw [hi9_10, hm10_39, hm10_27] at hkw3 hd11
  rw [hm10_d5] at hd11
  have heval : Block.Eval (Memory.AllData P) jointABody2 m5
      (1 + (k6 + (kw2 + (1 + (k9 + kw3))))) m11 :=
    e6.seq (e7.seq (ew2.seq (e9.seq (e10.seq ew3))))
  refine ⟨m11, 1 + (k6 + (kw2 + (1 + (k9 + kw3)))), ?_, heval, ?_, ?_, ?_⟩
  · have hkw2' := writeEvenCell_bound_opt hkw2 (by omega) rfl (by omega)
    have hkw3' := writeEvenCell_bound_opt hkw3 (by omega) rfl (by omega)
    have hd_le := opt_d_le_S2 m d
    have hS1 := opt_one_le_S2 m d
    unfold polyBound
    linarith only [hkw2', hkw3', hk6, hk9, hj, hd_le, hS1]
  · intro idx
    by_cases he3 : idx = (((m + m) + d) + j) * (d + m) + (d + k)
    · subst he3; rw [ite_pos_opt rfl, hd11, Function.update_self]
    · rw [ite_neg_opt he3, hd11, Function.update_of_ne (by omega), hm10_data]
      by_cases he2 : idx = ((m + m) + j) * (d + m) + (d + k)
      · subst he2; rw [ite_pos_opt rfl, hd8, Function.update_self]
      · rw [ite_neg_opt he2, hd8, Function.update_of_ne (by omega), hm7_data]
  · intro idx hodd
    rw [hd11, Function.update_of_ne (odd_ne_two_mul_opt hodd), hm10_data, hd8,
      Function.update_of_ne (odd_ne_two_mul_opt hodd), hm7_data]
  · intro r h5 h7 h9 h35 h37
    rw [how3 r h5 h7 h35 h37, ho10 r h9 h5, ho9 r h9, how2 r h5 h7 h35 h37,
      ho7 r h9 h5, ho6 r h9]

/-- Loop body for `assembleJointMatrixA`: copies `(k, j) ↦ A k j`,
`((m + m) + j, d + k) ↦ A k j`, and `(((m + m) + d) + j, d + k) ↦ -A k j`. -/
def jointABody : Block :=
  .seq jointABody1 jointABody2

def assembleJointMatrixA : Block :=
  Block.forRowsCols 31 11 33 13 jointABody

private theorem assembleJointMatrixA_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : LPOptFrameState A b c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 640 4 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleJointMatrixA s k t ∧
      LPOptFrameState A b c P t ∧
      (∀ i, t.index (2 * i) = 0) ∧
      (∀ (r : Nat) (hr : r < m) (j : Nat) (hj : j < d),
        t.data (2 * (r * (d + m) + j)) = A ⟨r, hr⟩ ⟨j, hj⟩ ∧
        t.data (2 * (((m + m) + j) * (d + m) + (d + r))) = A ⟨r, hr⟩ ⟨j, hj⟩ ∧
        t.data (2 * ((((m + m) + d) + j) * (d + m) + (d + r))) = -A ⟨r, hr⟩ ⟨j, hj⟩) ∧
      (∀ idx,
        (∀ r < m, ∀ j < d,
          idx ≠ r * (d + m) + j ∧
          idx ≠ ((m + m) + j) * (d + m) + (d + r) ∧
          idx ≠ (((m + m) + d) + j) * (d + m) + (d + r)) →
        t.data (2 * idx) = 0) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let D_j := d + m
  let StateAt : Nat → Nat → Memory K → Prop := fun k col m_st =>
    LPOptFrameState A b c P m_st ∧
      (∀ i, m_st.index (2 * i) = 0) ∧
      (∀ (r : Nat) (hr : r < m) (j : Nat) (hj : j < d), DonePair k col r j →
        m_st.data (2 * (r * D_j + j)) = A ⟨r, hr⟩ ⟨j, hj⟩ ∧
        m_st.data (2 * (((m + m) + j) * D_j + (d + r))) = A ⟨r, hr⟩ ⟨j, hj⟩ ∧
        m_st.data (2 * ((((m + m) + d) + j) * D_j + (d + r))) = -A ⟨r, hr⟩ ⟨j, hj⟩) ∧
      (∀ idx,
        (∀ r < m, ∀ j < d, DonePair k col r j →
          idx ≠ r * D_j + j ∧
          idx ≠ ((m + m) + j) * D_j + (d + r) ∧
          idx ≠ (((m + m) + d) + j) * D_j + (d + r)) →
        m_st.data (2 * idx) = 0) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → m_st.data idx = s.data idx)
  let R : Nat → Memory K → Prop := fun k m_st => m_st.index 31 = k ∧ StateAt k 0 m_st
  let C : Nat → Nat → Memory K → Prop := fun k col m_st =>
    m_st.index 31 = k ∧ m_st.index 33 = col ∧ StateAt k col m_st
  have hput31 (k : Nat) (m_st : Memory K) (hst : StateAt k 0 m_st) :
      R k (m_st.putIndex 31 k) := by
    refine ⟨by simp,
      LPOptFrameState.preserve_scratch hst.1 hst.1.allData (fun _ _ _ _ _ _ => rfl)
        (fun r _ _ _ _ h31 _ _ _ _ => by simp [Memory.putIndex, h31]),
      fun i => by
        have hne : 2 * i ≠ 31 := by omega
        simpa [Memory.putIndex, hne] using hst.2.1 i,
      hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2⟩
  have hput33 (k col : Nat) (m_st : Memory K) (hk31 : m_st.index 31 = k)
      (hst : StateAt k col m_st) : C k col (m_st.putIndex 33 col) := by
    refine ⟨by simpa [Memory.putIndex] using hk31, by simp,
      LPOptFrameState.preserve_scratch hst.1 hst.1.allData (fun _ _ _ _ _ _ => rfl)
        (fun r _ _ _ _ _ h33 _ _ _ => by simp [Memory.putIndex, h33]),
      fun i => by
        have hne : 2 * i ≠ 33 := by omega
        simpa [Memory.putIndex, hne] using hst.2.1 i,
      hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2⟩
  obtain ⟨t, k_tot, hk_tot, heval, htR⟩ :=
    Block.Eval.forRowsCols_invariant 31 11 33 13 m d (polyBound 620 2 (m + d)) R C s hframe.allData
      (hput31 0 s ⟨hframe, fun i => (heven i).2,
        fun _ _ _ _ hd => False.elim (by dsimp [DonePair] at hd; omega),
        fun idx _ => (heven idx).1, fun _ _ _ _ _ => rfl⟩)
      (fun k m_st ⟨hk31, hfr, _⟩ => ⟨hfr.allData, hk31, hfr.idxM⟩)
      (fun k _ m_st ⟨hk31, hst⟩ => hput33 k 0 m_st hk31 hst)
      (fun _ col m_st ⟨_, hcol33, hfr, _⟩ => ⟨hfr.allData, hcol33, hfr.idxD⟩)
      (fun k hk j hj m_st ⟨hk31, hj33, hfr, hevI, hdone, hzero, hodd⟩ => by
        obtain ⟨m5, ka, hka, ea, hd1_5, hd5_5, hi39_5, hev5, hodd5, ho5⟩ :=
          jointABody1_correct hk hj hPneg m_st hfr hk31 hj33
        obtain ⟨m11, kb, hkb, eb, hev11, hodd11, ho11⟩ :=
          jointABody2_correct hk hj m5 ea.safe_end
            ((ho5 33 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hj33)
            hi39_5
            ((ho5 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr.idxDJoint)
            ((ho5 41 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr.idx2M)
            ((ho5 43 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr.idx2MD)
        have hkeepI (r : Nat) (h5 : r ≠ 5) (h7 : r ≠ 7) (h9 : r ≠ 9) (h35 : r ≠ 35)
            (h37 : r ≠ 37) (h39 : r ≠ 39) : m11.index r = m_st.index r :=
          (ho11 r h5 h7 h9 h35 h37).trans (ho5 r h5 h7 h35 h37 h39)
        have hm11_31 : m11.index 31 = k :=
          (hkeepI 31 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hk31
        have hm11_33 : m11.index 33 = j :=
          (hkeepI 33 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hj33
        have hm11_even (idx : Nat) :
            m11.data (2 * idx) =
              if idx = (((m + m) + d) + j) * D_j + (d + k) then -A ⟨k, hk⟩ ⟨j, hj⟩
              else if idx = ((m + m) + j) * D_j + (d + k) then A ⟨k, hk⟩ ⟨j, hj⟩
              else if idx = k * D_j + j then A ⟨k, hk⟩ ⟨j, hj⟩
              else m_st.data (2 * idx) := by
          rw [hev11 idx, hd5_5, hd1_5, hev5 idx]
        have hk_sum : ka + kb ≤ polyBound 620 2 (m + d) := by
          unfold polyBound at hka hkb ⊢
          linarith only [hka, hkb]
        refine ⟨m11, ka + kb, hk_sum, ea.seq eb, ?_⟩
        rw [hm11_33]
        refine hput33 k (j + 1) m11 hm11_31 ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact LPOptFrameState.preserve_scratch hfr eb.safe_end
            (fun idx hodd_i h1 h5 _ _ =>
              (hodd11 idx hodd_i).trans (hodd5 idx hodd_i h1 h5))
            (fun r _ h5 h7 h9 _ _ h35 h37 h39 => hkeepI r h5 h7 h9 h35 h37 h39)
        · intro i
          exact (hkeepI (2 * i) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)).trans (hevI i)
        · intro r hr u hu hdp
          have h12_disj (r₁ j₁ r₂ j₂ : Nat) (hr₁ : r₁ < m) (hj₁ : j₁ < d) (_hr₂ : r₂ < m)
              (hj₂ : j₂ < d) : r₁ * D_j + j₁ ≠ ((m + m) + j₂) * D_j + (d + r₂) := by
            intro heq
            have := (flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq).1
            omega
          have h13_disj (r₁ j₁ r₂ j₂ : Nat) (hr₁ : r₁ < m) (hj₁ : j₁ < d) (_hr₂ : r₂ < m)
              (hj₂ : j₂ < d) : r₁ * D_j + j₁ ≠ (((m + m) + d) + j₂) * D_j + (d + r₂) := by
            intro heq
            have := (flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq).1
            omega
          have h23_disj (r₁ j₁ r₂ j₂ : Nat) (hr₁ : r₁ < m) (hj₁ : j₁ < d) (hr₂ : r₂ < m)
              (_hj₂ : j₂ < d) :
              ((m + m) + j₁) * D_j + (d + r₁) ≠ (((m + m) + d) + j₂) * D_j + (d + r₂) := by
            intro heq
            have := (flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq).1
            omega
          have hd_split : DonePair k j r u ∨ (r = k ∧ u = j) := by
            dsimp [DonePair] at hdp ⊢; omega
          rcases hd_split with hprev | ⟨rfl, rfl⟩
          · have hne_pair : ¬ (r = k ∧ u = j) := by dsimp [DonePair] at hprev; omega
            obtain ⟨hp1, hp2, hp3⟩ := hdone r hr u hu hprev
            refine ⟨?_, ?_, ?_⟩
            · rw [hm11_even (r * D_j + u),
                ite_neg_opt (h13_disj r u k j hr hu hk hj),
                ite_neg_opt (h12_disj r u k j hr hu hk hj),
                ite_neg_opt (fun heq => hne_pair
                  (flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq)),
                hp1]
            · rw [hm11_even (((m + m) + u) * D_j + (d + r)),
                ite_neg_opt (h23_disj r u k j hr hu hk hj),
                ite_neg_opt (fun heq => by
                  have hfl := flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq
                  exact hne_pair ⟨by omega, by omega⟩),
                ite_neg_opt (Ne.symm (h12_disj k j r u hk hj hr hu)),
                hp2]
            · rw [hm11_even ((((m + m) + d) + u) * D_j + (d + r)),
                ite_neg_opt (fun heq => by
                  have hfl := flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq
                  exact hne_pair ⟨by omega, by omega⟩),
                ite_neg_opt (Ne.symm (h23_disj k j r u hk hj hr hu)),
                ite_neg_opt (Ne.symm (h13_disj k j r u hk hj hr hu)),
                hp3]
          · refine ⟨?_, ?_, ?_⟩
            · rw [hm11_even (r * D_j + u),
                ite_neg_opt (h13_disj r u r u hr hu hr hu),
                ite_neg_opt (h12_disj r u r u hr hu hr hu),
                ite_pos_opt rfl]
            · rw [hm11_even (((m + m) + u) * D_j + (d + r)),
                ite_neg_opt (h23_disj r u r u hr hu hr hu),
                ite_pos_opt rfl]
            · rw [hm11_even ((((m + m) + d) + u) * D_j + (d + r)),
                ite_pos_opt rfl]
        · intro idx hnot
          have hcur := hnot k hk j hj (by dsimp [DonePair]; omega)
          rw [hm11_even idx, ite_neg_opt hcur.2.2, ite_neg_opt hcur.2.1, ite_neg_opt hcur.1]
          exact hzero idx (fun r hr u hu hprev =>
            hnot r hr u hu (by dsimp [DonePair] at hprev ⊢; omega))
        · intro idx hodd_idx h1 _h3 h5
          exact ((hodd11 idx hodd_idx).trans (hodd5 idx hodd_idx h1 h5)).trans
            (hodd idx hodd_idx h1 _h3 h5))
      (fun k _ m_st ⟨hk31, _, hfr, hevI, hdone, hzero, hodd⟩ => by
        rw [hk31]
        refine hput31 (k + 1) m_st ⟨hfr, hevI, ?_, ?_, hodd⟩
        · intro r hr j hj hdp
          exact hdone r hr j hj (by dsimp [DonePair] at hdp ⊢; omega)
        · intro idx hnot
          exact hzero idx (fun r hr j hj hdp =>
            hnot r hr j hj (by dsimp [DonePair] at hdp ⊢; omega)))
  rcases htR with ⟨_, hfr_t, hevI_t, hdone_t, hzero_t, hodd_t⟩
  refine ⟨t, k_tot, forRowsCols_opt_bound hk_tot, heval, hfr_t, hevI_t,
    fun r hr j hj => hdone_t r hr j hj (Or.inl hr),
    fun idx hnot => hzero_t idx (fun r hr j hj _ => hnot r hr j hj),
    hodd_t⟩

private theorem forRange_opt_bound_S3 {n m d B k : Nat} (hn : n ≤ m + d)
    (hk : k ≤ n * (polyBound B 2 (m + d) + 3) + 2) :
    k ≤ polyBound (B + 10) 3 (m + d) := by
  unfold polyBound at hk ⊢
  have hS : 1 ≤ m + d + 1 := by omega
  have hpow2 : 1 ≤ (m + d + 1) ^ 2 := Nat.one_le_pow 2 (m + d + 1) hS
  have hpow3 : 1 ≤ (m + d + 1) ^ 3 := Nat.one_le_pow 3 (m + d + 1) hS
  have hin : B * (m + d + 1) ^ 2 + 3 ≤ (B + 3) * (m + d + 1) ^ 2 := by
    have : 3 ≤ 3 * (m + d + 1) ^ 2 := by omega
    calc
      B * (m + d + 1) ^ 2 + 3 ≤ B * (m + d + 1) ^ 2 + 3 * (m + d + 1) ^ 2 := by omega
      _ = (B + 3) * (m + d + 1) ^ 2 := by ring
  calc
    k ≤ n * (B * (m + d + 1) ^ 2 + 3) + 2 := hk
    _ ≤ (m + d + 1) * ((B + 3) * (m + d + 1) ^ 2) + 2 * (m + d + 1) ^ 3 :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) hin) (by omega)
    _ ≤ (B + 10) * (m + d + 1) ^ 3 := by
      have : (m + d + 1) * ((B + 3) * (m + d + 1) ^ 2) = (B + 3) * (m + d + 1) ^ 3 := by ring
      rw [this]
      calc
        (B + 3) * (m + d + 1) ^ 3 + 2 * (m + d + 1) ^ 3
          = (B + 5) * (m + d + 1) ^ 3 := by ring
        _ ≤ (B + 10) * (m + d + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)

def jointMBody1 : Block :=
  .seq (loadSavedEntry 15 3 31 13 21 1)
  (.seq (.op (.const 5 (-1)))
  (.seq (.op (.addrCopy 9 11))
  (.seq (Frame.addrAdd 9 31 5)
  (.seq (.op (.addrCopy 39 13))
    (Frame.addrAdd 39 31 5)))))

private theorem jointMBody1_correct {P : K → Prop} {m d k : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hk : k < m) (hPm1 : P (-1))
    (m_st : Memory K) (hfr : LPOptFrameState A b c P m_st)
    (hk31 : m_st.index 31 = k) :
    ∃ m6 ka, ka ≤ polyBound 280 2 (m + d) ∧
      Block.Eval (Memory.AllData P) jointMBody1 m_st ka m6 ∧
      m6.data 1 = b ⟨k, hk⟩ ∧
      m6.data 5 = -1 ∧
      m6.index 9 = m + k ∧
      m6.index 39 = d + k ∧
      (∀ idx, m6.data (2 * idx) = m_st.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 5 → m6.data idx = m_st.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → r ≠ 37 → r ≠ 39 → m6.index r = m_st.index r) := by
  obtain ⟨m1, k1, hk1, e1, hd1, ho1⟩ :=
    loadSavedEntry_correct (offBaseReg := 15) (rowReg := 3) (colReg := 31) (colsReg := 13)
      (baseOddReg := 21) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) m_st hfr.allData
  rw [hfr.idxMD, hfr.indexZero3, hk31, hfr.idxD, hfr.idxBaseOdd] at hk1 hd1
  have hvalB : m_st.data ((2 * (m * d + m + d) + 11) + 2 * (m * d + (0 * d + k))) = b ⟨k, hk⟩ := by
    rw [Nat.zero_mul, Nat.zero_add, hfr.savedTape (m * d + k) (by omega)]
    change ((lpOptInput A b c)[m * d + k]?).getD 0 = b ⟨k, hk⟩
    rw [lpOptInput_getElem?_b A b c hk]; rfl
  rw [hvalB] at hd1
  obtain ⟨m2, e2, hd2, hi2⟩ := step_const_opt 5 (-1) m1 e1.safe_end (by simpa using hPm1)
  simp only [Rat.cast_neg, Rat.cast_one] at hd2
  obtain ⟨m3, e3, hd3, hi9_3, ho3⟩ := step_addrCopy_opt 9 11 m2 e2.safe_end
  have hm2_11 : m2.index 11 = m := by
    rw [hi2, ho1 11 (by decide) (by decide) (by decide) (by decide), hfr.idxM]
  rw [hm2_11] at hi9_3
  have hm3_31 : m3.index 31 = k := by
    rw [ho3 31 (by decide), hi2, ho1 31 (by decide) (by decide) (by decide) (by decide), hk31]
  obtain ⟨m4, k4, hk4, e4, hd4, hi9_4, ho4⟩ :=
    Frame.addrAdd_correct (dst := 9) (addend := 31) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hm3_31] at hk4; rw [hi9_3, hm3_31] at hi9_4
  obtain ⟨m5, e5, hd5, hi39_5, ho5⟩ := step_addrCopy_opt 39 13 m4 e4.safe_end
  have hm4_13 : m4.index 13 = d := by
    rw [ho4 13 (by decide) (by decide), ho3 13 (by decide), hi2,
      ho1 13 (by decide) (by decide) (by decide) (by decide), hfr.idxD]
  rw [hm4_13] at hi39_5
  have hm5_31 : m5.index 31 = k :=
    (ho5 31 (by decide)).trans ((ho4 31 (by decide) (by decide)).trans hm3_31)
  obtain ⟨m6, k6, hk6, e6, hd6, hi39_6, ho6⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 31) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hm5_31] at hk6; rw [hi39_5, hm5_31] at hi39_6
  have hm6_data : m6.data = m2.data := hd6.trans (hd5.trans (hd4.trans hd3))
  have heval : Block.Eval (Memory.AllData P) jointMBody1 m_st
      (k1 + (1 + (1 + (k4 + (1 + k6))))) m6 :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))
  refine ⟨m6, k1 + (1 + (1 + (k4 + (1 + k6)))), ?_, heval, ?_, ?_,
    (ho6 9 (by decide) (by decide)).trans ((ho5 9 (by decide)).trans hi9_4),
    hi39_6, ?_, ?_, ?_⟩
  · have hk1' := loadSavedEntry_bound_opt hk1 (by omega) (Nat.zero_le m) (by omega)
    have hm_le := opt_m_le_S2 m d
    have hS1 := opt_one_le_S2 m d
    unfold polyBound
    linarith only [hk1', hk4, hk6, hk, hm_le, hS1]
  · rw [hm6_data, hd2, Function.update_of_ne (by decide), hd1, Function.update_self]
  · rw [hm6_data, hd2, Function.update_self]
  · intro idx
    rw [hm6_data, hd2, Function.update_of_ne (by omega), hd1, Function.update_of_ne (by omega)]
  · intro idx hodd h1 h5
    rw [hm6_data, hd2, Function.update_of_ne h5, hd1, Function.update_of_ne h1]
  · intro r h5 h7 h9 h35 h37 h39
    rw [ho6 r h39 h5, ho5 r h39, ho4 r h9 h5, ho3 r h9, hi2, ho1 r h5 h7 h35 h37]

def jointMBody2 : Block :=
  .seq (writeEvenCell 9 39 27 5)
  (.seq (writeEvenCell 45 39 27 1)
    (writeEvenCell 29 31 27 1))

private theorem jointMBody2_correct {P : K → Prop} {m d k : Nat}
    (hk : k < m)
    (m6 : Memory K) (hm6 : m6.AllData P)
    (hi9 : m6.index 9 = m + k) (hi31 : m6.index 31 = k) (hi39 : m6.index 39 = d + k)
    (hi27 : m6.index 27 = d + m) (hi29 : m6.index 29 = (((m + m) + d) + d) + 1)
    (hi45 : m6.index 45 = ((m + m) + d) + d) :
    ∃ m9 kb, kb ≤ polyBound 350 2 (m + d) ∧
      Block.Eval (Memory.AllData P) jointMBody2 m6 kb m9 ∧
      (∀ idx, m9.data (2 * idx) =
        if idx = ((((m + m) + d) + d) + 1) * (d + m) + k then m6.data 1
        else if idx = (((m + m) + d) + d) * (d + m) + (d + k) then m6.data 1
        else if idx = (m + k) * (d + m) + (d + k) then m6.data 5
        else m6.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → m9.data idx = m6.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 35 → r ≠ 37 → m9.index r = m6.index r) := by
  obtain ⟨m7, kw1, hkw1, ew1, hd7, how1⟩ :=
    writeEvenCell_correct (rowReg := 9) (colReg := 39) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) m6 hm6
  rw [hi9, hi39, hi27] at hkw1 hd7
  have hm7_45 : m7.index 45 = ((m + m) + d) + d :=
    (how1 45 (by decide) (by decide) (by decide) (by decide)).trans hi45
  have hm7_39 : m7.index 39 = d + k :=
    (how1 39 (by decide) (by decide) (by decide) (by decide)).trans hi39
  have hm7_27 : m7.index 27 = d + m :=
    (how1 27 (by decide) (by decide) (by decide) (by decide)).trans hi27
  have hm7_d1 : m7.data 1 = m6.data 1 := by rw [hd7, Function.update_of_ne (by omega)]
  obtain ⟨m8, kw2, hkw2, ew2, hd8, how2⟩ :=
    writeEvenCell_correct (rowReg := 45) (colReg := 39) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) m7 ew1.safe_end
  rw [hm7_45, hm7_39, hm7_27] at hkw2 hd8
  rw [hm7_d1] at hd8
  have hm8_29 : m8.index 29 = (((m + m) + d) + d) + 1 :=
    (how2 29 (by decide) (by decide) (by decide) (by decide)).trans
      ((how1 29 (by decide) (by decide) (by decide) (by decide)).trans hi29)
  have hm8_31 : m8.index 31 = k :=
    (how2 31 (by decide) (by decide) (by decide) (by decide)).trans
      ((how1 31 (by decide) (by decide) (by decide) (by decide)).trans hi31)
  have hm8_27 : m8.index 27 = d + m :=
    (how2 27 (by decide) (by decide) (by decide) (by decide)).trans hm7_27
  have hm8_d1 : m8.data 1 = m6.data 1 := by rw [hd8, Function.update_of_ne (by omega), hm7_d1]
  obtain ⟨m9, kw3, hkw3, ew3, hd9, how3⟩ :=
    writeEvenCell_correct (rowReg := 29) (colReg := 31) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) m8 ew2.safe_end
  rw [hm8_29, hm8_31, hm8_27] at hkw3 hd9
  rw [hm8_d1] at hd9
  refine ⟨m9, kw1 + (kw2 + kw3), ?_, ew1.seq (ew2.seq ew3), ?_, ?_, ?_⟩
  · have hkw1' := writeEvenCell_bound_opt hkw1 (by omega) rfl (by omega)
    have hkw2' := writeEvenCell_bound_opt hkw2 (by omega) rfl (by omega)
    have hkw3' := writeEvenCell_bound_opt hkw3 (le_refl _) rfl (by omega)
    unfold polyBound
    linarith only [hkw1', hkw2', hkw3']
  · intro idx
    by_cases he3 : idx = ((((m + m) + d) + d) + 1) * (d + m) + k
    · subst he3; rw [ite_pos_opt rfl, hd9, Function.update_self]
    · rw [ite_neg_opt he3, hd9, Function.update_of_ne (by omega)]
      by_cases he2 : idx = (((m + m) + d) + d) * (d + m) + (d + k)
      · subst he2; rw [ite_pos_opt rfl, hd8, Function.update_self]
      · rw [ite_neg_opt he2, hd8, Function.update_of_ne (by omega)]
        by_cases he1 : idx = (m + k) * (d + m) + (d + k)
        · subst he1; rw [ite_pos_opt rfl, hd7, Function.update_self]
        · rw [ite_neg_opt he1, hd7, Function.update_of_ne (by omega)]
  · intro idx hodd
    rw [hd9, Function.update_of_ne (odd_ne_two_mul_opt hodd),
      hd8, Function.update_of_ne (odd_ne_two_mul_opt hodd),
      hd7, Function.update_of_ne (odd_ne_two_mul_opt hodd)]
  · intro r h5 h7 h35 h37
    rw [how3 r h5 h7 h35 h37, how2 r h5 h7 h35 h37, how1 r h5 h7 h35 h37]

def assembleJointVectorsM : Block :=
  Block.forRange 31 11 (.seq jointMBody1 jointMBody2)

private theorem assembleJointVectorsM_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hPm1 : P (-1))
    (s : Memory K) (hframe : LPOptFrameState A b c P s)
    (hevI : ∀ i, s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 640 3 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleJointVectorsM s k t ∧
      LPOptFrameState A b c P t ∧
      (∀ i, t.index (2 * i) = 0) ∧
      (∀ (u : Nat) (hu : u < m),
        t.data (2 * ((m + u) * (d + m) + (d + u))) = -1 ∧
        t.data (2 * ((((m + m) + d) + d) * (d + m) + (d + u))) = b ⟨u, hu⟩ ∧
        t.data (2 * (((((m + m) + d) + d) + 1) * (d + m) + u)) = b ⟨u, hu⟩) ∧
      (∀ idx,
        (∀ u < m,
          idx ≠ (m + u) * (d + m) + (d + u) ∧
          idx ≠ (((m + m) + d) + d) * (d + m) + (d + u) ∧
          idx ≠ ((((m + m) + d) + d) + 1) * (d + m) + u) →
        t.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let D_j := d + m
  let M_j := (((m + m) + d) + d) + 1
  let I : Nat → Memory K → Prop := fun k m_st =>
    m_st.index 31 = k ∧
      LPOptFrameState A b c P m_st ∧
      (∀ i, m_st.index (2 * i) = 0) ∧
      (∀ (u : Nat) (hu : u < k) (hum : u < m),
        m_st.data (2 * ((m + u) * D_j + (d + u))) = -1 ∧
        m_st.data (2 * ((((m + m) + d) + d) * D_j + (d + u))) = b ⟨u, hum⟩ ∧
        m_st.data (2 * (M_j * D_j + u)) = b ⟨u, hum⟩) ∧
      (∀ idx,
        (∀ u < k,
          idx ≠ (m + u) * D_j + (d + u) ∧
          idx ≠ (((m + m) + d) + d) * D_j + (d + u) ∧
          idx ≠ M_j * D_j + u) →
        m_st.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → m_st.data idx = s.data idx)
  obtain ⟨t, k_tot, hk_tot, heval, htI⟩ :=
    Block.Eval.forRange_invariant 31 11 m (polyBound 630 2 (m + d)) I s hframe.allData
      ⟨by simp,
        LPOptFrameState.preserve_scratch hframe hframe.allData (fun _ _ _ _ _ _ => rfl)
          (fun r _ _ _ _ h31 _ _ _ _ => by simp [Memory.putIndex, h31]),
        fun i => by
          have hne : 2 * i ≠ 31 := by omega
          simpa [Memory.putIndex, hne] using hevI i,
        fun _ hu => False.elim (Nat.not_lt_zero _ hu),
        fun _ _ => rfl,
        fun _ _ _ _ _ => rfl⟩
      (fun k m_st ⟨hk31, hfr, _⟩ => ⟨hfr.allData, hk31, hfr.idxM⟩)
      (fun k hk m_st ⟨hk31, hfr, hevIk, hdone, hrest, hodd⟩ => by
        obtain ⟨m6, ka, hka, ea, hd1_6, hd5_6, hi9_6, hi39_6, hev6, hodd6, ho6⟩ :=
          jointMBody1_correct hk hPm1 m_st hfr hk31
        obtain ⟨m9, kb, hkb, eb, hev9, hodd9, ho9⟩ :=
          jointMBody2_correct hk m6 ea.safe_end hi9_6
            ((ho6 31 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hk31)
            hi39_6
            ((ho6 27 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hfr.idxDJoint)
            ((ho6 29 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hfr.idxMJoint)
            ((ho6 45 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)).trans hfr.idx2M2D)
        have hkeepI (r : Nat) (h5 : r ≠ 5) (h7 : r ≠ 7) (h9 : r ≠ 9) (h35 : r ≠ 35)
            (h37 : r ≠ 37) (h39 : r ≠ 39) : m9.index r = m_st.index r :=
          (ho9 r h5 h7 h35 h37).trans (ho6 r h5 h7 h9 h35 h37 h39)
        have hm9_31 : m9.index 31 = k :=
          (hkeepI 31 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hk31
        have hm9_even (idx : Nat) :
            m9.data (2 * idx) =
              if idx = M_j * D_j + k then b ⟨k, hk⟩
              else if idx = (((m + m) + d) + d) * D_j + (d + k) then b ⟨k, hk⟩
              else if idx = (m + k) * D_j + (d + k) then -1
              else m_st.data (2 * idx) := by
          rw [hev9 idx, hd1_6, hd5_6, hev6 idx]
        have hk_sum : ka + kb ≤ polyBound 630 2 (m + d) := by
          unfold polyBound at hka hkb ⊢
          linarith only [hka, hkb]
        have hlt_MD (r u : Nat) (hr : r < M_j) (hu : u < m) : r * D_j + (d + u) < M_j * D_j := by
          have : r * D_j + (d + u) < (r + 1) * D_j := by rw [Nat.succ_mul]; dsimp [D_j]; omega
          have : (r + 1) * D_j ≤ M_j * D_j := Nat.mul_le_mul_right D_j hr
          omega
        refine ⟨m9, ka + kb, hk_sum, ea.seq eb, ?_⟩
        rw [hm9_31]
        refine ⟨by simp,
          LPOptFrameState.preserve_scratch (s := m_st) hfr eb.safe_end
            (fun idx hodd_i h1 h5 _ _ =>
              by simp only [Memory.putIndex]; exact (hodd9 idx hodd_i).trans (hodd6 idx hodd_i h1 h5))
            (fun r _ h5 h7 h9 h31 _ h35 h37 h39 => by
              simp only [Memory.putIndex, Function.update_of_ne h31]
              exact hkeepI r h5 h7 h9 h35 h37 h39),
          fun i => by
            have hne : 2 * i ≠ 31 := by omega
            simp only [Memory.putIndex, Function.update_of_ne hne]
            exact (hkeepI (2 * i) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans (hevIk i),
          ?_, ?_, ?_⟩
        · intro u hu hum
          simp only [Memory.putIndex]
          have hp1_lt (v : Nat) (hv : v < m) : (m + v) * D_j + (d + v) < M_j * D_j :=
            hlt_MD (m + v) v (by dsimp [M_j]; omega) hv
          have hp2_lt (v : Nat) (hv : v < m) : (((m + m) + d) + d) * D_j + (d + v) < M_j * D_j :=
            hlt_MD (((m + m) + d) + d) v (by dsimp [M_j]; omega) hv
          have hp12_ne (v₁ v₂ : Nat) (hv₁ : v₁ < m) (hv₂ : v₂ < m) :
              (m + v₁) * D_j + (d + v₁) ≠ (((m + m) + d) + d) * D_j + (d + v₂) := by
            intro heq
            have := (flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq).1
            omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt_u | rfl
          · have hne_uk : u ≠ k := by omega
            obtain ⟨h1, h2, h3⟩ := hdone u hlt_u hum
            refine ⟨?_, ?_, ?_⟩
            · have := hp1_lt u hum
              rw [hm9_even ((m + u) * D_j + (d + u)),
                ite_neg_opt (by omega),
                ite_neg_opt (hp12_ne u k hum hk),
                ite_neg_opt (fun heq => by
                  have := (flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq).2
                  omega),
                h1]
            · have := hp2_lt u hum
              rw [hm9_even ((((m + m) + d) + d) * D_j + (d + u)),
                ite_neg_opt (by omega),
                ite_neg_opt (fun heq => by
                  have := (flatten_inj_opt (by dsimp [D_j]; omega) (by dsimp [D_j]; omega) heq).2
                  omega),
                ite_neg_opt (Ne.symm (hp12_ne k u hk hum)),
                h2]
            · have h1k := hp1_lt k hk
              have h2k := hp2_lt k hk
              rw [hm9_even (M_j * D_j + u),
                ite_neg_opt (by omega),
                ite_neg_opt (by omega),
                ite_neg_opt (by omega),
                h3]
          · have h1k := hp1_lt u hum
            have h2k := hp2_lt u hum
            refine ⟨?_, ?_, ?_⟩
            · rw [hm9_even ((m + u) * D_j + (d + u)),
                ite_neg_opt (by omega),
                ite_neg_opt (hp12_ne u u hum hum),
                ite_pos_opt rfl]
            · rw [hm9_even ((((m + m) + d) + d) * D_j + (d + u)),
                ite_neg_opt (by omega),
                ite_pos_opt rfl]
            · rw [hm9_even (M_j * D_j + u), ite_pos_opt rfl]
        · intro idx hnot
          simp only [Memory.putIndex]
          have hcur := hnot k (Nat.lt_succ_self k)
          rw [hm9_even idx, ite_neg_opt hcur.2.2, ite_neg_opt hcur.2.1, ite_neg_opt hcur.1]
          exact hrest idx (fun u hu => hnot u (Nat.lt_succ_of_lt hu))
        · intro idx hodd_idx h1 h3 h5
          simp only [Memory.putIndex]
          exact ((hodd9 idx hodd_idx).trans (hodd6 idx hodd_idx h1 h5)).trans
            (hodd idx hodd_idx h1 h3 h5))
  rcases htI with ⟨_, hfr_t, hevI_t, hdone_t, hrest_t, hodd_t⟩
  refine ⟨t, k_tot, forRange_opt_bound_S3 (Nat.le_add_right m d) (by omega),
    heval, hfr_t, hevI_t,
    fun u hu => hdone_t u hu hu, hrest_t, hodd_t⟩

def jointDBody1 : Block :=
  .seq (loadSavedEntry 17 3 33 13 21 1)
  (.seq (.op (.sub 5 3 1))
  (.seq (writeEvenCell 45 33 27 5)
  (.seq (.op (.addrCopy 9 41))
    (Frame.addrAdd 9 33 5))))

private theorem jointDBody1_correct {P : K → Prop} {m d j : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hj : j < d) (hPneg : ∀ x, P x → P (-x))
    (m_st : Memory K) (hfr : LPOptFrameState A b c P m_st)
    (hj33 : m_st.index 33 = j) :
    ∃ m5 ka, ka ≤ polyBound 370 2 (m + d) ∧
      Block.Eval (Memory.AllData P) jointDBody1 m_st ka m5 ∧
      m5.data 1 = c ⟨j, hj⟩ ∧
      m5.data 5 = -c ⟨j, hj⟩ ∧
      m5.index 9 = (m + m) + j ∧
      (∀ idx, m5.data (2 * idx) =
        if idx = (((m + m) + d) + d) * (d + m) + j then -c ⟨j, hj⟩ else m_st.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 5 → m5.data idx = m_st.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → r ≠ 37 → m5.index r = m_st.index r) := by
  obtain ⟨m1, k1, hk1, e1, hd1, ho1⟩ :=
    loadSavedEntry_correct (offBaseReg := 17) (rowReg := 3) (colReg := 33) (colsReg := 13)
      (baseOddReg := 21) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) m_st hfr.allData
  rw [hfr.idxLP, hfr.indexZero3, hj33, hfr.idxD, hfr.idxBaseOdd] at hk1 hd1
  have hvalC : m_st.data ((2 * (m * d + m + d) + 11) + 2 * ((m * d + m) + (0 * d + j))) =
      c ⟨j, hj⟩ := by
    rw [Nat.zero_mul, Nat.zero_add, hfr.savedTape ((m * d + m) + j) (by omega)]
    change ((lpOptInput A b c)[(m * d + m) + j]?).getD 0 = c ⟨j, hj⟩
    rw [lpOptInput_getElem?_c A b c hj]; rfl
  rw [hvalC] at hd1
  have hm1_d3 : m1.data 3 = 0 := by rw [hd1, Function.update_of_ne (by decide), hfr.dataZero3]
  have hm1_d1 : m1.data 1 = c ⟨j, hj⟩ := by rw [hd1, Function.update_self]
  have hPC : P (c ⟨j, hj⟩) := by rw [← hm1_d1]; exact e1.safe_end 1
  obtain ⟨m2, e2, hd2, hi2⟩ := step_sub_opt 5 3 1 m1 e1.safe_end
    (by rw [hm1_d3, hm1_d1, zero_sub]; exact hPneg _ hPC)
  rw [hm1_d3, hm1_d1, zero_sub] at hd2
  have hm2_45 : m2.index 45 = ((m + m) + d) + d := by
    rw [hi2, ho1 45 (by decide) (by decide) (by decide) (by decide), hfr.idx2M2D]
  have hm2_33 : m2.index 33 = j := by
    rw [hi2, ho1 33 (by decide) (by decide) (by decide) (by decide), hj33]
  have hm2_27 : m2.index 27 = d + m := by
    rw [hi2, ho1 27 (by decide) (by decide) (by decide) (by decide), hfr.idxDJoint]
  have hm2_d5 : m2.data 5 = -c ⟨j, hj⟩ := by rw [hd2, Function.update_self]
  obtain ⟨m3, kw1, hkw1, ew1, hd3, how1⟩ :=
    writeEvenCell_correct (rowReg := 45) (colReg := 33) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_45, hm2_33, hm2_27] at hkw1 hd3
  rw [hm2_d5] at hd3
  obtain ⟨m4, e4, hd4, hi9_4, ho4⟩ := step_addrCopy_opt 9 41 m3 ew1.safe_end
  have hm3_41 : m3.index 41 = m + m := by
    rw [how1 41 (by decide) (by decide) (by decide) (by decide), hi2,
      ho1 41 (by decide) (by decide) (by decide) (by decide), hfr.idx2M]
  rw [hm3_41] at hi9_4
  have hm4_33 : m4.index 33 = j :=
    (ho4 33 (by decide)).trans
      ((how1 33 (by decide) (by decide) (by decide) (by decide)).trans hm2_33)
  obtain ⟨m5, k4, hk4, e5, hd5, hi9_5, ho5⟩ :=
    Frame.addrAdd_correct (dst := 9) (addend := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hm4_33] at hk4; rw [hi9_4, hm4_33] at hi9_5
  have hm5_data : m5.data = m3.data := hd5.trans hd4
  have heval : Block.Eval (Memory.AllData P) jointDBody1 m_st (k1 + (1 + (kw1 + (1 + k4)))) m5 :=
    e1.seq (e2.seq (ew1.seq (e4.seq e5)))
  refine ⟨m5, k1 + (1 + (kw1 + (1 + k4))), ?_, heval, ?_, ?_, hi9_5, ?_, ?_, ?_⟩
  · have hk1' := loadSavedEntry_bound_opt hk1 (by omega) (Nat.zero_le m) (by omega)
    have hkw1' := writeEvenCell_bound_opt hkw1 (by omega) rfl (by omega)
    have hd_le := opt_d_le_S2 m d
    have hS1 := opt_one_le_S2 m d
    unfold polyBound
    linarith only [hk1', hkw1', hk4, hj, hd_le, hS1]
  · rw [hm5_data, hd3, Function.update_of_ne (by omega), hd2,
      Function.update_of_ne (by decide), hm1_d1]
  · rw [hm5_data, hd3, Function.update_of_ne (by omega), hm2_d5]
  · intro idx
    rw [hm5_data]
    by_cases he : idx = (((m + m) + d) + d) * (d + m) + j
    · subst he; rw [ite_pos_opt rfl, hd3, Function.update_self]
    · rw [ite_neg_opt he, hd3, Function.update_of_ne (by omega), hd2,
        Function.update_of_ne (by omega), hd1, Function.update_of_ne (by omega)]
  · intro idx hodd h1 h5
    rw [hm5_data, hd3, Function.update_of_ne (odd_ne_two_mul_opt hodd),
      hd2, Function.update_of_ne h5, hd1, Function.update_of_ne h1]
  · intro r h5 h7 h9 h35 h37
    rw [ho5 r h9 h5, ho4 r h9, how1 r h5 h7 h35 h37, hi2, ho1 r h5 h7 h35 h37]

def jointDBody2 : Block :=
  .seq (writeEvenCell 29 9 27 1)
  (.seq (.op (.addrCopy 9 43))
  (.seq (Frame.addrAdd 9 33 5)
    (writeEvenCell 29 9 27 5)))

private theorem jointDBody2_correct {P : K → Prop} {m d j : Nat}
    (hj : j < d)
    (m5 : Memory K) (hm5 : m5.AllData P)
    (hi9 : m5.index 9 = (m + m) + j) (hi33 : m5.index 33 = j)
    (hi27 : m5.index 27 = d + m) (hi29 : m5.index 29 = (((m + m) + d) + d) + 1)
    (hi43 : m5.index 43 = (m + m) + d) :
    ∃ m9 kb, kb ≤ polyBound 240 2 (m + d) ∧
      Block.Eval (Memory.AllData P) jointDBody2 m5 kb m9 ∧
      (∀ idx, m9.data (2 * idx) =
        if idx = ((((m + m) + d) + d) + 1) * (d + m) + (((m + m) + d) + j) then m5.data 5
        else if idx = ((((m + m) + d) + d) + 1) * (d + m) + ((m + m) + j) then m5.data 1
        else m5.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → m9.data idx = m5.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → r ≠ 37 → m9.index r = m5.index r) := by
  obtain ⟨m6, kw1, hkw1, ew1, hd6, how1⟩ :=
    writeEvenCell_correct (rowReg := 29) (colReg := 9) (strideReg := 27) (valScalarReg := 1)
      (by decide) (by decide) (by decide) m5 hm5
  rw [hi29, hi9, hi27] at hkw1 hd6
  obtain ⟨m7, e7, hd7, hi9_7, ho7⟩ := step_addrCopy_opt 9 43 m6 ew1.safe_end
  have hm6_43 : m6.index 43 = (m + m) + d :=
    (how1 43 (by decide) (by decide) (by decide) (by decide)).trans hi43
  rw [hm6_43] at hi9_7
  have hm7_33 : m7.index 33 = j :=
    (ho7 33 (by decide)).trans
      ((how1 33 (by decide) (by decide) (by decide) (by decide)).trans hi33)
  obtain ⟨m8, k8, hk8, e8, hd8, hi9_8, ho8⟩ :=
    Frame.addrAdd_correct (dst := 9) (addend := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m7 e7.safe_end
  rw [hm7_33] at hk8; rw [hi9_7, hm7_33] at hi9_8
  have hm8_29 : m8.index 29 = (((m + m) + d) + d) + 1 := by
    rw [ho8 29 (by decide) (by decide), ho7 29 (by decide),
      how1 29 (by decide) (by decide) (by decide) (by decide), hi29]
  have hm8_27 : m8.index 27 = d + m := by
    rw [ho8 27 (by decide) (by decide), ho7 27 (by decide),
      how1 27 (by decide) (by decide) (by decide) (by decide), hi27]
  have hm8_data : m8.data = m6.data := hd8.trans hd7
  have hm8_d5 : m8.data 5 = m5.data 5 := by rw [hm8_data, hd6, Function.update_of_ne (by omega)]
  obtain ⟨m9, kw2, hkw2, ew2, hd9, how2⟩ :=
    writeEvenCell_correct (rowReg := 29) (colReg := 9) (strideReg := 27) (valScalarReg := 5)
      (by decide) (by decide) (by decide) m8 e8.safe_end
  rw [hm8_29, hi9_8, hm8_27] at hkw2 hd9
  rw [hm8_d5] at hd9
  refine ⟨m9, kw1 + (1 + (k8 + kw2)), ?_, ew1.seq (e7.seq (e8.seq ew2)), ?_, ?_, ?_⟩
  · have hkw1' := writeEvenCell_bound_opt hkw1 (le_refl _) rfl (by omega)
    have hkw2' := writeEvenCell_bound_opt hkw2 (le_refl _) rfl (by omega)
    have hd_le := opt_d_le_S2 m d
    have hS1 := opt_one_le_S2 m d
    unfold polyBound
    linarith only [hkw1', hkw2', hk8, hj, hd_le, hS1]
  · intro idx
    by_cases he2 : idx = ((((m + m) + d) + d) + 1) * (d + m) + (((m + m) + d) + j)
    · subst he2; rw [ite_pos_opt rfl, hd9, Function.update_self]
    · rw [ite_neg_opt he2, hd9, Function.update_of_ne (by omega), hm8_data]
      by_cases he1 : idx = ((((m + m) + d) + d) + 1) * (d + m) + ((m + m) + j)
      · subst he1; rw [ite_pos_opt rfl, hd6, Function.update_self]
      · rw [ite_neg_opt he1, hd6, Function.update_of_ne (by omega)]
  · intro idx hodd
    rw [hd9, Function.update_of_ne (odd_ne_two_mul_opt hodd), hm8_data,
      hd6, Function.update_of_ne (odd_ne_two_mul_opt hodd)]
  · intro r h5 h7 h9 h35 h37
    rw [how2 r h5 h7 h35 h37, ho8 r h9 h5, ho7 r h9, how1 r h5 h7 h35 h37]

def assembleJointVectorsD : Block :=
  Block.forRange 33 13 (.seq jointDBody1 jointDBody2)

private theorem assembleJointVectorsD_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : LPOptFrameState A b c P s)
    (hevI : ∀ i, s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 620 3 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleJointVectorsD s k t ∧
      LPOptFrameState A b c P t ∧
      (∀ i, t.index (2 * i) = 0) ∧
      (∀ (u : Nat) (hu : u < d),
        t.data (2 * ((((m + m) + d) + d) * (d + m) + u)) = -c ⟨u, hu⟩ ∧
        t.data (2 * (((((m + m) + d) + d) + 1) * (d + m) + ((m + m) + u))) = c ⟨u, hu⟩ ∧
        t.data (2 * (((((m + m) + d) + d) + 1) * (d + m) + (((m + m) + d) + u))) = -c ⟨u, hu⟩) ∧
      (∀ idx,
        (∀ u < d,
          idx ≠ (((m + m) + d) + d) * (d + m) + u ∧
          idx ≠ ((((m + m) + d) + d) + 1) * (d + m) + ((m + m) + u) ∧
          idx ≠ ((((m + m) + d) + d) + 1) * (d + m) + (((m + m) + d) + u)) →
        t.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let D_j := d + m
  let M_j := (((m + m) + d) + d) + 1
  let I : Nat → Memory K → Prop := fun j m_st =>
    m_st.index 33 = j ∧
      LPOptFrameState A b c P m_st ∧
      (∀ i, m_st.index (2 * i) = 0) ∧
      (∀ (u : Nat) (hu : u < j) (hud : u < d),
        m_st.data (2 * ((((m + m) + d) + d) * D_j + u)) = -c ⟨u, hud⟩ ∧
        m_st.data (2 * (M_j * D_j + ((m + m) + u))) = c ⟨u, hud⟩ ∧
        m_st.data (2 * (M_j * D_j + (((m + m) + d) + u))) = -c ⟨u, hud⟩) ∧
      (∀ idx,
        (∀ u < j,
          idx ≠ (((m + m) + d) + d) * D_j + u ∧
          idx ≠ M_j * D_j + ((m + m) + u) ∧
          idx ≠ M_j * D_j + (((m + m) + d) + u)) →
        m_st.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → m_st.data idx = s.data idx)
  obtain ⟨t, k_tot, hk_tot, heval, htI⟩ :=
    Block.Eval.forRange_invariant 33 13 d (polyBound 610 2 (m + d)) I s hframe.allData
      ⟨by simp,
        LPOptFrameState.preserve_scratch hframe hframe.allData (fun _ _ _ _ _ _ => rfl)
          (fun r _ _ _ _ _ h33 _ _ _ => by simp [Memory.putIndex, h33]),
        fun i => by
          have hne : 2 * i ≠ 33 := by omega
          simpa [Memory.putIndex, hne] using hevI i,
        fun _ hu => False.elim (Nat.not_lt_zero _ hu),
        fun _ _ => rfl,
        fun _ _ _ _ _ => rfl⟩
      (fun j m_st ⟨hj33, hfr, _⟩ => ⟨hfr.allData, hj33, hfr.idxD⟩)
      (fun j hj m_st ⟨hj33, hfr, hevIj, hdone, hrest, hodd⟩ => by
        obtain ⟨m5, ka, hka, ea, hd1_5, hd5_5, hi9_5, hev5, hodd5, ho5⟩ :=
          jointDBody1_correct hj hPneg m_st hfr hj33
        obtain ⟨m9, kb, hkb, eb, hev9, hodd9, ho9⟩ :=
          jointDBody2_correct hj m5 ea.safe_end hi9_5
            ((ho5 33 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hj33)
            ((ho5 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr.idxDJoint)
            ((ho5 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr.idxMJoint)
            ((ho5 43 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr.idx2MD)
        have hkeepI (r : Nat) (h5 : r ≠ 5) (h7 : r ≠ 7) (h9 : r ≠ 9) (h35 : r ≠ 35)
            (h37 : r ≠ 37) : m9.index r = m_st.index r :=
          (ho9 r h5 h7 h9 h35 h37).trans (ho5 r h5 h7 h9 h35 h37)
        have hm9_33 : m9.index 33 = j :=
          (hkeepI 33 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hj33
        have hm9_even (idx : Nat) :
            m9.data (2 * idx) =
              if idx = M_j * D_j + (((m + m) + d) + j) then -c ⟨j, hj⟩
              else if idx = M_j * D_j + ((m + m) + j) then c ⟨j, hj⟩
              else if idx = (((m + m) + d) + d) * D_j + j then -c ⟨j, hj⟩
              else m_st.data (2 * idx) := by
          rw [hev9 idx, hd5_5, hd1_5, hev5 idx]
        have hk_sum : ka + kb ≤ polyBound 610 2 (m + d) := by
          unfold polyBound at hka hkb ⊢
          linarith only [hka, hkb]
        have hq1_lt (v : Nat) (hv : v < d) : (((m + m) + d) + d) * D_j + v < M_j * D_j := by
          dsimp [M_j, D_j]; rw [Nat.succ_mul]; omega
        refine ⟨m9, ka + kb, hk_sum, ea.seq eb, ?_⟩
        rw [hm9_33]
        refine ⟨by simp,
          LPOptFrameState.preserve_scratch (s := m_st) hfr eb.safe_end
            (fun idx hodd_i h1 h5 _ _ => by
              simp only [Memory.putIndex]
              exact (hodd9 idx hodd_i).trans (hodd5 idx hodd_i h1 h5))
            (fun r _ h5 h7 h9 _ h33 h35 h37 _ => by
              simp only [Memory.putIndex, Function.update_of_ne h33]
              exact hkeepI r h5 h7 h9 h35 h37),
          fun i => by
            have hne : 2 * i ≠ 33 := by omega
            simp only [Memory.putIndex, Function.update_of_ne hne]
            exact (hkeepI (2 * i) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans (hevIj i),
          ?_, ?_, ?_⟩
        · intro u hu hud
          simp only [Memory.putIndex]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt_u | rfl
          · obtain ⟨h1, h2, h3⟩ := hdone u hlt_u hud
            have h1u := hq1_lt u hud
            have h1j := hq1_lt j hj
            refine ⟨?_, ?_, ?_⟩
            · rw [hm9_even ((((m + m) + d) + d) * D_j + u),
                ite_neg_opt (by omega), ite_neg_opt (by omega), ite_neg_opt (by omega), h1]
            · rw [hm9_even (M_j * D_j + ((m + m) + u)),
                ite_neg_opt (by omega), ite_neg_opt (by omega), ite_neg_opt (by omega), h2]
            · rw [hm9_even (M_j * D_j + (((m + m) + d) + u)),
                ite_neg_opt (by omega), ite_neg_opt (by omega), ite_neg_opt (by omega), h3]
          · have h1u := hq1_lt u hud
            refine ⟨?_, ?_, ?_⟩
            · rw [hm9_even ((((m + m) + d) + d) * D_j + u),
                ite_neg_opt (by omega), ite_neg_opt (by omega), ite_pos_opt rfl]
            · rw [hm9_even (M_j * D_j + ((m + m) + u)),
                ite_neg_opt (by omega), ite_pos_opt rfl]
            · rw [hm9_even (M_j * D_j + (((m + m) + d) + u)), ite_pos_opt rfl]
        · intro idx hnot
          simp only [Memory.putIndex]
          have hcur := hnot j (Nat.lt_succ_self j)
          rw [hm9_even idx, ite_neg_opt hcur.2.2, ite_neg_opt hcur.2.1, ite_neg_opt hcur.1]
          exact hrest idx (fun u hu => hnot u (Nat.lt_succ_of_lt hu))
        · intro idx hodd_idx h1 h3 h5
          simp only [Memory.putIndex]
          exact ((hodd9 idx hodd_idx).trans (hodd5 idx hodd_idx h1 h5)).trans
            (hodd idx hodd_idx h1 h3 h5))
  rcases htI with ⟨_, hfr_t, hevI_t, hdone_t, hrest_t, hodd_t⟩
  refine ⟨t, k_tot, forRange_opt_bound_S3 (Nat.le_add_left d m) (by omega),
    heval, hfr_t, hevI_t,
    fun u hu => hdone_t u hu hu, hrest_t, hodd_t⟩

def assembleJointDims : Block :=
  .seq (Frame.addrDouble 0 29 5)
    (Frame.addrDouble 2 27 5)

private theorem assembleJointDims_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (s : Memory K) (hframe : LPOptFrameState A b c P s)
    (hevI : ∀ i, s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 35 1 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleJointDims s k t ∧
      LPOptFrameState A b c P t ∧
      t.data = s.data ∧
      t.index 0 = 2 * ((((m + m) + d) + d) + 1) ∧
      t.index 2 = 2 * (d + m) ∧
      (∀ i, 2 ≤ i → t.index (2 * i) = 0) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi0_1, ho1⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 29) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idxMJoint] at hk1 hi0_1
  have hm1_27 : m1.index 27 = d + m := (ho1 27 (by decide) (by decide)).trans hframe.idxDJoint
  obtain ⟨t, k2, hk2, e2, hd2, hi2_2, ho2⟩ :=
    Frame.addrDouble_correct (dst := 2) (src := 27) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_27] at hk2 hi2_2
  have ht_data : t.data = s.data := hd2.trans hd1
  refine ⟨t, k1 + k2, ?_, e1.seq e2,
    LPOptFrameState.preserve_scratch hframe e2.safe_end
      (fun idx _ _ _ _ _ => congrFun ht_data idx)
      (fun r hodd h5 _ _ _ _ _ _ _ =>
        (ho2 r (by omega) h5).trans (ho1 r (by omega) h5)),
    ht_data,
    (ho2 0 (by decide) (by decide)).trans hi0_1,
    hi2_2,
    fun i hi => by
      rw [ho2 (2 * i) (by omega) (by omega), ho1 (2 * i) (by omega) (by omega), hevI i]⟩
  simp only [polyBound, pow_one]
  omega

/-- Assemble `(start [2m + 2d + 1, d + m] (lpInput (lpJointMatrix A b c) (lpJointRHS b c))).memory`
directly inside the even register bank (`2 * r`) from a zeroed even bank, preserving
`LPOptFrameState` and any `SavedOptX0 x₀` in the odd bank. -/
def assembleJointLP : Block :=
  .seq assembleJointMatrixA
    (.seq assembleJointVectorsM
      (.seq assembleJointVectorsD assembleJointDims))

theorem assembleJointLP_correct {P : K → Prop} {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    (hPm1 : P (-1)) (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : LPOptFrameState A b c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 2000 4 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleJointLP s k t ∧
      LPOptFrameState A b c P t ∧
      Call.pack
        (start [(((m + m) + d) + d) + 1, d + m]
          (lpInput (lpJointMatrix A b c) (lpJointRHS b c))).memory
        (Call.oddFrame t) = t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let M_j := (((m + m) + d) + d) + 1
  let D_j := d + m
  obtain ⟨t1, k1, hk1, e1, hfr1, hevI1, hA_done, hA_zero, hodd1⟩ :=
    assembleJointMatrixA_correct hPneg s hframe heven
  obtain ⟨t2, k2, hk2, e2, hfr2, hevI2, hM_done, hM_rest, hodd2⟩ :=
    assembleJointVectorsM_correct hPm1 t1 hfr1 hevI1
  obtain ⟨t3, k3, hk3, e3, hfr3, hevI3, hD_done, hD_rest, hodd3⟩ :=
    assembleJointVectorsD_correct hPneg t2 hfr2 hevI2
  obtain ⟨t, k4, hk4, e4, hfr4, hdata4, hi0_4, hi2_4, hevI4⟩ :=
    assembleJointDims_correct t3 hfr3 hevI3
  have hlt_MD_col (r col : Nat) (hr : r < M_j) (hc : col < D_j) : r * D_j + col < M_j * D_j := by
    have : r * D_j + col < (r + 1) * D_j := by rw [Nat.succ_mul]; omega
    have : (r + 1) * D_j ≤ M_j * D_j := Nat.mul_le_mul_right D_j hr
    omega
  have hpack :
      Call.pack
        (start [M_j, D_j] (lpInput (lpJointMatrix A b c) (lpJointRHS b c))).memory
        (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      rw [hdata4]
      by_cases hmat : idx < M_j * D_j
      · have hD_pos : 0 < D_j := by
          rcases Nat.eq_zero_or_pos D_j with h0 | hp
          · rw [h0, Nat.mul_zero] at hmat; exact False.elim (Nat.not_lt_zero _ hmat)
          · exact hp
        let r := idx / D_j
        let col := idx % D_j
        have hr : r < M_j := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hmat)
        have hcol : col < D_j := Nat.mod_lt idx hD_pos
        have hdecomp : r * D_j + col = idx := by
          dsimp [r, col]; rw [Nat.mul_comm, Nat.div_add_mod]
        have hcell_lt : r * (d + m) + col < ((((m + m) + d) + d) + 1) * (d + m) :=
          hlt_MD_col r col hr hcol
        have hne_rhs (x : Nat) : r * D_j + col ≠ ((((m + m) + d) + d) + 1) * (d + m) + x := by
          change r * (d + m) + col ≠ _
          omega
        rw [← hdecomp]
        change t3.data (2 * (r * D_j + col)) =
          ((lpInput (lpJointMatrix A b c) (lpJointRHS b c))[r * D_j + col]?).getD 0
        rw [lpInput_getElem?_A _ _ hr hcol]
        simp only [Option.getD_some]
        by_cases hr1 : r < m
        · by_cases hc1 : col < d
          · rw [lpJointMatrix_row1_left A b c hr hr1 hcol hc1]
            rw [hD_rest _ (fun u hu => ⟨fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                hne_rhs _, hne_rhs _⟩),
              hM_rest _ (fun u hu => ⟨fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                hne_rhs _⟩),
              (hA_done r hr1 col hc1).1]
          · have hdc : d ≤ col := Nat.le_of_not_lt hc1
            rw [lpJointMatrix_row1_right A b c hr hr1 hcol hdc]
            rw [hD_rest _ (fun u hu => ⟨fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                hne_rhs _, hne_rhs _⟩),
              hM_rest _ (fun u hu => ⟨fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                hne_rhs _⟩),
              hA_zero _ (fun r' hr' j' hj' => ⟨fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).2; omega,
                fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                fun heq => by
                  have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega⟩)]
        · have hmr : m ≤ r := Nat.le_of_not_lt hr1
          by_cases hr2 : r < m + m
          · by_cases hc1 : col < d
            · rw [lpJointMatrix_row2_left A b c hr hmr hr2 hcol hc1]
              rw [hD_rest _ (fun u hu => ⟨fun heq => by
                    have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                  hne_rhs _, hne_rhs _⟩),
                hM_rest _ (fun u hu => ⟨fun heq => by
                    have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).2; omega,
                  fun heq => by
                    have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                  hne_rhs _⟩),
                hA_zero _ (fun r' hr' j' hj' => ⟨fun heq => by
                    have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                  fun heq => by
                    have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                  fun heq => by
                    have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega⟩)]
            · have hdc : d ≤ col := Nat.le_of_not_lt hc1
              rw [lpJointMatrix_row2_right A b c hr hmr hr2 hcol hdc]
              by_cases hdiag : col - d = r - m
              · rw [ite_pos_opt hdiag]
                let u := r - m
                have hu : u < m := by dsimp [u]; omega
                have hr_eq : r = m + u := by dsimp [u]; omega
                have hc_eq : col = d + u := by dsimp [u]; omega
                have hcell_eq : r * D_j + col = (m + u) * (d + m) + (d + u) := by
                  dsimp [D_j]; rw [hr_eq, hc_eq]
                rw [hD_rest _ (fun v hv => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).2
                      omega,
                    hne_rhs _, hne_rhs _⟩),
                  hcell_eq, (hM_done u hu).1]
              · rw [ite_neg_opt hdiag,
                  hD_rest _ (fun v hv => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    hne_rhs _, hne_rhs _⟩),
                  hM_rest _ (fun u hu => ⟨fun heq => by
                      have hfl := flatten_inj_opt hcol (by dsimp [D_j]; omega) heq
                      omega,
                    fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    hne_rhs _⟩),
                  hA_zero _ (fun r' hr' j' hj' => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega⟩)]
          · have h2mr : m + m ≤ r := Nat.le_of_not_lt hr2
            by_cases hr3 : r < (m + m) + d
            · by_cases hc1 : col < d
              · rw [lpJointMatrix_row3_left A b c hr h2mr hr3 hcol hc1,
                  hD_rest _ (fun u hu => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    hne_rhs _, hne_rhs _⟩),
                  hM_rest _ (fun u hu => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    hne_rhs _⟩),
                  hA_zero _ (fun r' hr' j' hj' => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                    fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).2; omega,
                    fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega⟩)]
              · have hdc : d ≤ col := Nat.le_of_not_lt hc1
                rw [lpJointMatrix_row3_right A b c hr h2mr hr3 hcol hdc]
                let k' := col - d
                let j' := r - (m + m)
                have hk' : k' < m := by dsimp [k', D_j] at *; omega
                have hj' : j' < d := by dsimp [j']; omega
                have hr_eq : r = (m + m) + j' := by dsimp [j']; omega
                have hc_eq : col = d + k' := by dsimp [k']; omega
                have hcell_eq : r * D_j + col = ((m + m) + j') * (d + m) + (d + k') := by
                  dsimp [D_j]; rw [hr_eq, hc_eq]
                rw [hD_rest _ (fun u hu => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1
                      omega,
                    hne_rhs _, hne_rhs _⟩),
                  hM_rest _ (fun u hu => ⟨fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1
                      omega,
                    fun heq => by
                      have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1
                      omega,
                    hne_rhs _⟩),
                  hcell_eq, (hA_done k' hk' j' hj').2.1]
            · have h2mdr : (m + m) + d ≤ r := Nat.le_of_not_lt hr3
              by_cases hr4 : r < ((m + m) + d) + d
              · by_cases hc1 : col < d
                · rw [lpJointMatrix_row4_left A b c hr h2mdr hr4 hcol hc1,
                    hD_rest _ (fun u hu => ⟨fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                      hne_rhs _, hne_rhs _⟩),
                    hM_rest _ (fun u hu => ⟨fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                      fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                      hne_rhs _⟩),
                    hA_zero _ (fun r' hr' j' hj' => ⟨fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                      fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1; omega,
                      fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).2; omega⟩)]
                · have hdc : d ≤ col := Nat.le_of_not_lt hc1
                  rw [lpJointMatrix_row4_right A b c hr h2mdr hr4 hcol hdc]
                  let k' := col - d
                  let j' := r - ((m + m) + d)
                  have hk' : k' < m := by dsimp [k', D_j] at *; omega
                  have hj' : j' < d := by dsimp [j']; omega
                  have hr_eq : r = ((m + m) + d) + j' := by dsimp [j']; omega
                  have hc_eq : col = d + k' := by dsimp [k']; omega
                  have hcell_eq : r * D_j + col = (((m + m) + d) + j') * (d + m) + (d + k') := by
                    dsimp [D_j]; rw [hr_eq, hc_eq]
                  rw [hD_rest _ (fun u hu => ⟨fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1
                        omega,
                      hne_rhs _, hne_rhs _⟩),
                    hM_rest _ (fun u hu => ⟨fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1
                        omega,
                      fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).1
                        omega,
                      hne_rhs _⟩),
                    hcell_eq, (hA_done k' hk' j' hj').2.2]
              · have hr_last : r = ((m + m) + d) + d := by dsimp [M_j] at hr; omega
                by_cases hc1 : col < d
                · have hcell_eq : r * D_j + col = (((m + m) + d) + d) * (d + m) + col := by
                    dsimp [D_j]; rw [hr_last]
                  rw [lpJointMatrix_row5_left A b c hr hr_last hcol hc1, hcell_eq,
                    (hD_done col hc1).1]
                · have hdc : d ≤ col := Nat.le_of_not_lt hc1
                  rw [lpJointMatrix_row5_right A b c hr hr_last hcol hdc]
                  let k' := col - d
                  have hk' : k' < m := by dsimp [k', D_j] at *; omega
                  have hc_eq : col = d + k' := by dsimp [k']; omega
                  have hcell_eq : r * D_j + col = (((m + m) + d) + d) * (d + m) + (d + k') := by
                    dsimp [D_j]; rw [hr_last, hc_eq]
                  rw [hD_rest _ (fun u hu => ⟨fun heq => by
                        have := (flatten_inj_opt hcol (by dsimp [D_j]; omega) heq).2
                        omega,
                      hne_rhs _, hne_rhs _⟩),
                    hcell_eq, (hM_done k' hk').2.1]
      · have hge_MD (x : Nat) (r' col' : Nat) (hr' : r' < (((m + m) + d) + d) + 1)
            (hc' : col' < d + m) (hx : ((((m + m) + d) + d) + 1) * (d + m) ≤ x) :
            x ≠ r' * (d + m) + col' := by
          have := hlt_MD_col r' col' hr' hc'
          dsimp [M_j, D_j] at this
          omega
        by_cases hrhs : idx < M_j * D_j + M_j
        · let r := idx - M_j * D_j
          have hr : r < M_j := by dsimp [r]; omega
          have hidx_eq : M_j * D_j + r = idx := by dsimp [r]; omega
          have hbase_ge : ((((m + m) + d) + d) + 1) * (d + m) ≤ M_j * D_j + r :=
            Nat.le_add_right _ r
          have hrhs_ne (y : Nat) (hy : r ≠ y) :
              M_j * D_j + r ≠ ((((m + m) + d) + d) + 1) * (d + m) + y := by
            change ((((m + m) + d) + d) + 1) * (d + m) + r ≠ _
            omega
          rw [← hidx_eq]
          change t3.data (2 * (M_j * D_j + r)) =
            ((lpInput (lpJointMatrix A b c) (lpJointRHS b c))[M_j * D_j + r]?).getD 0
          rw [lpInput_getElem?_b _ _ hr]
          simp only [Option.getD_some]
          by_cases hr1 : r < m
          · have hcell_eq : M_j * D_j + r = ((((m + m) + d) + d) + 1) * (d + m) + r := rfl
            rw [lpJointRHS_row1 b c hr hr1,
              hD_rest _ (fun u hu => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                hrhs_ne _ (by omega), hrhs_ne _ (by omega)⟩),
              hcell_eq, (hM_done r hr1).2.2]
          · have hmr : m ≤ r := Nat.le_of_not_lt hr1
            by_cases hr2 : r < m + m
            · rw [lpJointRHS_row2 b c hr hmr hr2,
                hD_rest _ (fun u hu => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                  hrhs_ne _ (by omega), hrhs_ne _ (by omega)⟩),
                hM_rest _ (fun u hu => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                  hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                  hrhs_ne _ (by omega)⟩),
                hA_zero _ (fun r' hr' j' hj' => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                  hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                  hge_MD _ _ _ (by omega) (by omega) hbase_ge⟩)]
            · have h2mr : m + m ≤ r := Nat.le_of_not_lt hr2
              by_cases hr3 : r < (m + m) + d
              · rw [lpJointRHS_row3 b c hr h2mr hr3]
                let j' := r - (m + m)
                have hj' : j' < d := by dsimp [j']; omega
                have hr_eq : r = (m + m) + j' := by dsimp [j']; omega
                have hcell_eq : M_j * D_j + r = ((((m + m) + d) + d) + 1) * (d + m) + ((m + m) + j') := by
                  dsimp [M_j, D_j]; rw [hr_eq]
                rw [hcell_eq, (hD_done j' hj').2.1]
              · have h2mdr : (m + m) + d ≤ r := Nat.le_of_not_lt hr3
                by_cases hr4 : r < ((m + m) + d) + d
                · rw [lpJointRHS_row4 b c hr h2mdr hr4]
                  let j' := r - ((m + m) + d)
                  have hj' : j' < d := by dsimp [j']; omega
                  have hr_eq : r = ((m + m) + d) + j' := by dsimp [j']; omega
                  have hcell_eq : M_j * D_j + r =
                      ((((m + m) + d) + d) + 1) * (d + m) + (((m + m) + d) + j') := by
                    dsimp [M_j, D_j]; rw [hr_eq]
                  rw [hcell_eq, (hD_done j' hj').2.2]
                · have hr_last : r = ((m + m) + d) + d := by dsimp [M_j] at hr; omega
                  rw [lpJointRHS_row5 b c hr hr_last,
                    hD_rest _ (fun u hu => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                      hrhs_ne _ (by omega), hrhs_ne _ (by omega)⟩),
                    hM_rest _ (fun u hu => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                      hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                      hrhs_ne _ (by omega)⟩),
                    hA_zero _ (fun r' hr' j' hj' => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                      hge_MD _ _ _ (by omega) (by omega) hbase_ge,
                      hge_MD _ _ _ (by omega) (by omega) hbase_ge⟩)]
        · have hge : M_j * D_j + M_j ≤ idx := Nat.le_of_not_lt hrhs
          have hge' : ((((m + m) + d) + d) + 1) * (d + m) + ((((m + m) + d) + d) + 1) ≤ idx := hge
          have hbase_idx : ((((m + m) + d) + d) + 1) * (d + m) ≤ idx := by omega
          change t3.data (2 * idx) =
            ((lpInput (lpJointMatrix A b c) (lpJointRHS b c))[idx]?).getD 0
          rw [List.getElem?_eq_none (by rw [lpInput_length]; exact hge)]
          simp only [Option.getD_none]
          rw [hD_rest _ (fun u hu => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_idx,
                by omega, by omega⟩),
            hM_rest _ (fun u hu => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_idx,
              hge_MD _ _ _ (by omega) (by omega) hbase_idx,
              by omega⟩),
            hA_zero _ (fun r' hr' j' hj' => ⟨hge_MD _ _ _ (by omega) (by omega) hbase_idx,
              hge_MD _ _ _ (by omega) (by omega) hbase_idx,
              hge_MD _ _ _ (by omega) (by omega) hbase_idx⟩)]
    · intro i
      rcases i with _ | _ | i'
      · simpa [start, State.memory, M_j] using hi0_4
      · simpa [start, State.memory, D_j] using hi2_4
      · simpa [start, State.memory] using hevI4 (i' + 2) (by omega)
  have hevalAll : Block.Eval (Memory.AllData P) assembleJointLP s (k1 + (k2 + (k3 + k4))) t :=
    e1.seq (e2.seq (e3.seq e4))
  refine ⟨t, k1 + (k2 + (k3 + k4)), ?_, hevalAll, hfr4, hpack,
    fun idx hodd h1 h3 h5 =>
      (congrFun hdata4 idx).trans
        ((hodd3 idx hodd h1 h3 h5).trans
          ((hodd2 idx hodd h1 h3 h5).trans (hodd1 idx hodd h1 h3 h5)))⟩
  unfold polyBound at hk1 hk2 hk3 hk4 ⊢
  have hS : 1 ≤ m + d + 1 := by omega
  have hp1 : (m + d + 1) ^ 1 ≤ (m + d + 1) ^ 4 := Nat.pow_le_pow_right hS (by decide)
  have hp3 : (m + d + 1) ^ 3 ≤ (m + d + 1) ^ 4 := Nat.pow_le_pow_right hS (by decide)
  have hk2' : k2 ≤ 640 * (m + d + 1) ^ 4 := hk2.trans (Nat.mul_le_mul_left 640 hp3)
  have hk3' : k3 ≤ 620 * (m + d + 1) ^ 4 := hk3.trans (Nat.mul_le_mul_left 620 hp3)
  have hk4' : k4 ≤ 35 * (m + d + 1) ^ 4 := hk4.trans (Nat.mul_le_mul_left 35 hp1)
  linarith only [hk1, hk2', hk3', hk4']

end JointAssembly

/-! ## Output Epilogues for Optimal Primal-Dual Pair (`tag = 1`) and Normalized Ray (`tag = 2`) -/

section OptEpilogues

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def optDotBody : Block :=
  .seq (loadSavedEntry 17 3 33 13 21 1)
  (.seq (Frame.addrDouble 35 33 5)
  (.seq (.op (.load 5 35))
  (.seq (.op (.mul 9 1 5))
    (.op (.add 7 7 9)))))

private theorem optDotBody_correct {P_call P_out : K → Prop} {m d j : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hj : j < d)
    (hcall_out : ∀ q, P_call q → P_out q)
    (hmul_out : ∀ q₁ q₂, P_call q₁ → P_call q₂ → P_out (q₁ * q₂))
    (m_st : Memory K) (hfr : LPOptFrameState A b c P_out m_st)
    (hj33 : m_st.index 33 = j)
    (hPC : P_call (c ⟨j, hj⟩)) (hPX : P_call (m_st.data (2 * j)))
    (hnext7 : P_out (m_st.data 7 + c ⟨j, hj⟩ * m_st.data (2 * j))) :
    ∃ m5 kb, kb ≤ polyBound 270 2 (m + d) ∧
      Block.Eval (Memory.AllData P_out) optDotBody m_st kb m5 ∧
      m5.data 7 = m_st.data 7 + c ⟨j, hj⟩ * m_st.data (2 * j) ∧
      (∀ idx, idx ≠ 1 → idx ≠ 5 → idx ≠ 7 → idx ≠ 9 → m5.data idx = m_st.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 35 → r ≠ 37 → m5.index r = m_st.index r) := by
  obtain ⟨m1, k1, hk1, e1, hd1, ho1⟩ :=
    loadSavedEntry_correct (offBaseReg := 17) (rowReg := 3) (colReg := 33) (colsReg := 13)
      (baseOddReg := 21) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) m_st hfr.allData
  rw [hfr.idxLP, hfr.indexZero3, hj33, hfr.idxD, hfr.idxBaseOdd] at hk1 hd1
  have hvalC : m_st.data ((2 * (m * d + m + d) + 11) + 2 * ((m * d + m) + (0 * d + j))) =
      c ⟨j, hj⟩ := by
    rw [Nat.zero_mul, Nat.zero_add, hfr.savedTape ((m * d + m) + j) (by omega)]
    change ((lpOptInput A b c)[(m * d + m) + j]?).getD 0 = c ⟨j, hj⟩
    rw [lpOptInput_getElem?_c A b c hj]; rfl
  rw [hvalC] at hd1
  have hm1_33 : m1.index 33 = j :=
    (ho1 33 (by decide) (by decide) (by decide) (by decide)).trans hj33
  obtain ⟨m2, k2, hk2, e2, hd2, hi35_2, ho2⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_33] at hk2 hi35_2
  obtain ⟨m3, e3, hd3, hi3⟩ := step_load_opt 5 35 m2 e2.safe_end
  have hm2_d2j : m2.data (2 * j) = m_st.data (2 * j) := by
    rw [hd2, hd1, Function.update_of_ne (by omega)]
  rw [hi35_2, hm2_d2j] at hd3
  have hm3_d1 : m3.data 1 = c ⟨j, hj⟩ := by
    rw [hd3, Function.update_of_ne (by decide), hd2, hd1, Function.update_self]
  have hm3_d5 : m3.data 5 = m_st.data (2 * j) := by rw [hd3, Function.update_self]
  obtain ⟨m4, e4, hd4, hi4⟩ := step_mul_opt 9 1 5 m3 e3.safe_end
    (by rw [hm3_d1, hm3_d5]; exact hmul_out _ _ hPC hPX)
  rw [hm3_d1, hm3_d5] at hd4
  have hm4_d7 : m4.data 7 = m_st.data 7 := by
    rw [hd4, Function.update_of_ne (by decide), hd3, Function.update_of_ne (by decide),
      hd2, hd1, Function.update_of_ne (by decide)]
  have hm4_d9 : m4.data 9 = c ⟨j, hj⟩ * m_st.data (2 * j) := by rw [hd4, Function.update_self]
  obtain ⟨m5, e5, hd5, hi5⟩ := step_add_opt 7 7 9 m4 e4.safe_end
    (by rw [hm4_d7, hm4_d9]; exact hnext7)
  rw [hm4_d7, hm4_d9] at hd5
  have _ := hcall_out
  refine ⟨m5, k1 + (k2 + (1 + (1 + 1))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq e5))),
    by rw [hd5, Function.update_self],
    fun idx h1 h5 h7 h9 => by
      rw [hd5, Function.update_of_ne h7, hd4, Function.update_of_ne h9,
        hd3, Function.update_of_ne h5, hd2, hd1, Function.update_of_ne h1],
    fun r h5 h7 h35 h37 => by
      rw [hi5, hi4, hi3, ho2 r h35 h5, ho1 r h5 h7 h35 h37]⟩
  have hk1' := loadSavedEntry_bound_opt hk1 (by omega) (Nat.zero_le m) (by omega)
  have hd_le := opt_d_le_S2 m d
  have hS1 := opt_one_le_S2 m d
  unfold polyBound
  linarith only [hk1', hk2, hj, hd_le, hS1]

def exportOptimalPairAndValue : Block :=
  .seq (Frame.copyStrided2 3 25 27 false)
  (.seq (.op (.const 7 0))
  (.seq (Block.forRange 33 13 optDotBody)
  (.seq (Frame.addrDouble 35 27 5)
  (.seq (Frame.addrAdd 35 25 5)
  (.seq (.op (.store 35 7))
    (Frame.exportOddToDirect 25 47))))))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem LPOptFrameState.preserve_below {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {c : Fin d → K} {P Q : K → Prop} {s t : Memory K}
    (hs : LPOptFrameState A b c P s) (hall : t.AllData Q)
    (hd : ∀ i, i < (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) →
      i % 2 = 1 → i ≠ 1 → t.data i = s.data i)
    (hi : ∀ r, r % 2 = 1 → r ≠ 5 → r ≠ 7 → r ≠ 9 → t.index r = s.index r) :
    LPOptFrameState A b c Q t :=
  { allData := hall
    dataZero3 := (hd 3 (by omega) (by decide) (by decide)).trans hs.dataZero3
    indexZero3 := (hi 3 (by decide) (by decide) (by decide) (by decide)).trans hs.indexZero3
    idxM := (hi 11 (by decide) (by decide) (by decide) (by decide)).trans hs.idxM
    idxD := (hi 13 (by decide) (by decide) (by decide) (by decide)).trans hs.idxD
    idxMD := (hi 15 (by decide) (by decide) (by decide) (by decide)).trans hs.idxMD
    idxLP := (hi 17 (by decide) (by decide) (by decide) (by decide)).trans hs.idxLP
    idxL0 := (hi 19 (by decide) (by decide) (by decide) (by decide)).trans hs.idxL0
    idxBaseOdd := (hi 21 (by decide) (by decide) (by decide) (by decide)).trans hs.idxBaseOdd
    idxX0Odd := (hi 23 (by decide) (by decide) (by decide) (by decide)).trans hs.idxX0Odd
    idxOutOdd := (hi 25 (by decide) (by decide) (by decide) (by decide)).trans hs.idxOutOdd
    idxDJoint := (hi 27 (by decide) (by decide) (by decide) (by decide)).trans hs.idxDJoint
    idxMJoint := (hi 29 (by decide) (by decide) (by decide) (by decide)).trans hs.idxMJoint
    idx2M := (hi 41 (by decide) (by decide) (by decide) (by decide)).trans hs.idx2M
    idx2MD := (hi 43 (by decide) (by decide) (by decide) (by decide)).trans hs.idx2MD
    idx2M2D := (hi 45 (by decide) (by decide) (by decide) (by decide)).trans hs.idx2M2D
    idxDM1 := (hi 47 (by decide) (by decide) (by decide) (by decide)).trans hs.idxDM1
    idx2D := (hi 49 (by decide) (by decide) (by decide) (by decide)).trans hs.idx2D
    savedTape := fun j hj =>
      (hd _ (by omega) (by omega) (by omega)).trans (hs.savedTape j hj) }

theorem exportOptimalPairAndValue_correct {P_call P_out : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hP0_out : P_out 0)
    (hcall_out : ∀ q, P_call q → P_out q)
    (hmul_out : ∀ q₁ q₂, P_call q₁ → P_call q₂ → P_out (q₁ * q₂))
    (s : Memory K) (hframe : LPOptFrameState A b c P_call s)
    (hpart_out : ∀ (j : Nat) (hj : j ≤ d),
      P_out (∑ t : Fin j, c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * s.data (2 * t.val))) :
    ∃ t k, k ≤ polyBound 520 3 (m + d) ∧
      Block.Eval (Memory.AllData P_out) exportOptimalPairAndValue s k t ∧
      (∀ u < d + m, t.data u = s.data (2 * u)) ∧
      t.data (d + m) = ∑ j : Fin d, c j * s.data (2 * j.val) := by
  let outOdd := (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 2 * d + 20
  have hs_out : s.AllData P_out := fun idx => hcall_out _ (hframe.allData idx)
  have hfr_out : LPOptFrameState A b c P_out s :=
    LPOptFrameState.preserve_scratch hframe hs_out (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  have hc_call (j : Nat) (hj : j < d) : P_call (c ⟨j, hj⟩) := by
    have hst := hframe.savedTape ((m * d + m) + j) (by omega)
    have hval : (start [m, d] (lpOptInput A b c)).data ((m * d + m) + j) = c ⟨j, hj⟩ := by
      change ((lpOptInput A b c)[(m * d + m) + j]?).getD 0 = c ⟨j, hj⟩
      rw [lpOptInput_getElem?_c A b c hj]; rfl
    rw [← hval, ← hst]
    exact hframe.allData _
  obtain ⟨m1, k1, hk1, e1, hcp1, hrest1, ho1⟩ :=
    Frame.copyStrided2_correct (srcReg := 3) (dstReg := 25) (countReg := 27) (negate := false)
      (by decide) (by decide) (by decide) s
      (by rw [hframe.indexZero3, hframe.idxOutOdd]; omega)
      (fun a _ => by rw [hframe.indexZero3]; omega)
      (fun a _ => by rw [hframe.idxOutOdd]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hs_out
  rw [hframe.idxDJoint] at hk1 hcp1 hrest1
  rw [hframe.indexZero3] at hcp1
  rw [hframe.idxOutOdd] at hcp1 hrest1
  have hfr1 : LPOptFrameState A b c P_out m1 :=
    LPOptFrameState.preserve_below hfr_out e1.safe_end
      (fun idx hlt _ h1 => hrest1 idx h1 (fun a _ => by omega))
      (fun r _ h5 h7 h9 => ho1 r h5 h7 h9)
  obtain ⟨m2, e2, hd2, hi2⟩ := step_const_opt 7 0 m1 e1.safe_end (by simpa using hP0_out)
  simp only [Rat.cast_zero] at hd2
  have hfr2 : LPOptFrameState A b c P_out m2 :=
    LPOptFrameState.preserve_scratch hfr1 e2.safe_end
      (fun idx _ _ _ h7 _ => by rw [hd2, Function.update_of_ne h7])
      (fun r _ _ _ _ _ _ _ _ _ => by rw [hi2])
  let I : Nat → Memory K → Prop := fun j m_st =>
    m_st.index 33 = j ∧
      LPOptFrameState A b c P_out m_st ∧
      (∀ (hj : j ≤ d),
        m_st.data 7 = ∑ t : Fin j, c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * s.data (2 * t.val)) ∧
      (∀ idx, idx % 2 = 0 → m_st.data idx = s.data idx) ∧
      (∀ u < d + m, m_st.data (outOdd + 2 * u) = s.data (2 * u))
  obtain ⟨m3, kL, hkL, eL, hm3I⟩ :=
    Block.Eval.forRange_invariant 33 13 d (polyBound 270 2 (m + d)) I m2 e2.safe_end
      ⟨by simp,
        LPOptFrameState.preserve_scratch hfr2 e2.safe_end (fun _ _ _ _ _ _ => rfl)
          (fun r _ _ _ _ _ h33 _ _ _ => by simp [Memory.putIndex, h33]),
        fun _ => by simp [Memory.putIndex, hd2],
        fun idx hev => by
          simp only [Memory.putIndex]
          rw [hd2, Function.update_of_ne (by omega),
            hrest1 idx (by omega) (fun a _ => by omega)],
        fun u hu => by
          simp only [Memory.putIndex]
          rw [hd2, Function.update_of_ne (by dsimp [outOdd]; omega)]
          have h := hcp1 u hu
          simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at h
          exact h⟩
      (fun j m_st ⟨hj33, hfr_j, _⟩ => ⟨hfr_j.allData, hj33, hfr_j.idxD⟩)
      (fun j hj m_st ⟨hj33, hfr_j, hsum_j, hev_j, hout_j⟩ => by
        have hsum_cur : m_st.data 7 =
            ∑ t : Fin j, c ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt hj)⟩ *
              s.data (2 * t.val) := hsum_j (Nat.le_of_lt hj)
        have hx_cur : m_st.data (2 * j) = s.data (2 * j) := hev_j (2 * j) (by omega)
        have hsum_next_eq :
            m_st.data 7 + c ⟨j, hj⟩ * m_st.data (2 * j) =
              ∑ t : Fin (j + 1),
                c ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.succ_le_of_lt hj)⟩ * s.data (2 * t.val) := by
          rw [Fin.sum_univ_castSucc, hsum_cur, hx_cur]
          rfl
        obtain ⟨mb, kb, hkb, eb, hd7_b, hrest_b, ho_b⟩ :=
          optDotBody_correct hj hcall_out hmul_out m_st hfr_j hj33
            (hc_call j hj) (by rw [hx_cur]; exact hframe.allData (2 * j))
            (by rw [hsum_next_eq]; exact hpart_out (j + 1) (Nat.succ_le_of_lt hj))
        have hmb_33 : mb.index 33 = j :=
          (ho_b 33 (by decide) (by decide) (by decide) (by decide)).trans hj33
        refine ⟨mb, kb, hkb, eb, ?_⟩
        rw [hmb_33]
        refine ⟨by simp,
          LPOptFrameState.preserve_scratch (s := m_st) hfr_j eb.safe_end
            (fun idx _ h1 h5 h7 h9 => by
              simp only [Memory.putIndex]; exact hrest_b idx h1 h5 h7 h9)
            (fun r _ h5 h7 _ _ h33 h35 h37 _ => by
              simp only [Memory.putIndex, Function.update_of_ne h33]
              exact ho_b r h5 h7 h35 h37),
          fun hle => by
            simp only [Memory.putIndex]
            rw [hd7_b, hsum_next_eq],
          fun idx hev => by
            simp only [Memory.putIndex]
            rw [hrest_b idx (by omega) (by omega) (by omega) (by omega), hev_j idx hev],
          fun u hu => by
            simp only [Memory.putIndex]
            rw [hrest_b (outOdd + 2 * u) (by dsimp [outOdd]; omega) (by dsimp [outOdd]; omega)
              (by dsimp [outOdd]; omega) (by dsimp [outOdd]; omega), hout_j u hu]⟩)
  rcases hm3I with ⟨_, hfr3, hsum3, _, hout3⟩
  obtain ⟨m4, k4, hk4, e4, hd4, hi35_4, ho4⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 27) (tmp := 5)
      (by decide) (by decide) (by decide) m3 hfr3.allData
  rw [hfr3.idxDJoint] at hk4 hi35_4
  have hm4_25 : m4.index 25 = outOdd :=
    (ho4 25 (by decide) (by decide)).trans hfr3.idxOutOdd
  obtain ⟨m5, k5, hk5, e5, hd5, hi35_5, ho5⟩ :=
    Frame.addrAdd_correct (dst := 35) (addend := 25) (tmp := 5)
      (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hm4_25] at hk5; rw [hi35_4, hm4_25] at hi35_5
  have hm5_data : m5.data = m3.data := hd5.trans hd4
  obtain ⟨m6, e6, hd6, hi6⟩ := step_store_opt 35 7 m5 e5.safe_end
  rw [hi35_5] at hd6
  have hm6_25 : m6.index 25 = outOdd := by rw [hi6, ho5 25 (by decide) (by decide), hm4_25]
  have hm6_47 : m6.index 47 = (d + m) + 1 := by
    rw [hi6, ho5 47 (by decide) (by decide), ho4 47 (by decide) (by decide), hfr3.idxDM1]
  obtain ⟨t, k7, hk7, e7, hexp⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 25) (countReg := 47)
      (by decide) (by decide) m6
      (by rw [hm6_47, hm6_25]; dsimp [outOdd]; omega) e6.safe_end
  rw [hm6_47] at hk7
  rw [hm6_25, hm6_47] at hexp
  have hevalAll : Block.Eval (Memory.AllData P_out) exportOptimalPairAndValue s
      (k1 + (1 + (kL + (k4 + (k5 + (1 + k7)))))) t :=
    e1.seq (e2.seq (eL.seq (e4.seq (e5.seq (e6.seq e7)))))
  refine ⟨t, k1 + (1 + (kL + (k4 + (k5 + (1 + k7))))), ?_, hevalAll, ?_, ?_⟩
  · have hkL' : kL ≤ polyBound 280 3 (m + d) :=
      forRange_opt_bound_S3 (Nat.le_add_left d m) (by omega)
    have hL0 := opt_L0_le_S2 m d
    have hS : 1 ≤ m + d + 1 := by omega
    have hp2 : (m + d + 1) ^ 2 ≤ (m + d + 1) ^ 3 := Nat.pow_le_pow_right hS (by decide)
    have hmd_le : m + d ≤ (m + d + 1) ^ 2 := by
      have : m + d ≤ (m + d + 1) ^ 1 := by rw [pow_one]; omega
      exact this.trans (Nat.pow_le_pow_right hS (by decide))
    have hk_rest : k1 + 1 + k4 + k5 + 1 + k7 ≤ 240 * (m + d + 1) ^ 2 := by
      dsimp [outOdd] at hk5
      linarith only [hk1, hk4, hk5, hk7, hL0, hmd_le, opt_d_le_S2 m d, opt_one_le_S2 m d]
    have hk_rest3 : k1 + 1 + k4 + k5 + 1 + k7 ≤ 240 * (m + d + 1) ^ 3 :=
      hk_rest.trans (Nat.mul_le_mul_left 240 hp2)
    unfold polyBound at hkL' ⊢
    linarith only [hkL', hk_rest3]
  · intro u hu
    rw [hexp u (by omega), hd6, Function.update_of_ne (by omega), hm5_data, hout3 u hu]
  · rw [hexp (d + m) (by omega), show outOdd + 2 * (d + m) = 2 * (d + m) + outOdd by omega,
      hd6, Function.update_self, hm5_data, hsum3 (le_refl d)]

def rayAccumBody1 : Block :=
  .seq (.op (.addrCopy 37 43))
  (.seq (Frame.addrAdd 37 33 5)
  (.seq (Frame.addrDouble 35 37 5)
  (.seq (.op (.load 1 35))
    (.op (.addrCopy 37 41)))))

private theorem rayAccumBody1_correct {P_out : K → Prop} {m d j : Nat}
    (hj : j < d)
    (m_st : Memory K) (hm : m_st.AllData P_out)
    (hi33 : m_st.index 33 = j) (hi41 : m_st.index 41 = m + m)
    (hi43 : m_st.index 43 = (m + m) + d) :
    ∃ m5 ka, ka ≤ polyBound 35 2 (m + d) ∧
      Block.Eval (Memory.AllData P_out) rayAccumBody1 m_st ka m5 ∧
      m5.data 1 = m_st.data (2 * (((m + m) + d) + j)) ∧
      m5.index 37 = m + m ∧
      (∀ idx, idx ≠ 1 → m5.data idx = m_st.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 35 → r ≠ 37 → m5.index r = m_st.index r) := by
  obtain ⟨m1, e1, hd1, hi37_1, ho1⟩ := step_addrCopy_opt 37 43 m_st hm
  rw [hi43] at hi37_1
  have hm1_33 : m1.index 33 = j := (ho1 33 (by decide)).trans hi33
  obtain ⟨m2, k2, hk2, e2, hd2, hi37_2, ho2⟩ :=
    Frame.addrAdd_correct (dst := 37) (addend := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_33] at hk2; rw [hi37_1, hm1_33] at hi37_2
  obtain ⟨m3, k3, hk3, e3, hd3, hi35_3, ho3⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 37) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hi37_2] at hk3 hi35_3
  have hm3_data : m3.data = m_st.data := hd3.trans (hd2.trans hd1)
  obtain ⟨m4, e4, hd4, hi4⟩ := step_load_opt 1 35 m3 e3.safe_end
  rw [hi35_3, hm3_data] at hd4
  obtain ⟨m5, e5, hd5, hi37_5, ho5⟩ := step_addrCopy_opt 37 41 m4 e4.safe_end
  have hm4_41 : m4.index 41 = m + m := by
    rw [hi4, ho3 41 (by decide) (by decide), ho2 41 (by decide) (by decide),
      ho1 41 (by decide), hi41]
  rw [hm4_41] at hi37_5
  refine ⟨m5, 1 + (k2 + (k3 + (1 + 1))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq e5))),
    by rw [hd5, hd4, Function.update_self],
    hi37_5,
    fun idx h1 => by rw [hd5, hd4, Function.update_of_ne h1],
    fun r h5 h35 h37 => by
      rw [ho5 r h37, hi4, ho3 r h35 h5, ho2 r h37 h5, ho1 r h37]⟩
  have hm_le := opt_m_le_S2 m d
  have hd_le := opt_d_le_S2 m d
  have hS1 := opt_one_le_S2 m d
  unfold polyBound
  linarith only [hk2, hk3, hj, hm_le, hd_le, hS1]

def rayAccumBody2 : Block :=
  .seq (Frame.addrAdd 37 33 5)
  (.seq (Frame.addrDouble 35 37 5)
  (.seq (.op (.load 5 35))
  (.seq (.op (.sub 9 1 5))
    (Frame.addrDouble 35 33 5))))

private theorem rayAccumBody2_correct {P_out : K → Prop} {m d j : Nat}
    (hj : j < d)
    (m5 : Memory K) (hm5 : m5.AllData P_out)
    (hi33 : m5.index 33 = j) (hi37 : m5.index 37 = m + m)
    (hsub : P_out (m5.data 1 - m5.data (2 * ((m + m) + j)))) :
    ∃ m10 kb, kb ≤ polyBound 35 2 (m + d) ∧
      Block.Eval (Memory.AllData P_out) rayAccumBody2 m5 kb m10 ∧
      m10.data 9 = m5.data 1 - m5.data (2 * ((m + m) + j)) ∧
      m10.index 35 = 2 * j ∧
      (∀ idx, idx ≠ 5 → idx ≠ 9 → m10.data idx = m5.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 35 → r ≠ 37 → m10.index r = m5.index r) := by
  obtain ⟨m6, k1, hk1, e1, hd6, hi37_6, ho6⟩ :=
    Frame.addrAdd_correct (dst := 37) (addend := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m5 hm5
  rw [hi33] at hk1; rw [hi37, hi33] at hi37_6
  obtain ⟨m7, k2, hk2, e2, hd7, hi35_7, ho7⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 37) (tmp := 5)
      (by decide) (by decide) (by decide) m6 e1.safe_end
  rw [hi37_6] at hk2 hi35_7
  have hm7_data : m7.data = m5.data := hd7.trans hd6
  obtain ⟨m8, e3, hd8, hi8⟩ := step_load_opt 5 35 m7 e2.safe_end
  rw [hi35_7, hm7_data] at hd8
  have hm8_d1 : m8.data 1 = m5.data 1 := by rw [hd8, Function.update_of_ne (by decide)]
  have hm8_d5 : m8.data 5 = m5.data (2 * ((m + m) + j)) := by rw [hd8, Function.update_self]
  obtain ⟨m9, e4, hd9, hi9⟩ := step_sub_opt 9 1 5 m8 e3.safe_end
    (by rw [hm8_d1, hm8_d5]; exact hsub)
  rw [hm8_d1, hm8_d5] at hd9
  have hm9_33 : m9.index 33 = j := by
    rw [hi9, hi8, ho7 33 (by decide) (by decide), ho6 33 (by decide) (by decide), hi33]
  obtain ⟨m10, k5, hk5, e5, hd10, hi35_10, ho10⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m9 e4.safe_end
  rw [hm9_33] at hk5 hi35_10
  refine ⟨m10, k1 + (k2 + (1 + (1 + k5))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq e5))),
    by rw [hd10, hd9, Function.update_self],
    hi35_10,
    fun idx h5 h9 => by
      rw [hd10, hd9, Function.update_of_ne h9, hd8, Function.update_of_ne h5],
    fun r h5 h35 h37 => by
      rw [ho10 r h35 h5, hi9, hi8, ho7 r h35 h5, ho6 r h37 h5]⟩
  have hm_le := opt_m_le_S2 m d
  have hd_le := opt_d_le_S2 m d
  have hS1 := opt_one_le_S2 m d
  unfold polyBound
  linarith only [hk1, hk2, hk5, hj, hm_le, hd_le, hS1]

def rayAccumBody3 : Block :=
  .seq (Frame.addrAdd 35 39 5)
  (.seq (.op (.store 35 9))
  (.seq (loadSavedEntry 17 3 33 13 21 1)
  (.seq (.op (.mul 5 1 9))
    (.op (.add 7 7 5)))))

private theorem rayAccumBody3_correct {P_out : K → Prop} {m d j dstRayOdd : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c : Fin d → K}
    (hj : j < d) (hdst_odd : dstRayOdd % 2 = 1)
    (hdst_hi : 4 * (m * d + m + d) + 31 ≤ dstRayOdd)
    (m10 : Memory K) (hfr : LPOptFrameState A b c P_out m10)
    (hi33 : m10.index 33 = j) (hi35 : m10.index 35 = 2 * j)
    (hi39 : m10.index 39 = dstRayOdd)
    (hdst_bound : dstRayOdd ≤ 38 * (m + d + 1) ^ 2)
    (hmul : P_out (c ⟨j, hj⟩ * m10.data 9))
    (hnext7 : P_out (m10.data 7 + c ⟨j, hj⟩ * m10.data 9)) :
    ∃ m15 kc, kc ≤ polyBound 420 2 (m + d) ∧
      Block.Eval (Memory.AllData P_out) rayAccumBody3 m10 kc m15 ∧
      m15.data (dstRayOdd + 2 * j) = m10.data 9 ∧
      m15.data 7 = m10.data 7 + c ⟨j, hj⟩ * m10.data 9 ∧
      (∀ idx, idx ≠ 1 → idx ≠ 5 → idx ≠ 7 → idx ≠ dstRayOdd + 2 * j →
        m15.data idx = m10.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 35 → r ≠ 37 → m15.index r = m10.index r) := by
  obtain ⟨m11, k1, hk1, e1, hd11, hi35_11, ho11⟩ :=
    Frame.addrAdd_correct (dst := 35) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m10 hfr.allData
  rw [hi39] at hk1; rw [hi35, hi39, Nat.add_comm (2 * j) dstRayOdd] at hi35_11
  obtain ⟨m12, e2, hd12, hi12⟩ := step_store_opt 35 9 m11 e1.safe_end
  rw [hi35_11, hd11] at hd12
  have hm12_17 : m12.index 17 = m * d + m := by
    rw [hi12, ho11 17 (by decide) (by decide), hfr.idxLP]
  have hm12_3 : m12.index 3 = 0 := by
    rw [hi12, ho11 3 (by decide) (by decide), hfr.indexZero3]
  have hm12_33 : m12.index 33 = j := by
    rw [hi12, ho11 33 (by decide) (by decide), hi33]
  have hm12_13 : m12.index 13 = d := by
    rw [hi12, ho11 13 (by decide) (by decide), hfr.idxD]
  have hm12_21 : m12.index 21 = 2 * (m * d + m + d) + 11 := by
    rw [hi12, ho11 21 (by decide) (by decide), hfr.idxBaseOdd]
  obtain ⟨m13, k3, hk3, e3, hd13, ho13⟩ :=
    loadSavedEntry_correct (offBaseReg := 17) (rowReg := 3) (colReg := 33) (colsReg := 13)
      (baseOddReg := 21) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) m12 e2.safe_end
  rw [hm12_17, hm12_3, hm12_33, hm12_13, hm12_21] at hk3 hd13
  have hvalC : m12.data ((2 * (m * d + m + d) + 11) + 2 * ((m * d + m) + (0 * d + j))) =
      c ⟨j, hj⟩ := by
    rw [Nat.zero_mul, Nat.zero_add, hd12, Function.update_of_ne (by omega),
      hfr.savedTape ((m * d + m) + j) (by omega)]
    change ((lpOptInput A b c)[(m * d + m) + j]?).getD 0 = c ⟨j, hj⟩
    rw [lpOptInput_getElem?_c A b c hj]; rfl
  rw [hvalC] at hd13
  have hm13_d1 : m13.data 1 = c ⟨j, hj⟩ := by rw [hd13, Function.update_self]
  have hm13_d9 : m13.data 9 = m10.data 9 := by
    rw [hd13, Function.update_of_ne (by decide), hd12, Function.update_of_ne (by omega)]
  obtain ⟨m14, e4, hd14, hi14⟩ := step_mul_opt 5 1 9 m13 e3.safe_end
    (by rw [hm13_d1, hm13_d9]; exact hmul)
  rw [hm13_d1, hm13_d9] at hd14
  have hm14_d7 : m14.data 7 = m10.data 7 := by
    rw [hd14, Function.update_of_ne (by decide), hd13, Function.update_of_ne (by decide),
      hd12, Function.update_of_ne (by omega)]
  have hm14_d5 : m14.data 5 = c ⟨j, hj⟩ * m10.data 9 := by rw [hd14, Function.update_self]
  obtain ⟨m15, e5, hd15, hi15⟩ := step_add_opt 7 7 5 m14 e4.safe_end
    (by rw [hm14_d7, hm14_d5]; exact hnext7)
  rw [hm14_d7, hm14_d5] at hd15
  have _ := hdst_odd
  refine ⟨m15, k1 + (1 + (k3 + (1 + 1))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq e5))), ?_, ?_, ?_, ?_⟩
  · have hk3' := loadSavedEntry_bound_opt hk3 (by omega) (Nat.zero_le m) (by omega)
    have hS1 := opt_one_le_S2 m d
    unfold polyBound
    linarith only [hk1, hk3', hdst_bound, hS1]
  · rw [hd15, Function.update_of_ne (by omega), hd14, Function.update_of_ne (by omega),
      hd13, Function.update_of_ne (by omega), hd12, Function.update_self]
  · rw [hd15, Function.update_self]
  · intro idx h1 h5 h7 hdst
    rw [hd15, Function.update_of_ne h7, hd14, Function.update_of_ne h5,
      hd13, Function.update_of_ne h1, hd12, Function.update_of_ne hdst]
  · intro r h5 h7 h35 h37
    rw [hi15, hi14, ho13 r h5 h7 h35 h37, hi12, ho11 r h35 h5]

def rayDivBody : Block :=
  .seq (Frame.addrDouble 35 33 5)
  (.seq (Frame.addrAdd 35 39 5)
  (.seq (.op (.load 1 35))
  (.seq (.op (.div 5 1 7))
    (.op (.store 35 5)))))

private theorem rayDivBody_correct {P_out : K → Prop} {m d j dstRayOdd : Nat}
    (hj : j < d) (hdst_hi : 10 ≤ dstRayOdd)
    (hdst_bound : dstRayOdd ≤ 38 * (m + d + 1) ^ 2)
    (m_st : Memory K) (hm : m_st.AllData P_out)
    (hi33 : m_st.index 33 = j) (hi39 : m_st.index 39 = dstRayOdd)
    (hd7_nz : m_st.data 7 ≠ 0)
    (hdiv : P_out (m_st.data (dstRayOdd + 2 * j) / m_st.data 7)) :
    ∃ m5 kd, kd ≤ polyBound 180 2 (m + d) ∧
      Block.Eval (Memory.AllData P_out) rayDivBody m_st kd m5 ∧
      m5.data (dstRayOdd + 2 * j) = m_st.data (dstRayOdd + 2 * j) / m_st.data 7 ∧
      (∀ idx, idx ≠ 1 → idx ≠ 5 → idx ≠ dstRayOdd + 2 * j → m5.data idx = m_st.data idx) ∧
      (∀ r, r ≠ 5 → r ≠ 35 → m5.index r = m_st.index r) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi35_1, ho1⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 33) (tmp := 5)
      (by decide) (by decide) (by decide) m_st hm
  rw [hi33] at hk1 hi35_1
  have hm1_39 : m1.index 39 = dstRayOdd := (ho1 39 (by decide) (by decide)).trans hi39
  obtain ⟨m2, k2, hk2, e2, hd2, hi35_2, ho2⟩ :=
    Frame.addrAdd_correct (dst := 35) (addend := 39) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_39] at hk2; rw [hi35_1, hm1_39, Nat.add_comm (2 * j) dstRayOdd] at hi35_2
  have hm2_data : m2.data = m_st.data := hd2.trans hd1
  obtain ⟨m3, e3, hd3, hi3⟩ := step_load_opt 1 35 m2 e2.safe_end
  rw [hi35_2, hm2_data] at hd3
  have hm3_d1 : m3.data 1 = m_st.data (dstRayOdd + 2 * j) := by rw [hd3, Function.update_self]
  have hm3_d7 : m3.data 7 = m_st.data 7 := by rw [hd3, Function.update_of_ne (by decide)]
  obtain ⟨m4, e4, hd4, hi4⟩ := step_div_opt 5 1 7 m3 (by rw [hm3_d7]; exact hd7_nz) e3.safe_end
    (by rw [hm3_d1, hm3_d7]; exact hdiv)
  rw [hm3_d1, hm3_d7] at hd4
  have hm4_35 : m4.index 35 = dstRayOdd + 2 * j := by rw [hi4, hi3, hi35_2]
  have hm4_d5 : m4.data 5 = m_st.data (dstRayOdd + 2 * j) / m_st.data 7 := by
    rw [hd4, Function.update_self]
  obtain ⟨m5, e5, hd5, hi5⟩ := step_store_opt 35 5 m4 e4.safe_end
  rw [hm4_35, hm4_d5] at hd5
  refine ⟨m5, k1 + (k2 + (1 + (1 + 1))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq e5))),
    by rw [hd5, Function.update_self],
    fun idx h1 h5 hdst => by
      rw [hd5, Function.update_of_ne hdst, hd4, Function.update_of_ne h5,
        hd3, Function.update_of_ne h1],
    fun r h5 h35 => by rw [hi5, hi4, hi3, ho2 r h35 h5, ho1 r h35 h5]⟩
  have hd_le := opt_d_le_S2 m d
  have hS1 := opt_one_le_S2 m d
  have _ := hdst_hi
  unfold polyBound
  linarith only [hk1, hk2, hj, hd_le, hdst_bound, hS1]

private theorem dstRayOdd_le_38_S2 (m d : Nat) :
    (2 * (m * d + m + d) + 11) + 2 * (m * d + m + d) + 2 * d + 20 + 2 * d ≤
      38 * (m + d + 1) ^ 2 := by
  rw [pow_two]
  nlinarith

theorem copyStrided2_false_disjoint_correct {P : K → Prop} {srcReg dstReg countReg : Nat}
    (_hsrcR : srcReg ≠ 5 ∧ srcReg ≠ 7 ∧ srcReg ≠ 9)
    (hdstR : dstReg ≠ 5 ∧ dstReg ≠ 7 ∧ dstReg ≠ 9)
    (hcntR : countReg ≠ 5 ∧ countReg ≠ 7 ∧ countReg ≠ 9)
    (s : Memory K)
    (hdisj : ∀ a < s.index countReg, ∀ b < s.index countReg,
      s.index srcReg + 2 * a ≠ s.index dstReg + 2 * b)
    (hsrc_safe : ∀ a < s.index countReg, s.index srcReg + 2 * a ≠ 1 ∧ s.index srcReg + 2 * a ≠ 3)
    (hdst_safe : ∀ a < s.index countReg, s.index dstReg + 2 * a ≠ 1 ∧ s.index dstReg + 2 * a ≠ 3)
    (hs : s.AllData P) :
    ∃ t k, k ≤ s.index countReg * 10 + 4 ∧
      Block.Eval (Memory.AllData P) (Frame.copyStrided2 srcReg dstReg countReg false) s k t ∧
      (∀ j < s.index countReg, t.data (s.index dstReg + 2 * j) = s.data (s.index srcReg + 2 * j)) ∧
      (∀ i, i ≠ 1 → (∀ j < s.index countReg, i ≠ s.index dstReg + 2 * j) → t.data i = s.data i) ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → t.index r = s.index r) := by
  let src := s.index srcReg
  let dst := s.index dstReg
  let n := s.index countReg
  let s₁ := s.putIndex 7 src
  have e1 := Block.Eval.op_addrCopy (safe := Memory.AllData P) s 7 srcReg hs hs
  let s₂ := s₁.putIndex 9 dst
  have e2 : Block.Eval (Memory.AllData P) (.op (.addrCopy 9 dstReg)) s₁ 1 s₂ := by
    have : s₁.index dstReg = dst := by simp [s₁, hdstR.2.1, dst]
    simpa [s₂, this] using Block.Eval.op_addrCopy s₁ 9 dstReg hs hs
  let I : Nat → Memory K → Prop := fun j m =>
    m.AllData P ∧ m.index 5 = j ∧ m.index 7 = src + 2 * j ∧ m.index 9 = dst + 2 * j ∧
      (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 9 → m.index r = s.index r) ∧
      (∀ a < j, m.data (dst + 2 * a) = s.data (src + 2 * a)) ∧
      (∀ i, i ≠ 1 → (∀ a < j, i ≠ dst + 2 * a) → m.data i = s.data i)
  obtain ⟨t, k, hk, hloop, ht⟩ :=
    Block.Eval.forRange_invariant 5 countReg n 6 I s₂ hs
      ⟨hs, by simp, by simp [s₂, s₁], by simp [s₂],
        fun r hr5 hr7 hr9 => by simp [s₂, s₁, hr5, hr7, hr9],
        fun _ ha => False.elim (Nat.not_lt_zero _ ha),
        fun _ _ _ => rfl⟩
      (fun j m hm => ⟨hm.1, hm.2.1, hm.2.2.2.2.1 countReg hcntR.1 hcntR.2.1 hcntR.2.2⟩)
      (fun j hj m hm => by
        rcases hm with ⟨hmP, hi5, hi7, hi9, hothI, hcopied, hrestD⟩
        have hsrc_val : m.data (src + 2 * j) = s.data (src + 2 * j) :=
          hrestD (src + 2 * j) (hsrc_safe j hj).1 (fun a ha => hdisj j hj a (ha.trans hj))
        let m₁ := m.putData 1 (s.data (src + 2 * j))
        have hm₁P : m₁.AllData P := hmP.putData 1 (hs (src + 2 * j))
        have b1 : Block.Eval (Memory.AllData P) (.op (.load 1 7)) m 1 m₁ := by
          simpa [m₁, hi7, hsrc_val] using
            Block.Eval.op_load m 1 7 hmP (by simpa [hi7, hsrc_val] using hm₁P)
        let m₂ := m₁.putData (dst + 2 * j) (s.data (src + 2 * j))
        have hm₂P : m₂.AllData P := hm₁P.putData _ (hs (src + 2 * j))
        have b2 : Block.Eval (Memory.AllData P) (.op (.store 9 1)) m₁ 1 m₂ := by
          have hi9₁ : m₁.index 9 = dst + 2 * j := hi9
          have hd1₁ : m₁.data 1 = s.data (src + 2 * j) := by simp [m₁]
          simpa [m₂, hi9₁, hd1₁] using
            Block.Eval.op_store m₁ 9 1 hm₁P (by simpa [hi9₁, hd1₁] using hm₂P)
        let p7a := m₂.putIndex 7 (src + 2 * j + 1)
        let p7b := p7a.putIndex 7 (src + 2 * j + 2)
        let p9a := p7b.putIndex 9 (dst + 2 * j + 1)
        let m₃ := p9a.putIndex 9 (dst + 2 * j + 2)
        have b3 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) m₂ 1 p7a := by
          have : m₂.index 7 = src + 2 * j := hi7
          simpa [p7a, this] using Block.Eval.op_incr m₂ 7 7 hm₂P hm₂P
        have b4 : Block.Eval (Memory.AllData P) (.op (.incr 7 7)) p7a 1 p7b := by
          have : p7a.index 7 = src + 2 * j + 1 := by simp [p7a]
          simpa [p7b, this] using Block.Eval.op_incr p7a 7 7 hm₂P hm₂P
        have b5 : Block.Eval (Memory.AllData P) (.op (.incr 9 9)) p7b 1 p9a := by
          have : p7b.index 9 = dst + 2 * j := by simp [p7b, p7a, m₂, m₁, hi9]
          simpa [p9a, this] using Block.Eval.op_incr p7b 9 9 hm₂P hm₂P
        have b6 : Block.Eval (Memory.AllData P) (.op (.incr 9 9)) p9a 1 m₃ := by
          have : p9a.index 9 = dst + 2 * j + 1 := by simp [p9a]
          simpa [m₃, this] using Block.Eval.op_incr p9a 9 9 hm₂P hm₂P
        have hbody : Block.Eval (Memory.AllData P)
            (Block.straight [.load 1 7, .store 9 1, .incr 7 7, .incr 7 7, .incr 9 9, .incr 9 9])
            m 6 m₃ :=
          b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq (.skip hm₂P))))))
        refine ⟨m₃, 6, le_rfl, hbody, hm₂P, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [m₃, p9a, p7b, p7a, m₂, m₁, hi5]
        · rw [Memory.putIndex_ne _ (by decide), Memory.putIndex_ne _ (by decide),
            Memory.putIndex_ne _ (by decide)]
          simp [p7b]; omega
        · rw [Memory.putIndex_ne _ (by decide)]; simp [m₃]; omega
        · intro r hr5 hr7 hr9
          simp [m₃, p9a, p7b, p7a, m₂, m₁, hr5, hr7, hr9, hothI r hr5 hr7 hr9]
        · intro a ha
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt_a | rfl
          · dsimp [m₃, p9a, p7b, p7a, m₂, m₁, Memory.putIndex]
            rw [Memory.putData_ne _ (by omega : dst + 2 * a ≠ dst + 2 * j),
              Memory.putData_ne _ (hdst_safe a (hlt_a.trans hj)).1, hcopied a hlt_a]
          · dsimp [m₃, p9a, p7b, p7a, m₂, Memory.putIndex]; simp only [Memory.putData_same]
        · intro i hi1 hno
          dsimp [m₃, p9a, p7b, p7a, m₂, m₁, Memory.putIndex]
          rw [Memory.putData_ne _ (hno j (Nat.lt_succ_self j)),
            Memory.putData_ne _ hi1, hrestD i hi1 (fun a ha => hno a (Nat.lt_succ_of_lt ha))])
  refine ⟨t, 1 + (1 + k), by omega, by simpa [Frame.copyStrided2] using e1.seq (e2.seq hloop),
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2, ht.2.2.2.2.1⟩

def exportBaseAndNormalizedRay : Block :=
  .seq (Frame.copyStrided2 23 25 13 false)
  (.seq (Frame.addrDouble 39 13 5)
  (.seq (Frame.addrAdd 39 25 5)
  (.seq (.op (.const 7 0))
  (.seq (Block.forRange 33 13 (.seq rayAccumBody1 (.seq rayAccumBody2 rayAccumBody3)))
  (.seq (Block.forRange 33 13 rayDivBody)
    (Frame.exportOddToDirect 25 49))))))

theorem exportBaseAndNormalizedRay_correct {P_call P_out : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K} {c x₀ : Fin d → K}
    (hP0_out : P_out 0)
    (hcall_out : ∀ q, P_call q → P_out q)
    (s : Memory K) (hframe : LPOptFrameState A b c P_call s)
    (hx0 : SavedOptX0 x₀ s)
    (hw_out : ∀ j : Fin d,
      P_out (s.data (2 * (((m + m) + d) + j.val)) - s.data (2 * ((m + m) + j.val))))
    (hcw_out : ∀ j : Fin d,
      P_out (c j * (s.data (2 * (((m + m) + d) + j.val)) - s.data (2 * ((m + m) + j.val)))))
    (hpart_ray : ∀ (j : Nat) (hj : j ≤ d),
      P_out (∑ t : Fin j,
        c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ *
          (s.data (2 * (((m + m) + d) + t.val)) - s.data (2 * ((m + m) + t.val)))))
    (hdenom_nz :
      (∑ j : Fin d,
        c j * (s.data (2 * (((m + m) + d) + j.val)) - s.data (2 * ((m + m) + j.val)))) ≠ 0)
    (hdiv_out : ∀ j : Fin d,
      P_out ((s.data (2 * (((m + m) + d) + j.val)) - s.data (2 * ((m + m) + j.val))) /
        (∑ t : Fin d,
          c t * (s.data (2 * (((m + m) + d) + t.val)) - s.data (2 * ((m + m) + t.val)))))) :
    ∃ t k, k ≤ polyBound 930 3 (m + d) ∧
      Block.Eval (Memory.AllData P_out) exportBaseAndNormalizedRay s k t ∧
      (∀ (j : Nat) (hj : j < d), t.data j = x₀ ⟨j, hj⟩) ∧
      (∀ (j : Nat), j < d →
        t.data (d + j) =
          (s.data (2 * (((m + m) + d) + j)) - s.data (2 * ((m + m) + j))) /
            (∑ t : Fin d,
              c t * (s.data (2 * (((m + m) + d) + t.val)) - s.data (2 * ((m + m) + t.val))))) := by
  let L₀ := m * d + m + d
  let outOdd := (2 * L₀ + 11) + 2 * L₀ + 2 * d + 20
  let dstRayOdd := outOdd + 2 * d
  let w : Fin d → K := fun j =>
    s.data (2 * (((m + m) + d) + j.val)) - s.data (2 * ((m + m) + j.val))
  let denom : K := ∑ t : Fin d, c t * w t
  have hs_out : s.AllData P_out := fun idx => hcall_out _ (hframe.allData idx)
  have hfr_out : LPOptFrameState A b c P_out s :=
    LPOptFrameState.preserve_scratch hframe hs_out (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  obtain ⟨m1, k1, hk1, e1, hcp1, hrest1, ho1⟩ :=
    copyStrided2_false_disjoint_correct (srcReg := 23) (dstReg := 25) (countReg := 13)
      (by decide) (by decide) (by decide) s
      (fun a ha b _ => by rw [hframe.idxD] at ha; rw [hframe.idxX0Odd, hframe.idxOutOdd]; omega)
      (fun a _ => by rw [hframe.idxX0Odd]; omega)
      (fun a _ => by rw [hframe.idxOutOdd]; omega)
      hs_out
  rw [hframe.idxD] at hk1 hcp1 hrest1
  rw [hframe.idxX0Odd] at hcp1
  rw [hframe.idxOutOdd] at hcp1 hrest1
  have hfr1 : LPOptFrameState A b c P_out m1 :=
    LPOptFrameState.preserve_below hfr_out e1.safe_end
      (fun idx hlt _ h1 => hrest1 idx h1 (fun a _ => by omega))
      (fun r _ h5 h7 h9 => ho1 r h5 h7 h9)
  obtain ⟨m2, k2, hk2, e2, hd2, hi39_2, ho2⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hfr1.idxD] at hk2 hi39_2
  have hm2_25 : m2.index 25 = outOdd :=
    (ho2 25 (by decide) (by decide)).trans hfr1.idxOutOdd
  obtain ⟨m3, k3, hk3, e3, hd3, hi39_3, ho3⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 25) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_25] at hk3
  rw [hi39_2, hm2_25, Nat.add_comm (2 * d) outOdd] at hi39_3
  obtain ⟨m4, e4, hd4, hi4⟩ := step_const_opt 7 0 m3 e3.safe_end (by simpa using hP0_out)
  simp only [Rat.cast_zero] at hd4
  have hfr4 : LPOptFrameState A b c P_out m4 :=
    LPOptFrameState.preserve_scratch hfr1 e4.safe_end
      (fun idx _ _ _ h7 _ => by rw [hd4, Function.update_of_ne h7, hd3, hd2])
      (fun r _ h5 _ _ _ _ _ _ h39 => by rw [hi4, ho3 r h39 h5, ho2 r h39 h5])
  have hm4_39 : m4.index 39 = dstRayOdd := by rw [hi4]; exact hi39_3
  have hdst_bound : dstRayOdd ≤ 38 * (m + d + 1) ^ 2 := dstRayOdd_le_38_S2 m d
  let I1 : Nat → Memory K → Prop := fun j m_st =>
    m_st.index 33 = j ∧
      m_st.index 39 = dstRayOdd ∧
      LPOptFrameState A b c P_out m_st ∧
      (∀ (hj : j ≤ d),
        m_st.data 7 = ∑ t : Fin j,
          c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * w ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ∧
      (∀ idx, idx % 2 = 0 → m_st.data idx = s.data idx) ∧
      (∀ (u : Nat) (hu : u < d), m_st.data (outOdd + 2 * u) = x₀ ⟨u, hu⟩) ∧
      (∀ (u : Nat) (hu : u < j) (hud : u < d), m_st.data (dstRayOdd + 2 * u) = w ⟨u, hud⟩)
  obtain ⟨m5, kL1, hkL1, eL1, hm5I⟩ :=
    Block.Eval.forRange_invariant 33 13 d (polyBound 490 2 (m + d)) I1 m4 e4.safe_end
      ⟨by simp,
        by simpa [Memory.putIndex] using hm4_39,
        LPOptFrameState.preserve_scratch hfr4 e4.safe_end (fun _ _ _ _ _ _ => rfl)
          (fun r _ _ _ _ _ h33 _ _ _ => by simp [Memory.putIndex, h33]),
        fun _ => by simp [Memory.putIndex, hd4],
        fun idx hev => by
          simp only [Memory.putIndex]
          rw [hd4, Function.update_of_ne (by omega), hd3, hd2,
            hrest1 idx (by omega) (fun a _ => by dsimp [outOdd, L₀]; omega)],
        fun u hu => by
          simp only [Memory.putIndex]
          rw [hd4, Function.update_of_ne (by dsimp [outOdd, L₀]; omega), hd3, hd2]
          have h := hcp1 u hu
          have hs23 := hx0 u hu
          rw [hframe.idxX0Odd] at hs23
          exact h.trans hs23,
        fun _ hu => False.elim (Nat.not_lt_zero _ hu)⟩
      (fun j m_st ⟨hj33, _, hfr_j, _⟩ => ⟨hfr_j.allData, hj33, hfr_j.idxD⟩)
      (fun j hj m_st ⟨hj33, hi39_j, hfr_j, hsum_j, hev_j, hx0_j, hw_j⟩ => by
        obtain ⟨ma, ka, hka, ea, hd1_a, hi37_a, hrest_a, ho_a⟩ :=
          rayAccumBody1_correct hj m_st hfr_j.allData hj33 hfr_j.idx2M hfr_j.idx2MD
        have hma_d1 : ma.data 1 = s.data (2 * (((m + m) + d) + j)) :=
          hd1_a.trans (hev_j _ (by omega))
        have hma_pos : ma.data (2 * ((m + m) + j)) = s.data (2 * ((m + m) + j)) :=
          (hrest_a _ (by omega)).trans (hev_j _ (by omega))
        obtain ⟨mb, kb, hkb, eb, hd9_b, hi35_b, hrest_b, ho_b⟩ :=
          rayAccumBody2_correct hj ma ea.safe_end
            ((ho_a 33 (by decide) (by decide) (by decide)).trans hj33)
            hi37_a
            (by rw [hma_d1, hma_pos]; exact hw_out ⟨j, hj⟩)
        have hmb_d9 : mb.data 9 = w ⟨j, hj⟩ := by
          rw [hd9_b, hma_d1, hma_pos]
        have hmb_d7 : mb.data 7 =
            ∑ t : Fin j,
              c ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt hj)⟩ *
                w ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt hj)⟩ := by
          rw [hrest_b 7 (by decide) (by decide), hrest_a 7 (by decide), hsum_j (Nat.le_of_lt hj)]
        have hsum_next :
            mb.data 7 + c ⟨j, hj⟩ * mb.data 9 =
              ∑ t : Fin (j + 1),
                c ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.succ_le_of_lt hj)⟩ *
                  w ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.succ_le_of_lt hj)⟩ := by
          rw [Fin.sum_univ_castSucc, hmb_d7, hmb_d9]
          rfl
        have hfr_b : LPOptFrameState A b c P_out mb :=
          LPOptFrameState.preserve_scratch hfr_j eb.safe_end
            (fun idx _ h1 h5 _ h9 => (hrest_b idx h5 h9).trans (hrest_a idx h1))
            (fun r _ h5 _ _ _ _ h35 h37 _ => (ho_b r h5 h35 h37).trans (ho_a r h5 h35 h37))
        have hmb_33 : mb.index 33 = j :=
          (ho_b 33 (by decide) (by decide) (by decide)).trans
            ((ho_a 33 (by decide) (by decide) (by decide)).trans hj33)
        have hmb_39 : mb.index 39 = dstRayOdd :=
          (ho_b 39 (by decide) (by decide) (by decide)).trans
            ((ho_a 39 (by decide) (by decide) (by decide)).trans hi39_j)
        obtain ⟨mc, kc, hkc, ec, hdw_c, hd7_c, hrest_c, ho_c⟩ :=
          rayAccumBody3_correct hj (by dsimp [dstRayOdd, outOdd, L₀]; omega)
            (by dsimp [dstRayOdd, outOdd, L₀]; omega) mb hfr_b hmb_33 hi35_b hmb_39 hdst_bound
            (by rw [hmb_d9]; exact hcw_out ⟨j, hj⟩)
            (by rw [hsum_next]; exact hpart_ray (j + 1) (Nat.succ_le_of_lt hj))
        have hmc_33 : mc.index 33 = j :=
          (ho_c 33 (by decide) (by decide) (by decide) (by decide)).trans hmb_33
        have hmc_39 : mc.index 39 = dstRayOdd :=
          (ho_c 39 (by decide) (by decide) (by decide) (by decide)).trans hmb_39
        have hk_abc : ka + (kb + kc) ≤ polyBound 490 2 (m + d) := by
          unfold polyBound at hka hkb hkc ⊢
          linarith only [hka, hkb, hkc]
        refine ⟨mc, ka + (kb + kc), hk_abc, ea.seq (eb.seq ec), ?_⟩
        rw [hmc_33]
        have hkeepI_c (r : Nat) (h5 : r ≠ 5) (h7 : r ≠ 7) (h35 : r ≠ 35) (h37 : r ≠ 37) :
            mc.index r = m_st.index r :=
          (ho_c r h5 h7 h35 h37).trans ((ho_b r h5 h35 h37).trans (ho_a r h5 h35 h37))
        refine ⟨by simp,
          by simpa [Memory.putIndex] using hmc_39,
          { allData := ec.safe_end
            dataZero3 := by
              simp only [Memory.putIndex]
              rw [hrest_c 3 (by decide) (by decide) (by decide) (by dsimp [dstRayOdd, outOdd, L₀]; omega)]
              exact hfr_b.dataZero3
            indexZero3 := by simpa [Memory.putIndex] using (hkeepI_c 3 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.indexZero3
            idxM := by simpa [Memory.putIndex] using (hkeepI_c 11 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxM
            idxD := by simpa [Memory.putIndex] using (hkeepI_c 13 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxD
            idxMD := by simpa [Memory.putIndex] using (hkeepI_c 15 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxMD
            idxLP := by simpa [Memory.putIndex] using (hkeepI_c 17 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxLP
            idxL0 := by simpa [Memory.putIndex] using (hkeepI_c 19 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxL0
            idxBaseOdd := by simpa [Memory.putIndex] using (hkeepI_c 21 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxBaseOdd
            idxX0Odd := by simpa [Memory.putIndex] using (hkeepI_c 23 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxX0Odd
            idxOutOdd := by simpa [Memory.putIndex] using (hkeepI_c 25 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxOutOdd
            idxDJoint := by simpa [Memory.putIndex] using (hkeepI_c 27 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxDJoint
            idxMJoint := by simpa [Memory.putIndex] using (hkeepI_c 29 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxMJoint
            idx2M := by simpa [Memory.putIndex] using (hkeepI_c 41 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idx2M
            idx2MD := by simpa [Memory.putIndex] using (hkeepI_c 43 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idx2MD
            idx2M2D := by simpa [Memory.putIndex] using (hkeepI_c 45 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idx2M2D
            idxDM1 := by simpa [Memory.putIndex] using (hkeepI_c 47 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idxDM1
            idx2D := by simpa [Memory.putIndex] using (hkeepI_c 49 (by decide) (by decide) (by decide) (by decide)).trans hfr_j.idx2D
            savedTape := fun u hu => by
              simp only [Memory.putIndex]
              rw [hrest_c _ (by omega) (by omega) (by omega) (by dsimp [dstRayOdd, outOdd, L₀]; omega)]
              exact hfr_b.savedTape u hu },
          fun _ => by
            simp only [Memory.putIndex]
            rw [hd7_c, hsum_next],
          fun idx hev => by
            simp only [Memory.putIndex]
            rw [hrest_c idx (by omega) (by omega) (by omega) (by dsimp [dstRayOdd, outOdd, L₀]; omega),
              hrest_b idx (by omega) (by omega), hrest_a idx (by omega), hev_j idx hev],
          fun u hu => by
            simp only [Memory.putIndex]
            rw [hrest_c (outOdd + 2 * u) (by dsimp [outOdd, L₀]; omega) (by dsimp [outOdd, L₀]; omega)
              (by dsimp [outOdd, L₀]; omega) (by dsimp [dstRayOdd]; omega),
              hrest_b _ (by dsimp [outOdd, L₀]; omega) (by dsimp [outOdd, L₀]; omega),
              hrest_a _ (by dsimp [outOdd, L₀]; omega), hx0_j u hu],
          fun u hu hud => by
            simp only [Memory.putIndex]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt_u | rfl
            · rw [hrest_c (dstRayOdd + 2 * u) (by dsimp [dstRayOdd, outOdd, L₀]; omega)
                (by dsimp [dstRayOdd, outOdd, L₀]; omega) (by dsimp [dstRayOdd, outOdd, L₀]; omega)
                (by omega),
                hrest_b _ (by dsimp [dstRayOdd, outOdd, L₀]; omega)
                  (by dsimp [dstRayOdd, outOdd, L₀]; omega),
                hrest_a _ (by dsimp [dstRayOdd, outOdd, L₀]; omega), hw_j u hlt_u hud]
            · rw [hdw_c, hmb_d9]⟩)
  rcases hm5I with ⟨_, hi39_5, hfr5, hsum5, _, hx0_5, hw_5⟩
  have hm5_d7 : m5.data 7 = denom := hsum5 (le_refl d)
  let I2 : Nat → Memory K → Prop := fun j m_st =>
    m_st.AllData P_out ∧
      m_st.index 33 = j ∧
      m_st.index 13 = d ∧
      m_st.index 25 = outOdd ∧
      m_st.index 39 = dstRayOdd ∧
      m_st.index 49 = d + d ∧
      m_st.data 7 = denom ∧
      (∀ (u : Nat) (hu : u < d), m_st.data (outOdd + 2 * u) = x₀ ⟨u, hu⟩) ∧
      (∀ (u : Nat) (hu : u < j) (hud : u < d), m_st.data (dstRayOdd + 2 * u) = w ⟨u, hud⟩ / denom) ∧
      (∀ (u : Nat) (_ : j ≤ u) (hud : u < d), m_st.data (dstRayOdd + 2 * u) = w ⟨u, hud⟩)
  obtain ⟨m6, kL2, hkL2, eL2, hm6I⟩ :=
    Block.Eval.forRange_invariant 33 13 d (polyBound 180 2 (m + d)) I2 m5 hfr5.allData
      ⟨hfr5.allData, by simp, by simpa [Memory.putIndex] using hfr5.idxD,
        by simpa [Memory.putIndex] using hfr5.idxOutOdd,
        by simpa [Memory.putIndex] using hi39_5,
        by simpa [Memory.putIndex] using hfr5.idx2D,
        hm5_d7, hx0_5,
        fun _ hu => False.elim (Nat.not_lt_zero _ hu),
        fun u _ hud => hw_5 u hud hud⟩
      (fun j m_st ⟨hall_j, hj33, hd13, _⟩ => ⟨hall_j, hj33, hd13⟩)
      (fun j hj m_st ⟨hall_j, hj33, hd13, ho25, hi39_j, hi49_j, hd7_j, hx0_j, hdiv_done, hraw_rem⟩ => by
        have hcur_w : m_st.data (dstRayOdd + 2 * j) = w ⟨j, hj⟩ := hraw_rem j (le_refl j) hj
        obtain ⟨md, kd, hkd, ed, hdiv_d, hrest_d, ho_d⟩ :=
          rayDivBody_correct hj (by dsimp [dstRayOdd, outOdd, L₀]; omega) hdst_bound
            m_st hall_j hj33 hi39_j (by rw [hd7_j]; exact hdenom_nz)
            (by rw [hcur_w, hd7_j]; exact hdiv_out ⟨j, hj⟩)
        have hmd_33 : md.index 33 = j := (ho_d 33 (by decide) (by decide)).trans hj33
        refine ⟨md, kd, hkd, ed, ?_⟩
        rw [hmd_33]
        refine ⟨ed.safe_end, by simp,
          by simpa [Memory.putIndex] using (ho_d 13 (by decide) (by decide)).trans hd13,
          by simpa [Memory.putIndex] using (ho_d 25 (by decide) (by decide)).trans ho25,
          by simpa [Memory.putIndex] using (ho_d 39 (by decide) (by decide)).trans hi39_j,
          by simpa [Memory.putIndex] using (ho_d 49 (by decide) (by decide)).trans hi49_j,
          by simp only [Memory.putIndex]; rw [hrest_d 7 (by decide) (by decide)
              (by dsimp [dstRayOdd, outOdd, L₀]; omega), hd7_j],
          fun u hu => by
            simp only [Memory.putIndex]
            rw [hrest_d (outOdd + 2 * u) (by dsimp [outOdd, L₀]; omega)
              (by dsimp [outOdd, L₀]; omega) (by dsimp [dstRayOdd]; omega), hx0_j u hu],
          fun u hu hud => by
            simp only [Memory.putIndex]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt_u | rfl
            · rw [hrest_d (dstRayOdd + 2 * u) (by dsimp [dstRayOdd, outOdd, L₀]; omega)
                (by dsimp [dstRayOdd, outOdd, L₀]; omega) (by omega), hdiv_done u hlt_u hud]
            · rw [hdiv_d, hcur_w, hd7_j],
          fun u hge_u hud => by
            simp only [Memory.putIndex]
            rw [hrest_d (dstRayOdd + 2 * u) (by dsimp [dstRayOdd, outOdd, L₀]; omega)
              (by dsimp [dstRayOdd, outOdd, L₀]; omega) (by omega),
              hraw_rem u (Nat.le_of_succ_le hge_u) hud]⟩)
  rcases hm6I with ⟨hall6, _, _, ho25_6, _, hi49_6, _, hx0_6, hdiv_6, _⟩
  obtain ⟨t, k7, hk7, e7, hexp⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 25) (countReg := 49)
      (by decide) (by decide) m6
      (by rw [hi49_6, ho25_6]; dsimp [outOdd, L₀]; omega) hall6
  rw [hi49_6] at hk7
  rw [ho25_6, hi49_6] at hexp
  have hevalAll : Block.Eval (Memory.AllData P_out) exportBaseAndNormalizedRay s
      (k1 + (k2 + (k3 + (1 + (kL1 + (kL2 + k7)))))) t :=
    e1.seq (e2.seq (e3.seq (e4.seq (eL1.seq (eL2.seq e7)))))
  refine ⟨t, k1 + (k2 + (k3 + (1 + (kL1 + (kL2 + k7))))), ?_, hevalAll, ?_, ?_⟩
  · have hkL1' : kL1 ≤ polyBound 500 3 (m + d) :=
      forRange_opt_bound_S3 (Nat.le_add_left d m) (by omega)
    have hkL2' : kL2 ≤ polyBound 190 3 (m + d) :=
      forRange_opt_bound_S3 (Nat.le_add_left d m) (by omega)
    have hL0 : L₀ ≤ (m + d + 1) ^ 2 := opt_L0_le_S2 m d
    have hS : 1 ≤ m + d + 1 := by omega
    have hp2 : (m + d + 1) ^ 2 ≤ (m + d + 1) ^ 3 := Nat.pow_le_pow_right hS (by decide)
    have hk_rest : k1 + k2 + k3 + 1 + k7 ≤ 240 * (m + d + 1) ^ 2 := by
      dsimp [outOdd, L₀] at hk3 hL0
      linarith only [hk1, hk2, hk3, hk7, hL0, opt_d_le_S2 m d, opt_one_le_S2 m d]
    have hk_rest3 : k1 + k2 + k3 + 1 + k7 ≤ 240 * (m + d + 1) ^ 3 :=
      hk_rest.trans (Nat.mul_le_mul_left 240 hp2)
    unfold polyBound at hkL1' hkL2' ⊢
    linarith only [hkL1', hkL2', hk_rest3]
  · intro j hj
    rw [hexp j (by omega), hx0_6 j hj]
  · intro j hj
    rw [hexp (d + j) (by omega), show outOdd + 2 * (d + j) = dstRayOdd + 2 * j by
        dsimp [dstRayOdd]; omega,
      hdiv_6 j hj hj]

end OptEpilogues

/-! ## Uniform Two-Call LP Optimization RAM Compiler (`compileLPOptimization`, `Corollary 1.2`) -/

section LPOptimizationCompiler

/-- Total step-bound exponent for `compileLPOptimization`. -/
def lpOptStepExp (eLP : Nat) : Nat :=
  max (max (clearExp eLP + 1) eLP) 4

/-- Total step-bound coefficient for `compileLPOptimization`. -/
def lpOptStepCoef (pLP : Program) (cLP eLP : Nat) : Nat :=
  2 * cLP + 2 * (cLP * 4 ^ eLP) + resetBoundCoef pLP cLP eLP + 3900

private theorem codeAt_10
    (s1 s2 s3 : Program) (i4 : Instr)
    (s5 s6 s7 : Program) (i8 : Instr)
    (s9 : Program) (i10 i11 : Instr)
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 : Nat}
    (h1 : p1 = s1.length)
    (h2 : p2 = p1 + s2.length)
    (h3 : p3 = p2 + s3.length)
    (h4 : p4 = p3 + 1)
    (h5 : p5 = p4 + s5.length)
    (h6 : p6 = p5 + s6.length)
    (h7 : p7 = p6 + s7.length)
    (h8 : p8 = p7 + 1)
    (h9 : p9 = p8 + s9.length) :
    let prog := s1 ++ (s2 ++ (s3 ++ ([i4] ++ (s5 ++ (s6 ++ (s7 ++ ([i8] ++
      (s9 ++ ([i10] ++ [i11])))))))))
    CodeAt prog 0 s1 ∧
    CodeAt prog p1 s2 ∧
    CodeAt prog p2 s3 ∧
    prog[p3]? = some i4 ∧
    CodeAt prog p4 s5 ∧
    CodeAt prog p5 s6 ∧
    CodeAt prog p6 s7 ∧
    prog[p7]? = some i8 ∧
    CodeAt prog p8 s9 ∧
    prog[p9]? = some i10 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro prog
  have w0 := CodeAt.whole prog
  have w1 := w0.right; rw [Nat.zero_add] at w1
  have w2 := w1.right
  have w3 := w2.right
  have w4 := w3.right; simp only [List.length_singleton] at w4
  have w5 := w4.right
  have w6 := w5.right
  have w7 := w6.right
  have w8 := w7.right; simp only [List.length_singleton] at w8
  have w9 := w8.right
  exact ⟨w0.left, w1.left, w2.left, w3.left.head, w4.left, w5.left, w6.left, w7.left.head,
    w8.left, w9.left.head⟩

/-- Compile any uniform LP-feasibility solver `(pLP, cLP, eLP)` into a single uniform
`OrderedFieldRAM.Program` solving Linear Optimization `max {cᵀ x : A x ≤ b}` (`Corollary 1.2`). -/
def compileLPOptimization (pLP : Program) (cLP eLP : Nat) : Program :=
  let pre1 := Block.seq initLPOptFrameBlock assembleInitialLPForOpt
  let subLP := (pLP.map Call.width).sum
  let epiCert1 := exportEvenVector 11 25
  let mid12 := Block.seq saveOptX0 (.seq (resetOptEvenBank pLP cLP eLP) assembleJointLP)
  let epiOpt2 := exportOptimalPairAndValue
  let epiRay2 := exportBaseAndNormalizedRay
  let pcCall1 := pre1.size
  let pcCert1 := pcCall1 + subLP
  let pcHalt0 := pcCert1 + epiCert1.size
  let pcFeas1 := pcHalt0 + 1
  let pcCall2 := pcFeas1 + mid12.size
  let pcOpt2 := pcCall2 + subLP
  let pcHalt1 := pcOpt2 + epiOpt2.size
  let pcRay2 := pcHalt1 + 1
  pre1.compile 0 ++
    (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1) ++
      (epiCert1.compile pcCert1 ++
        ([.halt 0] ++
          (mid12.compile pcFeas1 ++
            (Call.subroutine pLP pcCall2 (retAVI pcOpt2 pcRay2) ++
              (epiOpt2.compile pcOpt2 ++
                ([.halt 1] ++
                  (epiRay2.compile pcRay2 ++
                    ([.halt 2] ++ [.halt 2])))))))))

private theorem mul_pow_le_lpOptStepExp {c S eLP p : Nat} (hS : 1 ≤ S)
    (hp : p ≤ lpOptStepExp eLP) : c * S ^ p ≤ c * S ^ lpOptStepExp eLP :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right hS hp)

theorem compileLPOptimization_trace {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P_call P_out : K → Prop} {m d : Nat}
    (pLP : Program) (cLP eLP : Nat)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (c : Fin d → K)
    (hP0 : P_call 0) (hPm1 : P_call (-1)) (hPneg : ∀ x, P_call x → P_call (-x))
    (hs₀ : (start [m, d] (lpOptInput A b c)).memory.AllData P_call)
    (hcall_out : ∀ x, P_call x → P_out x)
    (hsub_out : ∀ x y, P_call x → P_call y → P_out (x - y))
    (hmul_out : ∀ x y, P_call x → P_call y → P_out (x * y))
    (hmul_sub_out : ∀ x y z, P_call x → P_call y → P_call z → P_out (x * (y - z)))
    (hpart_dot_out : ∀ (vec : Fin d → K), (∀ j, P_call (vec j)) →
      ∀ (j : Nat) (hj : j ≤ d),
        P_out (∑ t : Fin j,
          c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * vec ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩))
    (hpart_ray_out : ∀ (uPos uNeg : Fin d → K),
      (∀ j, P_call (uPos j)) → (∀ j, P_call (uNeg j)) →
      ∀ (j : Nat) (hj : j ≤ d),
        P_out (∑ t : Fin j,
          c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ *
            (uNeg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ -
              uPos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)))
    (hdiv_ray_out : ∀ (uPos uNeg : Fin d → K),
      (∀ j, P_call (uPos j)) → (∀ j, P_call (uNeg j)) →
      ∀ j : Fin d,
        P_out ((uNeg j - uPos j) / (∑ t : Fin d, c t * (uNeg t - uPos t))))
    (hLP1 : ∃ (k₁ : Nat) (tr₁ : Fin (k₁ + 1) → State K),
      Trace pLP (start [m, d] (lpInput A b)) k₁ tr₁ ∧
      k₁ ≤ polyBound cLP eLP (m + d) ∧
      (∀ i, (tr₁ i).memory.AllData P_call) ∧
      LPFeasibilityOutput A b (tr₁ (Fin.last k₁)))
    (hLP2 : ∃ (k₂ : Nat) (tr₂ : Fin (k₂ + 1) → State K),
      Trace pLP (start [(((m + m) + d) + d) + 1, d + m]
        (lpInput (lpJointMatrix A b c) (lpJointRHS b c))) k₂ tr₂ ∧
      k₂ ≤ polyBound cLP eLP (((((m + m) + d) + d) + 1) + (d + m)) ∧
      (∀ i, (tr₂ i).memory.AllData P_call) ∧
      LPFeasibilityOutput (lpJointMatrix A b c) (lpJointRHS b c) (tr₂ (Fin.last k₂))) :
    ∃ (k_tot : Nat) (trace_tot : Fin (k_tot + 1) → State K),
      Trace (compileLPOptimization pLP cLP eLP) (start [m, d] (lpOptInput A b c))
        k_tot trace_tot ∧
      k_tot ≤ polyBound (lpOptStepCoef pLP cLP eLP) (lpOptStepExp eLP) (m + d) ∧
      (∀ i, (trace_tot i).memory.AllData P_out) ∧
      LPOptimizationOutput A b c (trace_tot (Fin.last k_tot)) := by
  let prog := compileLPOptimization pLP cLP eLP
  let pre1 := Block.seq initLPOptFrameBlock assembleInitialLPForOpt
  let subLP := (pLP.map Call.width).sum
  let epiCert1 := exportEvenVector 11 25
  let mid12 := Block.seq saveOptX0 (.seq (resetOptEvenBank pLP cLP eLP) assembleJointLP)
  let epiOpt2 := exportOptimalPairAndValue
  let epiRay2 := exportBaseAndNormalizedRay
  let pcCall1 := pre1.size
  let pcCert1 := pcCall1 + subLP
  let pcHalt0 := pcCert1 + epiCert1.size
  let pcFeas1 := pcHalt0 + 1
  let pcCall2 := pcFeas1 + mid12.size
  let pcOpt2 := pcCall2 + subLP
  let pcHalt1 := pcOpt2 + epiOpt2.size
  let pcRay2 := pcHalt1 + 1
  let pcHalt2 := pcRay2 + epiRay2.size
  let S := m + d + 1
  let E_tot := lpOptStepExp eLP
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE_pos : 1 ≤ S ^ E_tot := Nat.one_le_pow E_tot S hS1
  have he1 : 1 ≤ E_tot := le_trans (by decide : 1 ≤ 4) (le_max_right _ 4)
  have he2 : 2 ≤ E_tot := le_trans (by decide : 2 ≤ 4) (le_max_right _ 4)
  have he3 : 3 ≤ E_tot := le_trans (by decide : 3 ≤ 4) (le_max_right _ 4)
  have he4 : 4 ≤ E_tot := le_max_right _ 4
  have heRst : clearExp eLP + 1 ≤ E_tot :=
    le_trans (le_max_left _ _) (le_max_left _ 4)
  have heLP_tot : eLP ≤ E_tot :=
    le_trans (le_max_right _ _) (le_max_left _ 4)
  obtain ⟨hcode_pre1, hcode_sub1, hcode_epiCert1, hhalt0_at, hcode_mid12, hcode_sub2,
      hcode_epiOpt2, hhalt1_at, hcode_epiRay2, hhalt2_at⟩ :
      CodeAt prog 0 (pre1.compile 0) ∧
      CodeAt prog pcCall1 (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1)) ∧
      CodeAt prog pcCert1 (epiCert1.compile pcCert1) ∧
      prog[pcHalt0]? = some (.halt 0) ∧
      CodeAt prog pcFeas1 (mid12.compile pcFeas1) ∧
      CodeAt prog pcCall2 (Call.subroutine pLP pcCall2 (retAVI pcOpt2 pcRay2)) ∧
      CodeAt prog pcOpt2 (epiOpt2.compile pcOpt2) ∧
      prog[pcHalt1]? = some (.halt 1) ∧
      CodeAt prog pcRay2 (epiRay2.compile pcRay2) ∧
      prog[pcHalt2]? = some (.halt 2) :=
    codeAt_10
      (pre1.compile 0)
      (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1))
      (epiCert1.compile pcCert1)
      (.halt 0)
      (mid12.compile pcFeas1)
      (Call.subroutine pLP pcCall2 (retAVI pcOpt2 pcRay2))
      (epiOpt2.compile pcOpt2)
      (.halt 1)
      (epiRay2.compile pcRay2)
      (.halt 2)
      (.halt 2)
      (Block.length_compile pre1 0).symm
      (by dsimp only [pcCert1, subLP]; rw [Call.subroutine_length])
      (by dsimp only [pcHalt0]; rw [Block.length_compile])
      rfl
      (by dsimp only [pcCall2]; rw [Block.length_compile])
      (by dsimp only [pcOpt2, subLP]; rw [Call.subroutine_length])
      (by dsimp only [pcHalt1]; rw [Block.length_compile])
      rfl
      (by dsimp only [pcHalt2]; rw [Block.length_compile])
  -- Stage 1: initLPOptFrameBlock + assembleInitialLPForOpt + Call 1
  obtain ⟨t_init, k_init, hk_init, e_init, hfr_init, hev_init⟩ :=
    initLPOptFrameBlock_correct A b c hP0 hs₀
  obtain ⟨t_pre1, k_asm1, hk_asm1, e_asm1, hfr_pre1, hpack_pre1⟩ :=
    assembleInitialLPForOpt_correct A b c t_init hfr_init hev_init
  have hexec_pre1 : Execution prog (fun st => st.memory.AllData P_out)
      (start [m, d] (lpOptInput A b c)) (k_init + k_asm1) (t_pre1.atPC pcCall1) := by
    have h0 : (start [m, d] (lpOptInput A b c)).memory.atPC 0 = start [m, d] (lpOptInput A b c) :=
      rfl
    have hc := (e_init.seq e_asm1).compile_correct hcode_pre1
    rw [h0, Nat.zero_add] at hc
    exact hc.weaken (fun _ h j => hcall_out _ (h j))
  obtain ⟨k_lp1, tr_lp1, htr_lp1, hk_lp1, hbits_lp1, hout_lp1⟩ := hLP1
  let f1 := Call.oddFrame t_pre1
  have hf1_call : f1.AllData P_call := fun j => hfr_pre1.allData (2 * j + 1)
  have hexec_virt1 : Execution pLP
      (fun st => (fun d => ∀ j, P_call (d j)) (Call.pack st.memory f1).data)
      (start [m, d] (lpInput A b)) k_lp1 (tr_lp1 (Fin.last k_lp1)) :=
    Execution.of_trace htr_lp1 (fun i => Call.pack_allData _ f1 (hbits_lp1 i) hf1_call)
  obtain ⟨l_sub1, hl_sub1, hexec_sub1_raw⟩ :=
    Call.simulate_execution (good := fun d => ∀ j, P_call (d j)) hcode_sub1 hexec_virt1
  have himg_start1 :
      Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1)
        (start [m, d] (lpInput A b)) = t_pre1.atPC pcCall1 := by
    change (Call.pack (start [m, d] (lpInput A b)).memory f1).atPC
      (Layout.addr pLP Call.width pcCall1 0) = t_pre1.atPC pcCall1
    rw [Layout.addr_zero, hpack_pre1]
  rw [himg_start1] at hexec_sub1_raw
  have hexec_sub1 : Execution prog (fun st => st.memory.AllData P_out)
      (t_pre1.atPC pcCall1) l_sub1
      (Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1)
        (tr_lp1 (Fin.last k_lp1))) :=
    hexec_sub1_raw.weaken (fun _ h j => hcall_out _ (h j))
  let s_end1 := tr_lp1 (Fin.last k_lp1)
  let m_ret1 := Call.pack s_end1.memory f1
  have hm_ret1_call : m_ret1.AllData P_call :=
    Call.pack_allData s_end1.memory f1 (hbits_lp1 (Fin.last k_lp1)) hf1_call
  have hfr_ret1 : LPOptFrameState A b c P_call m_ret1 :=
    LPOptFrameState.preserve_scratch hfr_pre1 hm_ret1_call
      (fun i hodd _ _ _ _ => by
        have : 2 * (i / 2) + 1 = i := by omega
        rw [← this]; simp [m_ret1, f1, Call.oddFrame])
      (fun r hodd _ _ _ _ _ _ _ _ => by
        have : 2 * (r / 2) + 1 = r := by omega
        rw [← this]; simp [m_ret1, f1, Call.oddFrame])
  have hk_pre1_bound : k_init + k_asm1 ≤ 490 * S ^ E_tot := by
    have h1 : k_init ≤ 450 * S ^ E_tot :=
      (hk_init : k_init ≤ 450 * S ^ 2).trans (mul_pow_le_lpOptStepExp hS1 he2)
    have h2 : k_asm1 ≤ 40 * S ^ E_tot :=
      (hk_asm1 : k_asm1 ≤ 40 * S ^ 2).trans (mul_pow_le_lpOptStepExp hS1 he2)
    linarith only [h1, h2]
  have hl_sub1_bound : l_sub1 ≤ (2 * cLP) * S ^ E_tot := by
    have h1 : k_lp1 ≤ cLP * S ^ E_tot :=
      (hk_lp1 : k_lp1 ≤ cLP * S ^ eLP).trans (mul_pow_le_lpOptStepExp hS1 heLP_tot)
    calc
      l_sub1 ≤ 2 * k_lp1 := hl_sub1
      _ ≤ 2 * (cLP * S ^ E_tot) := Nat.mul_le_mul_left 2 h1
      _ = (2 * cLP) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
  rcases hout_lp1 with ⟨hout1_0, hx0_feas⟩ | ⟨hout1_1, hcert1⟩
  · -- Stage 1 feasible (`tag = 0`): save `x₀`, reset even bank, assemble joint LP, run Call 2
    have himg_end1 :
        Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1) s_end1 =
          m_ret1.atPC pcFeas1 := by
      simp [Call.image, Call.position, s_end1, hout1_0, retAVI, m_ret1]
    rw [himg_end1] at hexec_sub1
    let x₀ : Fin d → K := readVector s_end1 0 d
    obtain ⟨t_save, k_save, hk_save, e_save, hfr_save, hsaved_save, hev_save⟩ :=
      saveOptX0_correct m_ret1 hfr_ret1
    have hsaved_x0_save : SavedOptX0 x₀ t_save := by
      intro j hj
      exact (hsaved_save j hj).trans (by simp [x₀, m_ret1, State.memory, readVector])
    have hfar1 : ∀ i, clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP ≤ i →
        t_save.data (2 * i) = 0 ∧ t_save.index (2 * i) = 0 := by
      intro i hi
      obtain ⟨hd_eq, hi_eq⟩ := hev_save i
      obtain ⟨hd0, hi0⟩ := even_zero_above_clearBound (lpInput_length A b)
        (by omega : m + d + 1 ≤ 3 * (m + d + 1)) htr_lp1 hk_lp1 f1 hi
      exact ⟨hd_eq.trans hd0, hi_eq.trans hi0⟩
    obtain ⟨t_rst1, k_rst1, hk_rst1, e_rst1, hfr_rst1, hev_rst1, hodd_rst1⟩ :=
      resetOptEvenBank_correct pLP cLP eLP hP0 t_save hfr_save hfar1
    have hsaved_x0_rst1 : SavedOptX0 x₀ t_rst1 :=
      SavedOptX0.of_odd_preserve hfr_save hfr_rst1 hsaved_x0_save
        (fun idx hodd _ h3 _ _ _ => by
          have hdecomp : 2 * (idx / 2) + 1 = idx := by omega
          rw [← hdecomp] at h3 ⊢
          exact hodd_rst1 (idx / 2) h3)
    obtain ⟨t_pre2, k_asm2, hk_asm2, e_asm2, hfr_pre2, hpack_pre2, hodd_asm2⟩ :=
      assembleJointLP_correct A b c hPm1 hPneg t_rst1 hfr_rst1 hev_rst1
    have hsaved_x0_pre2 : SavedOptX0 x₀ t_pre2 :=
      SavedOptX0.of_odd_preserve hfr_rst1 hfr_pre2 hsaved_x0_rst1
        (fun idx hodd h1 h3 h5 _ _ => hodd_asm2 idx hodd h1 h3 h5)
    have hexec_mid12 : Execution prog (fun st => st.memory.AllData P_out)
        (m_ret1.atPC pcFeas1) (k_save + (k_rst1 + k_asm2)) (t_pre2.atPC pcCall2) :=
      ((e_save.seq (e_rst1.seq e_asm2)).compile_correct hcode_mid12).weaken
        (fun _ h j => hcall_out _ (h j))
    have hk_mid12_bound :
        k_save + (k_rst1 + k_asm2) ≤
          resetBoundCoef pLP cLP eLP * S ^ E_tot + 2014 * S ^ E_tot := by
      have h1 : k_save ≤ 14 * S ^ E_tot :=
        (hk_save : k_save ≤ 14 * S ^ 1).trans (mul_pow_le_lpOptStepExp hS1 he1)
      have h2 : k_rst1 ≤ resetBoundCoef pLP cLP eLP * S ^ E_tot :=
        (hk_rst1 : k_rst1 ≤ resetBoundCoef pLP cLP eLP * S ^ (clearExp eLP + 1)).trans
          (mul_pow_le_lpOptStepExp hS1 heRst)
      have h3 : k_asm2 ≤ 2000 * S ^ E_tot :=
        (hk_asm2 : k_asm2 ≤ 2000 * S ^ 4).trans (mul_pow_le_lpOptStepExp hS1 he4)
      linarith only [h1, h2, h3]
    -- Call 2: pLP on `(lpJointMatrix A b c, lpJointRHS b c)`
    obtain ⟨k_lp2, tr_lp2, htr_lp2, hk_lp2, hbits_lp2, hout_lp2⟩ := hLP2
    let M_j := (((m + m) + d) + d) + 1
    let D_j := d + m
    let f2 := Call.oddFrame t_pre2
    have hf2_call : f2.AllData P_call := fun j => hfr_pre2.allData (2 * j + 1)
    have hexec_virt2 : Execution pLP
        (fun st => (fun d => ∀ j, P_call (d j)) (Call.pack st.memory f2).data)
        (start [M_j, D_j] (lpInput (lpJointMatrix A b c) (lpJointRHS b c)))
        k_lp2 (tr_lp2 (Fin.last k_lp2)) :=
      Execution.of_trace htr_lp2 (fun i => Call.pack_allData _ f2 (hbits_lp2 i) hf2_call)
    obtain ⟨l_sub2, hl_sub2, hexec_sub2_raw⟩ :=
      Call.simulate_execution (good := fun d => ∀ j, P_call (d j)) hcode_sub2 hexec_virt2
    have himg_start2 :
        Call.image f2 (retAVI pcOpt2 pcRay2) (Layout.addr pLP Call.width pcCall2)
          (start [M_j, D_j] (lpInput (lpJointMatrix A b c) (lpJointRHS b c))) =
          t_pre2.atPC pcCall2 := by
      change (Call.pack
        (start [M_j, D_j] (lpInput (lpJointMatrix A b c) (lpJointRHS b c))).memory
        f2).atPC (Layout.addr pLP Call.width pcCall2 0) = t_pre2.atPC pcCall2
      rw [Layout.addr_zero, hpack_pre2]
    rw [himg_start2] at hexec_sub2_raw
    have hexec_sub2 : Execution prog (fun st => st.memory.AllData P_out)
        (t_pre2.atPC pcCall2) l_sub2
        (Call.image f2 (retAVI pcOpt2 pcRay2) (Layout.addr pLP Call.width pcCall2)
          (tr_lp2 (Fin.last k_lp2))) :=
      hexec_sub2_raw.weaken (fun _ h j => hcall_out _ (h j))
    let s_end2 := tr_lp2 (Fin.last k_lp2)
    let m_ret2 := Call.pack s_end2.memory f2
    have hm_ret2_call : m_ret2.AllData P_call :=
      Call.pack_allData s_end2.memory f2 (hbits_lp2 (Fin.last k_lp2)) hf2_call
    have hfr_ret2 : LPOptFrameState A b c P_call m_ret2 :=
      LPOptFrameState.preserve_scratch hfr_pre2 hm_ret2_call
        (fun i hodd _ _ _ _ => by
          have : 2 * (i / 2) + 1 = i := by omega
          rw [← this]; simp [m_ret2, f2, Call.oddFrame])
        (fun r hodd _ _ _ _ _ _ _ _ => by
          have : 2 * (r / 2) + 1 = r := by omega
          rw [← this]; simp [m_ret2, f2, Call.oddFrame])
    have hsaved_x0_ret2 : SavedOptX0 x₀ m_ret2 :=
      SavedOptX0.of_odd_preserve hfr_pre2 hfr_ret2 hsaved_x0_pre2
        (fun idx hodd _ _ _ _ _ => by
          have : 2 * (idx / 2) + 1 = idx := by omega
          rw [← this]; simp [m_ret2, f2, Call.oddFrame])
    have hl_sub2_bound : l_sub2 ≤ (2 * (cLP * 4 ^ eLP)) * S ^ E_tot := by
      have hmrec_S : M_j + D_j + 1 ≤ 4 * S := by dsimp [M_j, D_j, S]; omega
      have hpow : (M_j + D_j + 1) ^ eLP ≤ 4 ^ eLP * S ^ E_tot := by
        calc
          (M_j + D_j + 1) ^ eLP ≤ (4 * S) ^ eLP := Nat.pow_le_pow_left hmrec_S eLP
          _ = 4 ^ eLP * S ^ eLP := Nat.mul_pow 4 S eLP
          _ ≤ 4 ^ eLP * S ^ E_tot := mul_pow_le_lpOptStepExp hS1 heLP_tot
      have hk2 : k_lp2 ≤ (cLP * 4 ^ eLP) * S ^ E_tot := by
        calc
          k_lp2 ≤ cLP * (M_j + D_j + 1) ^ eLP := hk_lp2
          _ ≤ cLP * (4 ^ eLP * S ^ E_tot) := Nat.mul_le_mul_left cLP hpow
          _ = (cLP * 4 ^ eLP) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
      calc
        l_sub2 ≤ 2 * k_lp2 := hl_sub2
        _ ≤ 2 * ((cLP * 4 ^ eLP) * S ^ E_tot) := Nat.mul_le_mul_left 2 hk2
        _ = (2 * (cLP * 4 ^ eLP)) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
    rcases hout_lp2 with ⟨hout2_0, hjoint_feas⟩ | ⟨hout2_1, hcert2⟩
    · -- Call 2 feasible (`tag = 0`): optimal primal-dual pair `(x, y)` with `cᵀ x = bᵀ y`
      have himg_end2 :
          Call.image f2 (retAVI pcOpt2 pcRay2) (Layout.addr pLP Call.width pcCall2) s_end2 =
            m_ret2.atPC pcOpt2 := by
        simp [Call.image, Call.position, s_end2, hout2_0, retAVI, m_ret2]
      rw [himg_end2] at hexec_sub2
      obtain ⟨t_epi2, k_epi2, hk_epi2, e_epi2, hexp_xy, hexp_val⟩ :=
        exportOptimalPairAndValue_correct (hcall_out 0 hP0) hcall_out hmul_out
          m_ret2 hfr_ret2
          (hpart_dot_out (fun j => m_ret2.data (2 * j.val))
            (fun j => hm_ret2_call (2 * j.val)))
      have hexec_epi2 := e_epi2.compile_correct hcode_epiOpt2
      let st_final : State K := ⟨pcHalt1, t_epi2.data, t_epi2.index, some 1⟩
      have hexec_halt1 : Execution prog (fun st => st.memory.AllData P_out)
          (t_epi2.atPC pcHalt1) 1 st_final :=
        Execution.halt_at hhalt1_at e_epi2.safe_end e_epi2.safe_end
      have hexec_all :=
        ((((hexec_pre1.append hexec_sub1).append hexec_mid12).append hexec_sub2).append
          hexec_epi2).append hexec_halt1
      obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
      refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
      · have hk_epi2' : k_epi2 ≤ 520 * S ^ E_tot :=
          (hk_epi2 : k_epi2 ≤ 520 * S ^ 3).trans (mul_pow_le_lpOptStepExp hS1 he3)
        unfold polyBound lpOptStepCoef
        change ((k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 + k_epi2 + 1) ≤
          (2 * cLP + 2 * (cLP * 4 ^ eLP) + resetBoundCoef pLP cLP eLP + 3900) * S ^ E_tot
        have hsum_le :
            (k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 + k_epi2 + 1 ≤
              (2 * cLP) * S ^ E_tot + (2 * (cLP * 4 ^ eLP)) * S ^ E_tot +
                resetBoundCoef pLP cLP eLP * S ^ E_tot + 3900 * S ^ E_tot := by
          linarith only [hk_pre1_bound, hl_sub1_bound, hk_mid12_bound, hl_sub2_bound, hk_epi2',
            hSE_pos]
        refine hsum_le.trans ?_
        linarith
      · rw [hend_tot]
        obtain ⟨hx_feas, hy_nonneg, hdual_eq, hgap_eq⟩ :=
          (lpJoint_feasible_iff A b c (readVector s_end2 0 D_j)).mp hjoint_feas
        refine Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩)
        · have hx_eq : readVector st_final 0 d = unpackJointPrimal (readVector s_end2 0 D_j) := by
            funext j
            change t_epi2.data (0 + j.val) = _
            rw [Nat.zero_add, hexp_xy j.val (by omega)]
            simp [m_ret2, State.memory, readVector, unpackJointPrimal]
          rwa [hx_eq]
        · have hy_eq : readVector st_final d m = unpackJointDual (readVector s_end2 0 D_j) := by
            funext i
            change t_epi2.data (d + i.val) = _
            rw [hexp_xy (d + i.val) (by omega)]
            simp [m_ret2, State.memory, readVector, unpackJointDual]
          rwa [hy_eq]
        · have hy_eq : readVector st_final d m = unpackJointDual (readVector s_end2 0 D_j) := by
            funext i
            change t_epi2.data (d + i.val) = _
            rw [hexp_xy (d + i.val) (by omega)]
            simp [m_ret2, State.memory, readVector, unpackJointDual]
          rwa [hy_eq]
        · change c ⬝ᵥ readVector st_final 0 d = t_epi2.data (d + m)
          rw [hexp_val]
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          change c j * t_epi2.data (0 + j.val) = c j * m_ret2.data (2 * j.val)
          rw [Nat.zero_add, hexp_xy j.val (by omega)]
        · have hx_eq : readVector st_final 0 d = unpackJointPrimal (readVector s_end2 0 D_j) := by
            funext j
            change t_epi2.data (0 + j.val) = _
            rw [Nat.zero_add, hexp_xy j.val (by omega)]
            simp [m_ret2, State.memory, readVector, unpackJointPrimal]
          have hy_eq : readVector st_final d m = unpackJointDual (readVector s_end2 0 D_j) := by
            funext i
            change t_epi2.data (d + i.val) = _
            rw [hexp_xy (d + i.val) (by omega)]
            simp [m_ret2, State.memory, readVector, unpackJointDual]
          change b ⬝ᵥ readVector st_final d m = t_epi2.data (d + m)
          rw [hy_eq, ← hgap_eq, ← hx_eq, hexp_val]
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          change c j * t_epi2.data (0 + j.val) = c j * m_ret2.data (2 * j.val)
          rw [Nat.zero_add, hexp_xy j.val (by omega)]
    · -- Call 2 certificate (`tag = 1`): unbounded! Export `(x₀, (cᵀ w)⁻¹ • w)` and halt with tag `2`
      have himg_end2 :
          Call.image f2 (retAVI pcOpt2 pcRay2) (Layout.addr pLP Call.width pcCall2) s_end2 =
            m_ret2.atPC pcRay2 := by
        simp [Call.image, Call.position, s_end2, hout2_1, retAVI, m_ret2]
      rw [himg_end2] at hexec_sub2
      obtain ⟨hcw_pos, hAv_nonpos, hcv_one⟩ := lpJoint_ray_of_certificate hx0_feas hcert2
      let s_cert := readVector s_end2 0 M_j
      let uPos : Fin d → K := fun j => m_ret2.data (2 * ((m + m) + j.val))
      let uNeg : Fin d → K := fun j => m_ret2.data (2 * (((m + m) + d) + j.val))
      have hw_eq : (fun j : Fin d => uNeg j - uPos j) = lpJointRayDir s_cert := by
        funext j
        dsimp [uNeg, uPos, lpJointRayDir, s_cert, m_ret2]
        simp [State.memory, readVector]
      have hdenom_eq :
          (∑ j : Fin d, c j * (uNeg j - uPos j)) = c ⬝ᵥ lpJointRayDir s_cert := by
        change c ⬝ᵥ (fun j : Fin d => uNeg j - uPos j) = _
        rw [hw_eq]
      have hc_call (j : Fin d) : P_call (c j) := by
        have hst := hfr_ret2.savedTape ((m * d + m) + j.val) (by omega)
        have hval : (start [m, d] (lpOptInput A b c)).data ((m * d + m) + j.val) = c j := by
          change ((lpOptInput A b c)[(m * d + m) + j.val]?).getD 0 = c j
          rw [lpOptInput_getElem?_c A b c j.isLt]; rfl
        rw [← hval, ← hst]
        exact hm_ret2_call _
      obtain ⟨t_epi2, k_epi2, hk_epi2, e_epi2, hexp_x0, hexp_v⟩ :=
        exportBaseAndNormalizedRay_correct (hcall_out 0 hP0) hcall_out m_ret2 hfr_ret2
          hsaved_x0_ret2
          (fun j => hsub_out _ _ (hm_ret2_call _) (hm_ret2_call _))
          (fun j => hmul_sub_out _ _ _ (hc_call j) (hm_ret2_call _) (hm_ret2_call _))
          (hpart_ray_out uPos uNeg (fun j => hm_ret2_call _) (fun j => hm_ret2_call _))
          (by rw [hdenom_eq]; exact hcw_pos.ne')
          (hdiv_ray_out uPos uNeg (fun j => hm_ret2_call _) (fun j => hm_ret2_call _))
      have hexec_epi2 := e_epi2.compile_correct hcode_epiRay2
      let st_final : State K := ⟨pcHalt2, t_epi2.data, t_epi2.index, some 2⟩
      have hexec_halt2 : Execution prog (fun st => st.memory.AllData P_out)
          (t_epi2.atPC pcHalt2) 1 st_final :=
        Execution.halt_at hhalt2_at e_epi2.safe_end e_epi2.safe_end
      have hexec_all :=
        ((((hexec_pre1.append hexec_sub1).append hexec_mid12).append hexec_sub2).append
          hexec_epi2).append hexec_halt2
      obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
      refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
      · have hk_epi2' : k_epi2 ≤ 930 * S ^ E_tot :=
          (hk_epi2 : k_epi2 ≤ 930 * S ^ 3).trans (mul_pow_le_lpOptStepExp hS1 he3)
        unfold polyBound lpOptStepCoef
        change ((k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 + k_epi2 + 1) ≤
          (2 * cLP + 2 * (cLP * 4 ^ eLP) + resetBoundCoef pLP cLP eLP + 3900) * S ^ E_tot
        have hsum_le :
            (k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 + k_epi2 + 1 ≤
              (2 * cLP) * S ^ E_tot + (2 * (cLP * 4 ^ eLP)) * S ^ E_tot +
                resetBoundCoef pLP cLP eLP * S ^ E_tot + 3900 * S ^ E_tot := by
          linarith only [hk_pre1_bound, hl_sub1_bound, hk_mid12_bound, hl_sub2_bound, hk_epi2',
            hSE_pos]
        refine hsum_le.trans ?_
        linarith
      · rw [hend_tot]
        refine Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)
        · have hx_eq : readVector st_final 0 d = x₀ := by
            funext j
            change t_epi2.data (0 + j.val) = x₀ j
            rw [Nat.zero_add, hexp_x0 j.val j.isLt]
          rw [hx_eq]
          exact hx0_feas
        · have hv_eq : readVector st_final d d =
              (c ⬝ᵥ lpJointRayDir s_cert)⁻¹ • lpJointRayDir s_cert := by
            funext j
            change t_epi2.data (d + j.val) = _
            rw [hexp_v j.val j.isLt]
            change (uNeg j - uPos j) / (∑ t : Fin d, c t * (uNeg t - uPos t)) = _
            rw [hdenom_eq]
            have hwj : uNeg j - uPos j = lpJointRayDir s_cert j := congrFun hw_eq j
            rw [hwj, div_eq_inv_mul]
            rfl
          rw [hv_eq]
          exact ⟨hAv_nonpos, hcv_one⟩
  · -- Stage 1 certificate (`tag = 1`): export Farkas certificate `y` and halt with tag `0`
    have himg_end1 :
        Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1) s_end1 =
          m_ret1.atPC pcCert1 := by
      simp [Call.image, Call.position, s_end1, hout1_1, retAVI, m_ret1]
    rw [himg_end1] at hexec_sub1
    have hm_ret1_out : m_ret1.AllData P_out := fun j => hcall_out _ (hm_ret1_call j)
    obtain ⟨t_epi1, k_epi1, hk_epi1, e_epi1, hexp_y⟩ :=
      exportEvenVector_correct (countReg := 11) (outOddReg := 25)
        (by decide) (by decide) m_ret1
        (by rw [hfr_ret1.idxOutOdd]; omega)
        (by rw [hfr_ret1.idxM, hfr_ret1.idxOutOdd]; omega) hm_ret1_out
    rw [hfr_ret1.idxM] at hk_epi1 hexp_y
    have hexec_epi1 := e_epi1.compile_correct hcode_epiCert1
    let st_final : State K := ⟨pcHalt0, t_epi1.data, t_epi1.index, some 0⟩
    have hexec_halt0 : Execution prog (fun st => st.memory.AllData P_out)
        (t_epi1.atPC pcHalt0) 1 st_final :=
      Execution.halt_at hhalt0_at e_epi1.safe_end e_epi1.safe_end
    have hexec_all := ((hexec_pre1.append hexec_sub1).append hexec_epi1).append hexec_halt0
    obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
    refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
    · have hk_epi1' : k_epi1 ≤ 18 * S ^ E_tot := by
        have h1 : k_epi1 ≤ 18 * S ^ 1 := by rw [pow_one]; dsimp [S]; omega
        exact h1.trans (mul_pow_le_lpOptStepExp hS1 he1)
      unfold polyBound lpOptStepCoef
      change (k_init + k_asm1) + l_sub1 + k_epi1 + 1 ≤
        (2 * cLP + 2 * (cLP * 4 ^ eLP) + resetBoundCoef pLP cLP eLP + 3900) * S ^ E_tot
      have hsum_le :
          (k_init + k_asm1) + l_sub1 + k_epi1 + 1 ≤
            (2 * cLP) * S ^ E_tot + 3900 * S ^ E_tot := by
        linarith only [hk_pre1_bound, hl_sub1_bound, hk_epi1', hSE_pos]
      refine hsum_le.trans ?_
      have hnonneg :
          0 ≤ (2 * (cLP * 4 ^ eLP) + resetBoundCoef pLP cLP eLP) * S ^ E_tot :=
        Nat.zero_le _
      linarith
    · rw [hend_tot]
      refine Or.inl ⟨rfl, ?_⟩
      have hy_eq : readVector st_final 0 m = readVector s_end1 0 m := by
        funext k
        change t_epi1.data (0 + k.val) = _
        rw [Nat.zero_add, hexp_y k.val k.isLt]
        simp [m_ret1, State.memory, readVector]
      rwa [hy_eq]

/-- Uniform ordered-field specification for a concrete LP Optimization `Program` `p` with step-bound
parameters `(c, e)`. -/
def OrderedFieldLPOptimizationSolver (p : Program) (c e : Nat) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (cVec : Fin d → K),
        ∃ (k : Nat) (t : Fin (k + 1) → State K),
          Trace p (start [m, d] (lpOptInput A b cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          LPOptimizationOutput A b cVec (t (Fin.last k))

/-- **Uniform Ordered-Field RAM Compiler: LP Feasibility ⇒ LP Optimization (`Corollary 1.2`)**:
Any strongly polynomial uniform ordered-field RAM solver for linear feasibility (`Theorem 1.1`)
compiles via two subroutine calls into a single strongly polynomial uniform ordered-field RAM
program solving Linear Optimization `max {cᵀ x : A x ≤ b}` over every ordered field `K`. -/
theorem compileLPOptimization_orderedField
    (pLP : Program) (cLP eLP : Nat)
    (hpLP : OrderedFieldLPFeasibilitySolver pLP cLP eLP) :
    OrderedFieldLPOptimizationSolver (compileLPOptimization pLP cLP eLP)
      (lpOptStepCoef pLP cLP eLP) (lpOptStepExp eLP) := by
  intro K _ _ _ m d hm hd A b c
  obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ := hpLP K m d hm hd A b
  obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ :=
    hpLP K ((((m + m) + d) + d) + 1) (d + m) (by omega) (by omega)
      (lpJointMatrix A b c) (lpJointRHS b c)
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileLPOptimization_trace (P_call := fun _ => True) (P_out := fun _ => True)
      pLP cLP eLP A b c
      trivial trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial, normalizedLPFeasibilityOutput_to_plain A b hout₁⟩
      ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial,
        normalizedLPFeasibilityOutput_to_plain _ _ hout₂⟩
  exact ⟨k_tot, trace_tot, htr_tot, hk_tot, hout_tot⟩

theorem stronglyPolynomialOrderedFieldLPOptimization_of_feasibility
    (hLP : StronglyPolynomialOrderedFieldLPFeasibility) :
    StronglyPolynomialOrderedFieldLPOptimization := by
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  exact ⟨compileLPOptimization pLP cLP eLP,
    lpOptStepCoef pLP cLP eLP, lpOptStepExp eLP,
    compileLPOptimization_orderedField pLP cLP eLP hpLP⟩

/-- **Uniform Real RAM Compiler: Real LP Feasibility ⇒ Real LP Optimization
(`Corollary 1.2` over `ℝ`)**. -/
theorem stronglyPolynomialRealLPOptimization_of_feasibility
    (hLP : StronglyPolynomialRealLPFeasibility) :
    StronglyPolynomialRealLPOptimization := by
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  refine ⟨compileLPOptimization pLP cLP eLP,
    lpOptStepCoef pLP cLP eLP, lpOptStepExp eLP, ?_⟩
  intro m d hm hd A b c
  obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ := hpLP m d hm hd A b
  obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ :=
    hpLP ((((m + m) + d) + d) + 1) (d + m) (by omega) (by omega)
      (lpJointMatrix A b c) (lpJointRHS b c)
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileLPOptimization_trace (P_call := fun _ => True) (P_out := fun _ => True)
      pLP cLP eLP A b c
      trivial trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial, normalizedLPFeasibilityOutput_to_plain A b hout₁⟩
      ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial,
        normalizedLPFeasibilityOutput_to_plain _ _ hout₂⟩
  exact ⟨k_tot, trace_tot, htr_tot, hk_tot, hout_tot⟩

/-- **Uniform Rational RAM Compiler with Polynomial Intermediate Bit-Size Bounds:
Rational LP Feasibility ⇒ Rational LP Optimization (`Corollary 1.2` over `ℚ`)**. -/
theorem compileLPOptimization_rational
    (pLP : Program) (cLP eLP bCLP bELP : Nat)
    (hpLP : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pLP (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound cLP eLP (m + d) ∧
          (∀ i, scalarBound (polyBound bCLP bELP (totalBits (lpInput A b))) (t i)) ∧
          LPFeasibilityOutput A b (t (Fin.last k))) :
    ∃ (outBC outBE : Nat),
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ),
          ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
            Trace (compileLPOptimization pLP cLP eLP) (start [m, d] (lpOptInput A b c)) k t ∧
            k ≤ polyBound (lpOptStepCoef pLP cLP eLP) (lpOptStepExp eLP) (m + d) ∧
            (∀ i, scalarBound (polyBound outBC outBE (totalBits (lpOptInput A b c))) (t i)) ∧
            LPOptimizationOutput A b c (t (Fin.last k)) := by
  let callBC := bCLP + bCLP * 17 ^ bELP + 4
  let callBE := max (max bELP (bELP * 3)) 1
  let outBC := 120 * (callBC + 1)
  let outBE := callBE + 1
  refine ⟨outBC, outBE, ?_⟩
  intro m d hm hd A b c
  let T := totalBits (lpOptInput A b c)
  let B_call := polyBound callBC callBE T
  let B_sub := 3 + 4 * B_call
  let B_dot := 3 + 2 * ((T + 1) * (B_call + B_sub + 1))
  let B_out := polyBound outBC outBE T
  have hd_le_T : d ≤ T := by
    have h1 : d ≤ (lpOptInput A b c).length := by rw [lpOptInput_length]; omega
    exact h1.trans (entry_count_le_totalBits (lpOptInput A b c))
  have hc_bits (j : Fin d) : ratBits (c j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (lpOptInput_getElem?_c A b c j.isLt))
  have hpow_le (p : Nat) (hp : p ≤ callBE) : (T + 1) ^ p ≤ (T + 1) ^ callBE :=
    Nat.pow_le_pow_right (by omega : 1 ≤ T + 1) hp
  have he_lp1 : bELP ≤ callBE := le_trans (le_max_left _ _) (le_max_left _ 1)
  have he_lp2 : bELP * 3 ≤ callBE := le_trans (le_max_right _ _) (le_max_left _ 1)
  have he_1 : 1 ≤ callBE := le_max_right _ 1
  obtain ⟨k₁, tr₁, htr₁, hk₁, hbits₁, hout₁⟩ := hpLP m d hm hd A b
  obtain ⟨k₂, tr₂, htr₂, hk₂, hbits₂, hout₂⟩ :=
    hpLP ((((m + m) + d) + d) + 1) (d + m) (by omega) (by omega)
      (lpJointMatrix A b c) (lpJointRHS b c)
  have hT3_le : T + 3 ≤ B_call := by
    have h1 : T + 3 ≤ 4 * (T + 1) ^ 1 := by rw [pow_one]; omega
    have h2 : 4 * (T + 1) ^ 1 ≤ 4 * (T + 1) ^ callBE := Nat.mul_le_mul_left 4 (hpow_le 1 he_1)
    have h3 : 4 * (T + 1) ^ callBE ≤ callBC * (T + 1) ^ callBE :=
      Nat.mul_le_mul_right _ (by dsimp [callBC]; omega)
    exact h1.trans (h2.trans h3)
  have hB1_le : polyBound bCLP bELP (totalBits (lpInput A b)) ≤ B_call := by
    have h1 : polyBound bCLP bELP (totalBits (lpInput A b)) ≤ polyBound bCLP bELP T :=
      polyBound_mono (totalBits_initialLP_le_opt A b c)
    have h2 : bCLP * (T + 1) ^ bELP ≤ bCLP * (T + 1) ^ callBE :=
      Nat.mul_le_mul_left bCLP (hpow_le bELP he_lp1)
    have h3 : bCLP * (T + 1) ^ callBE ≤ callBC * (T + 1) ^ callBE :=
      Nat.mul_le_mul_right _ (by dsimp [callBC]; omega)
    exact h1.trans (h2.trans h3)
  have hB2_le :
      polyBound bCLP bELP
        (totalBits (lpInput (lpJointMatrix A b c) (lpJointRHS b c))) ≤ B_call := by
    have h1 := (polyBound_mono (c := bCLP) (e := bELP)
      (totalBits_lpJoint_le hm hd A b c)).trans
      (polyBound_comp_le bCLP bELP 16 3 T)
    have h2 : (bCLP * 17 ^ bELP) * (T + 1) ^ (bELP * 3) ≤
        (bCLP * 17 ^ bELP) * (T + 1) ^ callBE :=
      Nat.mul_le_mul_left _ (hpow_le (bELP * 3) he_lp2)
    have h3 : (bCLP * 17 ^ bELP) * (T + 1) ^ callBE ≤ callBC * (T + 1) ^ callBE :=
      Nat.mul_le_mul_right _ (by dsimp [callBC]; omega)
    exact h1.trans (h2.trans h3)
  have hdiv_envelope : 3 + 2 * B_sub + 4 * B_dot ≤ B_out := by
    have hB1_pow : B_call + 1 ≤ (callBC + 1) * (T + 1) ^ callBE := by
      have hp_pos : 1 ≤ (T + 1) ^ callBE := Nat.one_le_pow callBE (T + 1) (by omega)
      dsimp [B_call, polyBound]
      calc
        callBC * (T + 1) ^ callBE + 1
          ≤ callBC * (T + 1) ^ callBE + 1 * (T + 1) ^ callBE := by omega
        _ = (callBC + 1) * (T + 1) ^ callBE := by ring
    have hlin : 3 + 2 * B_sub + 4 * B_dot ≤ 120 * (T + 1) * (B_call + 1) := by
      dsimp [B_sub, B_dot]
      nlinarith
    calc
      3 + 2 * B_sub + 4 * B_dot
        ≤ 120 * (T + 1) * (B_call + 1) := hlin
      _ ≤ (120 * (T + 1)) * ((callBC + 1) * (T + 1) ^ callBE) :=
          Nat.mul_le_mul_left _ hB1_pow
      _ = outBC * (T + 1) ^ outBE := by
          dsimp [outBC, outBE]
          rw [pow_succ]
          ring
  have hsum_fin_le {j : Nat} {f : Fin j → Nat} {M : Nat} (hf : ∀ t, f t ≤ M) :
      (∑ t : Fin j, f t) ≤ j * M := by
    calc
      (∑ t : Fin j, f t) ≤ ∑ _t : Fin j, M := Finset.sum_le_sum (fun t _ => hf t)
      _ = j * M := by simp
  have hBdot_ge : B_call + B_sub + 1 ≤ (T + 1) * (B_call + B_sub + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
  have hBdot_le_out : B_dot ≤ B_out := by omega
  have hBsub_le_out : B_sub ≤ B_out := by omega
  have hBcall_le_out : B_call ≤ B_out := by dsimp [B_sub] at hBsub_le_out; omega
  have hBmul2_le_out : 1 + 2 * (B_call + B_call) ≤ B_out := by
    dsimp [B_sub] at hdiv_envelope; omega
  have hBmul_sub_le_out : 1 + 2 * (B_call + B_sub) ≤ B_out := by
    dsimp [B_dot] at hBdot_le_out; omega
  exact compileLPOptimization_trace
    (P_call := fun q => ratBits q ≤ B_call)
    (P_out := fun q => ratBits q ≤ B_out)
    pLP cLP eLP A b c
    (by rw [ratBits_zero]; omega)
    (by rw [ratBits_neg_one]; omega)
    (fun x hx => by simpa [ratBits_neg] using hx)
    (start_allData_ratBits (by omega : 3 ≤ B_call) ((Nat.le_add_right T 3).trans hT3_le))
    (fun _ hx => (hx : _ ≤ B_call).trans hBcall_le_out)
    (fun x y hx hy => by
      have hx' : ratBits x ≤ B_call := hx
      have hy' : ratBits y ≤ B_call := hy
      have hsub : ratBits (x - y) ≤ B_sub := (ratBits_sub_le x y).trans (by dsimp [B_sub]; omega)
      exact hsub.trans hBsub_le_out)
    (fun x y hx hy => by
      have hx' : ratBits x ≤ B_call := hx
      have hy' : ratBits y ≤ B_call := hy
      exact (ratBits_mul_le x y).trans (by omega))
    (fun x y z hx hy hz => by
      have hx' : ratBits x ≤ B_call := hx
      have hy' : ratBits y ≤ B_call := hy
      have hz' : ratBits z ≤ B_call := hz
      have hsub : ratBits (y - z) ≤ B_sub :=
        (ratBits_sub_le y z).trans (by dsimp [B_sub]; omega)
      exact (ratBits_mul_le x (y - z)).trans (by omega))
    (fun vec hvec j hj => by
      have hp := ratBits_partial_dot_le Finset.univ
        (fun t : Fin j => c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)
        (fun t : Fin j => vec ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)
      have hterm : ∀ t : Fin j,
          ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
            ratBits (vec ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1 ≤
            B_call + B_sub + 1 := fun t => by
        have h1 : ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤ B_call :=
          (hc_bits _).trans ((Nat.le_add_right T 3).trans hT3_le)
        have h2 : ratBits (vec ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤ B_call := hvec _
        dsimp [B_sub]; omega
      have hs1 : (∑ t : Fin j,
          (ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
            ratBits (vec ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1)) ≤
          (T + 1) * (B_call + B_sub + 1) :=
        (hsum_fin_le hterm).trans (Nat.mul_le_mul_right _ (by omega : j ≤ T + 1))
      have hdot : 3 + 2 * (∑ t : Fin j,
          (ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
            ratBits (vec ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1)) ≤ B_dot := by
        dsimp [B_dot]; omega
      exact hp.trans (hdot.trans hBdot_le_out))
    (fun uPos uNeg huPos huNeg j hj => by
      have hp := ratBits_partial_dot_le Finset.univ
        (fun t : Fin j => c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)
        (fun t : Fin j =>
          uNeg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ -
            uPos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)
      have hterm : ∀ t : Fin j,
          ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
            ratBits (uNeg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ -
              uPos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1 ≤
            B_call + B_sub + 1 := fun t => by
        have h1 : ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤ B_call :=
          (hc_bits _).trans ((Nat.le_add_right T 3).trans hT3_le)
        have hNeg : ratBits (uNeg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤ B_call := huNeg _
        have hPos : ratBits (uPos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤ B_call := huPos _
        have h2 : ratBits (uNeg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ -
            uPos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤ B_sub :=
          (ratBits_sub_le _ _).trans (by dsimp [B_sub]; omega)
        omega
      have hs1 : (∑ t : Fin j,
          (ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
            ratBits (uNeg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ -
              uPos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1)) ≤
          (T + 1) * (B_call + B_sub + 1) :=
        (hsum_fin_le hterm).trans (Nat.mul_le_mul_right _ (by omega : j ≤ T + 1))
      have hdot : 3 + 2 * (∑ t : Fin j,
          (ratBits (c ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
            ratBits (uNeg ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ -
              uPos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1)) ≤ B_dot := by
        dsimp [B_dot]; omega
      exact hp.trans (hdot.trans hBdot_le_out))
    (fun uPos uNeg huPos huNeg j => by
      have hNeg_j : ratBits (uNeg j) ≤ B_call := huNeg j
      have hPos_j : ratBits (uPos j) ≤ B_call := huPos j
      have hnum : ratBits (uNeg j - uPos j) ≤ B_sub :=
        (ratBits_sub_le _ _).trans (by dsimp [B_sub]; omega)
      have hp := ratBits_partial_dot_le Finset.univ c (fun t : Fin d => uNeg t - uPos t)
      have hterm : ∀ t : Fin d,
          ratBits (c t) + ratBits (uNeg t - uPos t) + 1 ≤ B_call + B_sub + 1 := fun t => by
        have h1 : ratBits (c t) ≤ B_call :=
          (hc_bits t).trans ((Nat.le_add_right T 3).trans hT3_le)
        have hNeg : ratBits (uNeg t) ≤ B_call := huNeg t
        have hPos : ratBits (uPos t) ≤ B_call := huPos t
        have h2 : ratBits (uNeg t - uPos t) ≤ B_sub :=
          (ratBits_sub_le _ _).trans (by dsimp [B_sub]; omega)
        omega
      have hs1 : (∑ t : Fin d,
          (ratBits (c t) + ratBits (uNeg t - uPos t) + 1)) ≤
          (T + 1) * (B_call + B_sub + 1) :=
        (hsum_fin_le hterm).trans (Nat.mul_le_mul_right _ (by omega : d ≤ T + 1))
      have hden : ratBits (∑ t : Fin d, c t * (uNeg t - uPos t)) ≤ B_dot :=
        hp.trans (by dsimp [B_dot]; omega)
      exact (ratBits_div_le _ _).trans (by omega))
    ⟨k₁, tr₁, htr₁, hk₁, fun i j => (hbits₁ i j).trans hB1_le, hout₁⟩
    ⟨k₂, tr₂, htr₂, hk₂, fun i j => (hbits₂ i j).trans hB2_le, hout₂⟩

theorem stronglyPolynomialRationalLPOptimization_of_feasibility
    (hLP : StronglyPolynomialRationalLPFeasibility) :
    StronglyPolynomialRationalLPOptimization := by
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpLP⟩ := hLP
  obtain ⟨outBC, outBE, hout⟩ := compileLPOptimization_rational pLP cLP eLP bCLP bELP hpLP
  exact ⟨compileLPOptimization pLP cLP eLP,
    lpOptStepCoef pLP cLP eLP, lpOptStepExp eLP, outBC, outBE, hout⟩

end LPOptimizationCompiler

end TruthMines.StronglyPolynomialConvexOptimization
