-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- lean/OAI/Optimization/LinearProgramming/{Elimination/Basic,Elimination/Solve,
-- Geometry/MinimalSupport,Recovery/Restart,Recovery/Witness,Recovery/Presentation,
-- Recovery/Kernel,Recovery/Matrix,Recovery/Slack,Recovery/LP}.lean)
-- under the Apache License 2.0 (see TruthMines/Core/LICENSE-APACHE and TruthMines/Core/NOTICE).

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Core.Optimization.FarkasAndSlackDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Ordered-Field Division-Free Determinant Elimination, Minimal-Support Circuits, and Witness Recovery

Provides the domain-general ordered-field linear algebra, circuit-line support reduction,
restart-resilient persistent-service composition, and search-to-witness recovery engine over
arbitrary ordered fields `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):

1. **Division-Free Bird Determinant, Gram Column-Basis Scan, and Cramer Rectangular Solver
   (`TruthMines.Core.Optimization.Elimination`)**:
   Tabulated Bird determinant recurrence (`determinant`, `determinant_eq`), ordered-field Gram
   kernel equivalence (`gram_det_ne_zero`), single-pass independent column-basis extraction
   (`columnBasis`, `columnBasis_spec`, `columnBasis_length`), and exact rectangular linear system
   solving via normal equations and Cramer's rule (`solve`, `solve_sound`, `solve_complete`,
   `solve_none_iff`).
2. **Minimal-Support Witness Circuits and Coordinate-Deletion Support Isolation
   (`TruthMines.Core.Optimization.CircuitRecovery`)**:
   Reduction of any nonnegative subspace witness positive at an anchor coordinate `i` to a
   `finrank = 1` circuit line (`supportSlice`, `exists_witness_support_line`,
   `exists_witness_supportSlice_finrank_one`, `rank_vanishing_columns_add_one`), together with
   `(n - 1)`-query greedy coordinate deletion (`deleteCoordinates`, `deleteCoordinates_spec`,
   `witness_line_in_pred_queries`).
3. **Restart-Resilient Learner-Service Composition (`Move`, `Reply`, `ServicePath`, `LearnerRun`,
   `runEpoch_spec`, `restart_recovery`, `combined_step_bound`)**:
   Composes any bounded adaptive sign-learner with a stateful online service that may declare
   boundedly many restarts, bounding total requests by `(restarts + 1) * h`.
4. **Complementary Subspace Presentations and `m + 1`-Query LP Oracle-to-Witness Reduction
   (`Presentation`, `complementary_basis_spec`, `recoverWitness_spec`, `recoverColumns_spec`,
   `solveLP`, `solveLP_spec`, `solveLP_service_bound`)**:
   Recovers from `(m + 1)` marked-subspace feasibility decisions either an exact primal solution
   `A x ≤ b` or a normalized `(rank A + 1)`-sparse Farkas dual certificate.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Optimization

/-! ## Section 1: Division-Free Bird Determinant, Gram Basis Scan, and Rectangular Linear Solver -/

namespace Elimination

open Matrix Module Submodule
open scoped Matrix BigOperators

section Determinant

variable {K : Type*} {r : Nat}

/-- Materialize all entries before the next determinant stage reuses them. -/
def tabulate [Zero K] (A : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  Matrix.ofArray (Array.ofFn fun j : Fin (r * r) => A j.divNat j.modNat) (by simp)

@[simp] theorem tabulate_eq [Zero K] (A : Matrix (Fin r) (Fin r) K) : tabulate A = A :=
  Matrix.ofArray_ofFn A

def cacheEntries [Zero K] (n : Nat) (f : Nat → Nat → K) : Nat → Nat → K :=
  let t := tabulate (Matrix.of fun i j : Fin n => f i.val j.val)
  fun i j => if hi : i < n then if hj : j < n then t ⟨i, hi⟩ ⟨j, hj⟩ else f i j else f i j

theorem cacheEntries_eq [Zero K] (n : Nat) (f : Nat → Nat → K) : cacheEntries n f = f := by
  funext i j
  simp [cacheEntries]

/-- Division-free Bird determinant recurrence with a materialized table at each stage. -/
def determinant [CommRing K] : {r : Nat} → Matrix (Fin r) (Fin r) K → K
  | 0, _ => 1
  | k + 1, A =>
    let n := k + 1
    let a := Array.ofFn fun x : Fin (n * n) => A x.divNat x.modNat
    (-1 : K) ^ k * ((fun f => cacheEntries n (BirdDet.stepEntry n a f))^[k] (BirdDet.get n a)) 0 0

@[simp] theorem determinant_eq [CommRing K] (A : Matrix (Fin r) (Fin r) K) :
    determinant A = A.det := by
  cases r with
  | zero => simp [determinant]
  | succ k =>
    let a := Array.ofFn fun x : Fin ((k + 1) * (k + 1)) => A x.divNat x.modNat
    have ha : a.size = (k + 1) * (k + 1) := by simp [a]
    have heq := BirdDet.det_eq_birdDet a ha
    rw [show Matrix.ofArray a ha = A from Matrix.ofArray_ofFn A] at heq
    simpa only [determinant, cacheEntries_eq, BirdDet.birdDet_succ, a] using heq.symm

/-- Materialize a vector once before its coordinates are reused. -/
def tabulateVec {d : Nat} (w : Fin d → K) : Fin d → K :=
  let a := Vector.ofFn w
  fun i => a[i]

@[simp] theorem tabulateVec_eq {d : Nat} (w : Fin d → K) : tabulateVec w = w := by
  funext i
  simp [tabulateVec]

end Determinant

section OrderedFieldElimination

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d r : Nat}

/-- Over an ordered field, a rectangular matrix has independent columns iff its Gram matrix is
nonsingular. -/
theorem gram_det_ne_zero (B : Matrix (Fin m) (Fin r) K) :
    determinant (Bᵀ * B) ≠ 0 ↔ LinearIndependent K B.col := by
  rw [determinant_eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.mulVec_injective_iff]
  change Function.Injective (Bᵀ * B).mulVecLin ↔ Function.Injective B.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]

/-- Columns selected in list order. -/
def columns (A : Matrix (Fin m) (Fin d) K) (s : List (Fin d)) : Matrix (Fin m) (Fin s.length) K :=
  A.submatrix id s.get

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem columns_cons (A : Matrix (Fin m) (Fin d) K) (j : Fin d) (s : List (Fin d)) :
    (columns A (j :: s)).col = Fin.cons (A.col j) (columns A s).col := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Selected column indices and intermediate determinant orders during a Gram basis scan. -/
structure Selection (d : Nat) where
  indices : List (Fin d)
  dimensions : List Nat

/-- Single-pass independent-column selection via Gram determinant tests. -/
def scan (A : Matrix (Fin m) (Fin d) K) : List (Fin d) → Selection d
  | [] => ⟨[], []⟩
  | j :: js =>
    let prev := scan A js
    let cand := j :: prev.indices
    let B := columns A cand
    let idx := if determinant (Bᵀ * B) = 0 then prev.indices else cand
    ⟨idx, cand.length :: prev.dimensions⟩

private theorem scan_independent_span (A : Matrix (Fin m) (Fin d) K) (js : List (Fin d)) :
    LinearIndependent K (columns A (scan A js).indices).col ∧
    span K (Set.range (columns A (scan A js).indices).col) = span K (Set.range (columns A js).col) := by
  induction js with
  | nil =>
    change LinearIndependent K (columns A []).col ∧ _
    let : IsEmpty (Fin (([] : List (Fin d)).length)) := ⟨fun i => Fin.elim0 i⟩
    exact ⟨linearIndependent_empty_type, rfl⟩
  | cons j js ih =>
    let s := (scan A js).indices
    let B := columns A (j :: s)
    have hind : LinearIndependent K (columns A s).col := ih.1
    have hspan : span K (Set.range (columns A s).col) = span K (Set.range (columns A js).col) := ih.2
    by_cases h : determinant (Bᵀ * B) = 0
    · have hmem : A.col j ∈ span K (Set.range (columns A s).col) := by
        by_contra hmem
        apply (gram_det_ne_zero B).2 _ h
        rw [show B = columns A (j :: s) from rfl, columns_cons, linearIndependent_finCons]
        exact ⟨hind, hmem⟩
      have eqs : (scan A (j :: js)).indices = s := ite_eq_left h
      rw [eqs, columns_cons, Fin.range_cons, span_insert_eq_span (hspan ▸ hmem)]
      exact ⟨hind, hspan⟩
    · have hli := (gram_det_ne_zero B).1 h
      have eqs : (scan A (j :: js)).indices = j :: s := ite_eq_right h
      refine ⟨eqs ▸ hli, ?_⟩
      rw [eqs, columns_cons, columns_cons, Fin.range_cons, Fin.range_cons,
        span_insert, span_insert, hspan]

omit [IsStrictOrderedRing K] in
/-- The recorded determinant dimensions are bounded by the number of scanned columns. -/
theorem scan_cost (A : Matrix (Fin m) (Fin d) K) (js : List (Fin d)) :
    (scan A js).indices.length ≤ js.length ∧ (scan A js).dimensions.length = js.length ∧
      ∀ k ∈ (scan A js).dimensions, k ≤ js.length := by
  induction js with
  | nil => simp [scan]
  | cons j js ih =>
    simp only [scan, List.length_cons, List.mem_cons]
    refine ⟨?_, by omega, fun k hk => ?_⟩
    · split
      · exact ih.1.trans (Nat.le_succ _)
      · simpa using ih.1
    · rcases hk with rfl | hk
      · omega
      · exact (ih.2.2 k hk).trans (Nat.le_succ _)

/-- Column-basis indices of `A` selected by scanning `0 .. d - 1`. -/
def columnBasis (A : Matrix (Fin m) (Fin d) K) : List (Fin d) :=
  (scan A (List.finRange d)).indices

/-- `columnBasis A` extracts linearly independent columns spanning the full column space of `A`. -/
theorem columnBasis_spec (A : Matrix (Fin m) (Fin d) K) :
    LinearIndependent K (columns A (columnBasis A)).col ∧
    span K (Set.range (columns A (columnBasis A)).col) = span K (Set.range A.col) := by
  obtain ⟨hi, hs⟩ := scan_independent_span A (List.finRange d)
  refine ⟨hi, hs.trans ?_⟩
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_finRange i)
    exact ⟨j, congrArg A.col hj⟩

/-- The number of columns in `columnBasis A` equals `A.rank`. -/
theorem columnBasis_length (A : Matrix (Fin m) (Fin d) K) : (columnBasis A).length = A.rank := by
  obtain ⟨hi, hs⟩ := columnBasis_spec A
  rw [A.rank_eq_finrank_span_cols, ← hs]
  simpa using (finrank_span_eq_card hi).symm

/-- Cramer's rule solver on an `r × r` square system, guarded against zero determinant. -/
def solveSquare (A : Matrix (Fin r) (Fin r) K) (b : Fin r → K) : Option (Fin r → K) :=
  let a := determinant A
  if a = 0 then none else
    some (tabulateVec fun i => determinant (A.updateCol i b) / a)

omit [IsStrictOrderedRing K] in
theorem solveSquare_formula (A : Matrix (Fin r) (Fin r) K) (b : Fin r → K) (h : A.det ≠ 0) :
    solveSquare A b = some (A.det⁻¹ • A.cramer b) := by
  simp only [solveSquare, determinant_eq, ite_eq_right h, tabulateVec_eq, Option.some.injEq]
  funext i
  simp [cramer_apply, div_eq_mul_inv, mul_comm]

omit [IsStrictOrderedRing K] in
theorem solveSquare_correct (A : Matrix (Fin r) (Fin r) K) (b x : Fin r → K)
    (h : solveSquare A b = some x) : A *ᵥ x = b := by
  by_cases hn : A.det = 0
  · simp [solveSquare, hn] at h
  · rw [solveSquare_formula A b hn, Option.some.injEq] at h
    rw [← h, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hn, one_smul]

omit [IsStrictOrderedRing K] in
theorem solveSquare_mulVec (A : Matrix (Fin r) (Fin r) K) (c : Fin r → K) (h : A.det ≠ 0) :
    solveSquare A (A *ᵥ c) = some c := by
  have heq := solveSquare_formula A (A *ᵥ c) h
  have hsol := solveSquare_correct A _ _ heq
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))
  rw [heq, hinj hsol]

/-- Scatter coefficients on selected basis columns back to `Fin d → K`. -/
def scatter (s : List (Fin d)) (w : Fin s.length → K) : Fin d → K :=
  tabulateVec fun j => ∑ k, if s.get k = j then w k else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mulVec_scatter (A : Matrix (Fin m) (Fin d) K) (s : List (Fin d)) (w : Fin s.length → K) :
    A *ᵥ scatter s w = columns A s *ᵥ w := by
  ext i
  simp only [scatter, tabulateVec_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_ite, columns]

/-- Exact rectangular linear system solver over an ordered field `K`. -/
def solve (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : Option (Fin d → K) :=
  let s := columnBasis A
  let B := columns A s
  let G := tabulate (Bᵀ * B)
  let rhs := tabulateVec (Bᵀ *ᵥ b)
  match solveSquare G rhs with
  | none => none
  | some c =>
    let x := scatter s c
    if A *ᵥ x = b then some x else none

omit [IsStrictOrderedRing K] in
theorem solve_sound (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (z : Fin d → K)
    (h : solve A b = some z) : A *ᵥ z = b := by
  simp only [solve, tabulate_eq, tabulateVec_eq] at h
  split at h
  · contradiction
  · split at h <;> simp_all

theorem solve_complete (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (hx : ∃ x, A *ᵥ x = b) : ∃ x, solve A b = some x := by
  let s := columnBasis A
  let B := columns A s
  obtain ⟨hi, hs⟩ := columnBasis_spec A
  have hB : b ∈ LinearMap.range B.mulVecLin := by
    rw [Matrix.range_mulVecLin, show span K (Set.range B.col) = span K (Set.range A.col) from hs,
      ← Matrix.range_mulVecLin]
    exact hx
  obtain ⟨c, hBc⟩ := hB
  change B *ᵥ c = b at hBc
  have hdet : (Bᵀ * B).det ≠ 0 := by simpa using (gram_det_ne_zero B).2 hi
  have hG : solveSquare (Bᵀ * B) (Bᵀ *ᵥ b) = some c := by
    rw [← hBc, Matrix.mulVec_mulVec]
    exact solveSquare_mulVec _ _ hdet
  refine ⟨scatter s c, ?_⟩
  change (match solveSquare (tabulate (Bᵀ * B)) (tabulateVec (Bᵀ *ᵥ b)) with
    | none => none
    | some t => if A *ᵥ scatter s t = b then some (scatter s t) else none) = _
  simp only [tabulate_eq, tabulateVec_eq, hG, mulVec_scatter]
  exact ite_eq_left hBc

theorem solve_none_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    solve A b = none ↔ ¬ ∃ x, A *ᵥ x = b := by
  constructor
  · intro h hx
    obtain ⟨x, hx⟩ := solve_complete A b hx
    simp [h] at hx
  · intro h
    cases hs : solve A b with
    | none => rfl
    | some x => exact (h ⟨x, solve_sound A b x hs⟩).elim

end OrderedFieldElimination

end Elimination

/-! ## Section 2: Minimal-Support Circuit Lines and Coordinate-Deletion Isolation -/

namespace CircuitRecovery

open Matrix Module Submodule
open scoped Matrix BigOperators

section MinimalSupport

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- Submodule of vectors in `W` vanishing outside the support of `x`. -/
def supportSlice (W : Submodule K (ι → K)) (x : ι → K) : Submodule K (ι → K) where
  carrier := {v | v ∈ W ∧ ∀ j, x j = 0 → v j = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun ⟨hv, hvz⟩ ⟨hw, hwz⟩ =>
    ⟨W.add_mem hv hw, fun j hj => by simp [hvz j hj, hwz j hj]⟩
  smul_mem' a v hv :=
    ⟨W.smul_mem a hv.1, fun j hj => by simp [hv.2 j hj]⟩

private theorem support_descent (W : Submodule K (ι → K)) (i : ι) {x v : ι → K}
    (hxW : x ∈ W) (hx : 0 ≤ x) (hvW : v ∈ W) (hvi : v i = 0)
    (hsupp : ∀ j, x j = 0 → v j = 0) (hpos : ∃ j, 0 < v j) :
    ∃ y ∈ W, 0 ≤ y ∧ y i = x i ∧ (∀ j, x j = 0 → y j = 0) ∧
      (Finset.univ.filter (fun j => y j ≠ 0)).card <
        (Finset.univ.filter (fun j => x j ≠ 0)).card := by
  classical
  let p := Finset.univ.filter (fun j => 0 < v j)
  have hp : p.Nonempty := by simpa [p, Finset.Nonempty] using hpos
  obtain ⟨k, hkp, hmin⟩ := p.exists_min_image (fun j => x j / v j) hp
  have hk : 0 < v k := (Finset.mem_filter.mp hkp).2
  let t := x k / v k
  have ht : 0 ≤ t := div_nonneg (hx k) hk.le
  let y := x - t • v
  have hyW : y ∈ W := W.sub_mem hxW (W.smul_mem t hvW)
  have hy : 0 ≤ y := by
    intro j
    change 0 ≤ x j - t * v j
    apply sub_nonneg.mpr
    by_cases hj : 0 < v j
    · exact (le_div_iff₀ hj).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hj)).trans (hx j)
  have hyi : y i = x i := by simp [y, hvi]
  have hyz (j : ι) (hj : x j = 0) : y j = 0 := by simp [y, hj, hsupp j hj]
  have hyk : y k = 0 := by simp [y, t, hk.ne']
  have hxk : x k ≠ 0 := fun h => hk.ne' (hsupp k h)
  refine ⟨y, hyW, hy, hyi, hyz, Finset.card_lt_card ?_⟩
  apply Finset.ssubset_iff_of_subset ?_ |>.mpr
  · exact ⟨k, by simp [hxk], by simp [hyk]⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun h => hj (hyz j h)

/-- Every nonnegative witness in `W` positive at `i` reduces to a witness `c` whose support
intersects `W` in a single line `K ∙ c`. -/
theorem exists_witness_support_line (W : Submodule K (ι → K)) (i : ι) {x : ι → K}
    (hxW : x ∈ W) (hx : 0 ≤ x) (hxi : 0 < x i) :
    ∃ c ∈ W, 0 ≤ c ∧ c i = x i ∧ (∀ j, x j = 0 → c j = 0) ∧
      ∀ v ∈ W, (∀ j, c j = 0 → v j = 0) → v = (v i / c i) • c := by
  classical
  let size (v : ι → K) := (Finset.univ.filter (fun j => v j ≠ 0)).card
  let Qualified (n : Nat) := ∃ c ∈ W, 0 ≤ c ∧ c i = x i ∧
    (∀ j, x j = 0 → c j = 0) ∧ size c = n
  have hex : ∃ n, Qualified n := ⟨size x, x, hxW, hx, rfl, fun _ hj => hj, rfl⟩
  obtain ⟨c, hcW, hc, hci, hxc, hsize⟩ := Nat.find_spec hex
  have hci0 : c i ≠ 0 := by rw [hci]; exact hxi.ne'
  refine ⟨c, hcW, hc, hci, hxc, ?_⟩
  intro v hvW hcv
  let w := v - (v i / c i) • c
  have hwW : w ∈ W := W.sub_mem hvW (W.smul_mem _ hcW)
  have hwi : w i = 0 := by simp [w, hci0]
  have hwz (j : ι) (hj : c j = 0) : w j = 0 := by simp [w, hj, hcv j hj]
  have hno (d : ι → K) (hd : d ∈ W) (hdi : d i = 0)
      (hdz : ∀ j, c j = 0 → d j = 0) : ¬ ∃ j, 0 < d j := by
    intro hp
    obtain ⟨y, hyW, hy, hyi, hyz, hs⟩ := support_descent W i hcW hc hd hdi hdz hp
    have hqual : Qualified (size y) :=
      ⟨y, hyW, hy, hyi.trans hci, fun j hj => hyz j (hxc j hj), rfl⟩
    have hle := Nat.find_min' hex hqual
    change size y < size c at hs
    exact (not_lt_of_ge hle) (hsize ▸ hs)
  have hw : w = 0 := by
    funext j
    apply le_antisymm
    · exact le_of_not_gt fun hj => hno w hwW hwi hwz ⟨j, hj⟩
    · apply le_of_not_gt
      intro hj
      apply hno (-w) (W.neg_mem hwW) (by simp [hwi]) (fun k hk => by simp [hwz k hk])
      exact ⟨j, by simpa using hj⟩
  exact sub_eq_zero.mp hw

/-- The support-restricted subspace `supportSlice W c` of the reduced witness has dimension `1`. -/
theorem exists_witness_supportSlice_finrank_one (W : Submodule K (ι → K)) (i : ι) {x : ι → K}
    (hxW : x ∈ W) (hx : 0 ≤ x) (hxi : 0 < x i) :
    ∃ c ∈ W, 0 ≤ c ∧ c i = x i ∧ (∀ j, x j = 0 → c j = 0) ∧
      Module.finrank K (supportSlice W c) = 1 := by
  obtain ⟨c, hcW, hc, hci, hxc, hline⟩ := exists_witness_support_line W i hxW hx hxi
  refine ⟨c, hcW, hc, hci, hxc, ?_⟩
  have heq : supportSlice W c = K ∙ c := by
    apply le_antisymm
    · intro v hv
      exact Submodule.mem_span_singleton.mpr ⟨v i / c i, (hline v hv.1 hv.2).symm⟩
    · apply Submodule.span_le.mpr
      rintro v (rfl : v = c)
      exact ⟨hcW, fun _ hj => hj⟩
  rw [heq]
  apply finrank_span_singleton
  intro heq0
  have : c i = 0 := congrFun heq0 i
  exact hxi.ne' (hci.symm.trans this)

end MinimalSupport

section SupportRankNullity

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]

/-- Rank-nullity for the projection of a row space onto the vanishing coordinates of `x`. -/
theorem rank_vanishing_columns_add_finrank {κ : Type*} [Fintype κ]
    (D : Matrix κ ι K) (x : ι → K) :
    (D.submatrix id (Subtype.val : {j // x j = 0} → ι)).rank +
      Module.finrank K (supportSlice (Submodule.span K (Set.range D.row)) x) = D.rank := by
  classical
  let W := LinearMap.range D.vecMulLinear
  let M := D.submatrix id (Subtype.val : {j // x j = 0} → ι)
  let T := (LinearMap.funLeft K K (Subtype.val : {j // x j = 0} → ι)).domRestrict W
  have hr : LinearMap.range T = LinearMap.range M.vecMulLinear := by
    ext q
    constructor
    · rintro ⟨⟨v, t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨D.vecMulLinear t, t, rfl⟩, rfl⟩
  have hs : (LinearMap.ker T).map W.subtype = supportSlice W x := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, fun j hj => congrFun (LinearMap.mem_ker.mp ha) ⟨j, hj⟩⟩
    · rintro ⟨hv, hz⟩
      exact ⟨⟨v, hv⟩, LinearMap.mem_ker.mpr (funext fun j => hz j.1 j.2), rfl⟩
  have hk := (Submodule.equivMapOfInjective W.subtype W.subtype_injective
    (LinearMap.ker T)).finrank_eq
  rw [hs] at hk
  have hd := T.finrank_range_add_finrank_ker
  rw [hr, hk] at hd
  change M.rank + _ = D.rank
  rw [M.rank_eq_finrank_span_row, D.rank_eq_finrank_span_row, ← range_vecMulLinear D,
    ← range_vecMulLinear M]
  exact hd

/-- For linearly independent rows `D`, a 1-dimensional circuit witness leaves `#rows - 1`
independent columns among its zero coordinates. -/
theorem rank_vanishing_columns_add_one {κ : Type*} [Fintype κ] {D : Matrix κ ι K}
    (hD : LinearIndependent K D.row) {c : ι → K}
    (hc : Module.finrank K (supportSlice (Submodule.span K (Set.range D.row)) c) = 1) :
    (D.submatrix id (Subtype.val : {j // c j = 0} → ι)).rank + 1 = Fintype.card κ := by
  simpa only [hc, hD.rank_matrix] using rank_vanishing_columns_add_finrank D c

end SupportRankNullity

section CoordinateDeletion

variable {ι : Type*} [DecidableEq ι]

/-- Greedy coordinate deletion recording every oracle query in order. -/
def deleteCoordinates (oracle : Finset ι → Bool) : List ι → Finset ι → Finset ι × List (Finset ι)
  | [], s => (s, [])
  | j :: js, s =>
    let q := s.erase j
    let result := deleteCoordinates oracle js (if oracle q then q else s)
    (result.1, q :: result.2)

/-- Every surviving tested coordinate is necessary, with exactly one query per list entry. -/
theorem deleteCoordinates_spec {P : Finset ι → Prop}
    (hmono : ∀ {s t}, s ⊆ t → P s → P t) {oracle : Finset ι → Bool}
    (horacle : ∀ s, oracle s = true ↔ P s) (order : List ι) {s : Finset ι} (hs : P s) :
    (deleteCoordinates oracle order s).1 ⊆ s ∧ P (deleteCoordinates oracle order s).1 ∧
    (∀ j ∈ order, j ∈ (deleteCoordinates oracle order s).1 →
      ¬ P ((deleteCoordinates oracle order s).1.erase j)) ∧
    (deleteCoordinates oracle order s).2.length = order.length := by
  induction order generalizing s with
  | nil => simp [deleteCoordinates, hs]
  | cons j js ih =>
    let t := if oracle (s.erase j) then s.erase j else s
    have hts : t ⊆ s := by
      dsimp [t]
      split
      · exact Finset.erase_subset _ _
      · exact fun _ h => h
    have ht : P t := by
      dsimp [t]
      split
      · rename_i h
        exact (horacle _).mp h
      · exact hs
    have hj : j ∈ t → ¬ P (t.erase j) := by
      dsimp [t]; split <;> rename_i h
      · simp
      · exact fun _ hp => h ((horacle _).mpr hp)
    obtain ⟨hout, hpout, hmin, hlen⟩ := ih ht
    simp only [deleteCoordinates, List.length_cons]
    refine ⟨hout.trans hts, hpout, ?_, congrArg Nat.succ hlen⟩
    intro k hk hkout
    rcases List.mem_cons.mp hk with rfl | htail
    · intro hp
      exact hj (hout hkout) (hmono (Finset.erase_subset_erase _ hout) hp)
    · exact hmin k htail hkout

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

omit [DecidableEq ι] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- Coordinate sets supporting a nonnegative witness in `W` positive at `i`. -/
def witnessSupports (W : Submodule K (ι → K)) (i : ι) : Set (Finset ι) :=
  {s | ∃ v ∈ W, 0 ≤ v ∧ 0 < v i ∧ ∀ j, j ∉ s → v j = 0}

/-- Greedy deletion over all coordinates other than `i` isolates a 1-dimensional circuit support. -/
theorem deleteCoordinates_witness_line (W : Submodule K (ι → K)) (i : ι)
    (oracle : Finset ι → Bool) (horacle : ∀ s, oracle s = true ↔ s ∈ witnessSupports W i)
    (order : List ι) (hcovers : ∀ j, j ≠ i → j ∈ order) (hs : Finset.univ ∈ witnessSupports W i) :
    (deleteCoordinates oracle order Finset.univ).2.length = order.length ∧
    ∃ c ∈ W, 0 ≤ c ∧ 0 < c i ∧
      (∀ j, c j ≠ 0 ↔ j ∈ (deleteCoordinates oracle order Finset.univ).1) ∧
      Module.finrank K (supportSlice W c) = 1 := by
  have hmono {s t : Finset ι} (hsub : s ⊆ t) (h : s ∈ witnessSupports W i) :
      t ∈ witnessSupports W i := by
    obtain ⟨v, hvW, hv, hvi, hvz⟩ := h
    exact ⟨v, hvW, hv, hvi, fun j hj => hvz j (fun hjs => hj (hsub hjs))⟩
  obtain ⟨_, hout, hnecess, hlen⟩ := deleteCoordinates_spec hmono horacle order hs
  obtain ⟨v, hvW, hv, hvi, hvout⟩ := hout
  obtain ⟨c, hcW, hc, hci, hcsupp, hdim⟩ := exists_witness_supportSlice_finrank_one W i hvW hv hvi
  have hpositive : 0 < c i := hci ▸ hvi
  have hzero j (hj : j ∉ (deleteCoordinates oracle order Finset.univ).1) : c j = 0 :=
    hcsupp j (hvout j hj)
  refine ⟨hlen, c, hcW, hc, hpositive, ?_, hdim⟩
  intro j
  constructor
  · exact fun h => not_not.mp fun hj => h (hzero j hj)
  · intro hj hz
    have hji : j ≠ i := by rintro rfl; exact hpositive.ne' hz
    apply hnecess j (hcovers j hji) hj
    refine ⟨c, hcW, hc, hpositive, ?_⟩
    intro k hk
    by_cases heq : k = j
    · simpa [heq] using hz
    · exact hzero k fun hkout => hk (Finset.mem_erase.mpr ⟨heq, hkout⟩)

/-- Testing each non-anchor coordinate once (`n - 1` queries) isolates a 1-dimensional circuit line. -/
theorem witness_line_in_pred_queries {n : Nat} (W : Submodule K (Fin n → K)) (i : Fin n)
    (oracle : Finset (Fin n) → Bool)
    (horacle : ∀ s, oracle s = true ↔ s ∈ witnessSupports W i)
    (hs : Finset.univ ∈ witnessSupports W i) :
    let result := deleteCoordinates oracle ((List.finRange n).erase i) Finset.univ
    result.2.length + 1 = n ∧ ∃ c ∈ W, 0 ≤ c ∧ 0 < c i ∧
      (∀ j, c j ≠ 0 ↔ j ∈ result.1) ∧ Module.finrank K (supportSlice W c) = 1 := by
  obtain ⟨hlen, hline⟩ := deleteCoordinates_witness_line W i oracle horacle
    ((List.finRange n).erase i) (fun j hji => (List.mem_erase_of_ne hji).mpr (List.mem_finRange j)) hs
  exact ⟨by rw [hlen]; simpa using List.length_erase_add_one (List.mem_finRange i), hline⟩

end CoordinateDeletion

/-! ## Section 3: Restart-Resilient Learner-Service Composition -/

section RestartComposition

variable {P Q S O W : Type*}

/-- One step of an adaptive sign-recovery learner. -/
inductive Move (P Q O : Type*) where
  | done (value : O)
  | work (next : P)
  | query (q : Q) (negative positive : P)

/-- Response of a persistent online label/calibration service (answer bit or restart). -/
inductive Reply (S : Type*) where
  | answer (value : Bool) (state : S)
  | restart (state : S)

abbrev Event (Q : Type*) := Q × Option Bool

/-- Reachability along a persistent service execution log. -/
inductive ServicePath (serve : S → Q → Reply S) : S → List (Event Q) → S → Prop where
  | nil (s) : ServicePath serve s [] s
  | answer {s s' t q b log} : serve s q = .answer b s' → ServicePath serve s' log t →
      ServicePath serve s ((q, some b) :: log) t
  | restart {s s' t q log} : serve s q = .restart s' → ServicePath serve s' log t →
      ServicePath serve s ((q, none) :: log) t

theorem ServicePath.append {serve : S → Q → Reply S} {s t u : S} {log more : List (Event Q)}
    (a : ServicePath serve s log t) (b : ServicePath serve t more u) :
    ServicePath serve s (log ++ more) u := by
  induction a with
  | nil => exact b
  | answer h _ ih => exact .answer h (ih b)
  | restart h _ ih => exact .restart h (ih b)

/-- Completed uninterrupted run of the adaptive sign learner. -/
inductive LearnerRun (step : P → Move P Q O) : P → List (Event Q) → O → Prop where
  | done {p x} : step p = .done x → LearnerRun step p [] x
  | work {p p' log x} : step p = .work p' → LearnerRun step p' log x → LearnerRun step p log x
  | query {p q no yes log x} (b : Bool) : step p = .query q no yes →
      LearnerRun step (if b then yes else no) log x → LearnerRun step p ((q, some b) :: log) x

/-- Worst-case step fuel bound across all reply streams. -/
def Bounded (step : P → Move P Q O) : Nat → P → Prop
  | 0, _ => False
  | h + 1, p => match step p with
    | .done _ => True
    | .work p' => Bounded step h p'
    | .query _ no yes => Bounded step h no ∧ Bounded step h yes

inductive End (O : Type*) where
  | done (x : O)
  | restart
  | expired

structure Epoch (S Q O : Type*) where
  outcome : End O
  state : S
  log : List (Event Q)
  learnerSteps : Nat

/-- Run one epoch until completion, the first service restart, or fuel expiration. -/
def runEpoch (step : P → Move P Q O) (serve : S → Q → Reply S) : Nat → P → S → Epoch S Q O
  | 0, _, s => ⟨.expired, s, [], 0⟩
  | h + 1, p, s => match step p with
    | .done x => ⟨.done x, s, [], 1⟩
    | .work p' =>
      let r := runEpoch step serve h p' s
      { r with learnerSteps := r.learnerSteps + 1 }
    | .query q no yes => match serve s q with
      | .restart s' => ⟨.restart, s', [(q, none)], 1⟩
      | .answer b s' =>
        let r := runEpoch step serve h (if b then yes else no) s'
        { r with log := (q, some b) :: r.log, learnerSteps := r.learnerSteps + 1 }

def restartCount (log : List (Event Q)) : Nat := (log.filter (fun e => e.2.isNone)).length

@[simp] theorem restartCount_nil : restartCount ([] : List (Event Q)) = 0 := rfl

@[simp] theorem restartCount_answer (q : Q) (b : Bool) (log : List (Event Q)) :
    restartCount ((q, some b) :: log) = restartCount log := by simp [restartCount]

@[simp] theorem restartCount_restart (q : Q) (log : List (Event Q)) :
    restartCount ((q, none) :: log) = restartCount log + 1 := by simp [restartCount]

@[simp] theorem restartCount_append (a b : List (Event Q)) :
    restartCount (a ++ b) = restartCount a + restartCount b := by simp [restartCount]

theorem runEpoch_spec (step : P → Move P Q O) (serve : S → Q → Reply S) (h : Nat) (p : P) (s : S)
    (hb : Bounded step h p) :
    let r := runEpoch step serve h p s
    ServicePath serve s r.log r.state ∧ r.log.length ≤ h ∧
      match r.outcome with
      | .done x => LearnerRun step p r.log x ∧ restartCount r.log = 0
      | .restart => restartCount r.log = 1
      | .expired => False := by
  induction h generalizing p s with
  | zero => exact False.elim hb
  | succ h ih =>
    cases hx : step p with
    | done x => simp [runEpoch, hx, ServicePath.nil, LearnerRun.done hx]
    | work p' =>
      obtain ⟨path, len, finish⟩ := ih p' s (by simpa [Bounded, hx] using hb)
      simp only [runEpoch, hx]
      refine ⟨path, len.trans (Nat.le_succ _), ?_⟩
      cases hz : (runEpoch step serve h p' s).outcome <;> simp only [hz] at finish ⊢
      · exact ⟨.work hx finish.1, finish.2⟩
      · exact finish
    | query q no yes =>
      cases hr : serve s q with
      | restart s' =>
        simp only [runEpoch, hx, hr, List.length_cons, List.length_nil, restartCount_restart,
          restartCount_nil, zero_add, and_true]
        exact ⟨.restart hr (.nil _), by omega⟩
      | answer b s' =>
        have hby : Bounded step h no ∧ Bounded step h yes := by simpa [Bounded, hx] using hb
        have hbc : Bounded step h (if b then yes else no) := by cases b <;> simp_all
        obtain ⟨path, len, finish⟩ := ih _ s' hbc
        simp only [runEpoch, hx, hr, List.length_cons, restartCount_answer]
        refine ⟨.answer hr path, Nat.succ_le_succ len, ?_⟩
        cases hz : (runEpoch step serve h (if b then yes else no) s').outcome <;>
          simp only [hz] at finish ⊢
        · exact ⟨.query b hx finish.1, finish.2⟩
        · exact finish

structure RunResult (S Q O : Type*) where
  value : Option O
  state : S
  log : List (Event Q)
  learnerSteps : Nat

/-- Multi-epoch runner resetting only the learner state `p` when the service restarts. -/
def run (step : P → Move P Q O) (serve : S → Q → Reply S) (h : Nat) (p : P) :
    Nat → S → RunResult S Q O
  | 0, s => ⟨none, s, [], 0⟩
  | n + 1, s =>
    let r := runEpoch step serve h p s
    match r.outcome with
    | .done x => ⟨some x, r.state, r.log, r.learnerSteps⟩
    | .expired => ⟨none, r.state, r.log, r.learnerSteps⟩
    | .restart =>
      let rest := run step serve h p n r.state
      ⟨rest.value, rest.state, r.log ++ rest.log, r.learnerSteps + rest.learnerSteps⟩

theorem run_spec (step : P → Move P Q O) (serve : S → Q → Reply S) (h : Nat) (p : P)
    (initial : S) (winning : O) (valid : W → Q → Bool → Prop) (hb : Bounded step h p)
    (common : ∀ {s t} (past log : List (Event Q)), ServicePath serve initial past s →
      ServicePath serve s log t → restartCount log = 0 →
      ∃ w : W, ∀ q b, (q, some b) ∈ log → valid w q b)
    (sound : ∀ {log x}, LearnerRun step p log x →
      (∃ w : W, ∀ q b, (q, some b) ∈ log → valid w q b) → x = winning)
    (attempts : Nat) : ∀ {s} (past : List (Event Q)), ServicePath serve initial past s →
    let r := run step serve h p attempts s
    ServicePath serve s r.log r.state ∧ r.log.length ≤ attempts * h ∧
      match r.value with
      | some x => x = winning
      | none => attempts ≤ restartCount r.log := by
  induction attempts with
  | zero => intro s _ _; simp [run, ServicePath.nil]
  | succ n ih =>
    intro s past reach
    obtain ⟨path, len, finish⟩ := runEpoch_spec step serve h p s hb
    cases hz : (runEpoch step serve h p s).outcome with
    | expired => simp only [hz] at finish
    | done x =>
      simp only [hz] at finish
      simp only [run, hz]
      refine ⟨path, ?_, sound finish.1 (common past _ reach path finish.2)⟩
      rw [Nat.succ_mul]; omega
    | restart =>
      simp only [hz] at finish
      obtain ⟨endPath, total, correct⟩ := ih (past ++ _) (reach.append path)
      simp only [run, hz, List.length_append]
      refine ⟨path.append endPath, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · cases hout : (run step serve h p n (runEpoch step serve h p s).state).value <;>
          simp only [hout, restartCount_append, finish] at correct ⊢
        · omega
        · exact correct

/-- A cap of `restarts` on service restarts and `h` steps per learner run recovers `winning` in
at most `(restarts + 1) * h` service requests. -/
theorem restart_recovery (step : P → Move P Q O) (serve : S → Q → Reply S) (h restarts : Nat)
    (p : P) (initial : S) (winning : O) (valid : W → Q → Bool → Prop) (hb : Bounded step h p)
    (common : ∀ {s t} (past log : List (Event Q)), ServicePath serve initial past s →
      ServicePath serve s log t → restartCount log = 0 →
      ∃ w : W, ∀ q b, (q, some b) ∈ log → valid w q b)
    (sound : ∀ {log x}, LearnerRun step p log x →
      (∃ w : W, ∀ q b, (q, some b) ∈ log → valid w q b) → x = winning)
    (cap : ∀ {t} (log : List (Event Q)), ServicePath serve initial log t → restartCount log ≤ restarts) :
    let r := run step serve h p (restarts + 1) initial
    r.value = some winning ∧ r.log.length ≤ (restarts + 1) * h := by
  obtain ⟨path, len, correct⟩ := run_spec step serve h p initial winning valid hb common sound
    (restarts + 1) [] (.nil initial)
  refine ⟨?_, len⟩
  cases hz : (run step serve h p (restarts + 1) initial).value with
  | none =>
    simp only [hz] at correct
    have hcap := cap _ path
    omega
  | some x => simpa only [hz, Option.some.injEq] using correct

theorem epoch_step_counts (step : P → Move P Q O) (serve : S → Q → Reply S)
    (h : Nat) (p : P) (s : S) :
    let r := runEpoch step serve h p s
    r.log.length ≤ r.learnerSteps ∧ r.learnerSteps ≤ h := by
  induction h generalizing p s with
  | zero => simp [runEpoch]
  | succ h ih =>
    cases hx : step p with
    | done x => simp [runEpoch, hx]
    | work p' =>
      obtain ⟨ha, hb⟩ := ih p' s
      simp only [runEpoch, hx]
      exact ⟨ha.trans (Nat.le_succ _), Nat.succ_le_succ hb⟩
    | query q no yes =>
      cases hr : serve s q with
      | restart s' => simp [runEpoch, hx, hr]
      | answer b s' =>
        obtain ⟨ha, hc⟩ := ih (if b then yes else no) s'
        simp only [runEpoch, hx, hr, List.length_cons]
        exact ⟨Nat.succ_le_succ ha, Nat.succ_le_succ hc⟩

theorem total_step_counts (step : P → Move P Q O) (serve : S → Q → Reply S)
    (h : Nat) (p : P) (tries : Nat) (s : S) :
    let r := run step serve h p tries s
    r.log.length ≤ r.learnerSteps ∧ r.learnerSteps ≤ tries * h := by
  induction tries generalizing s with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨ha, hb⟩ := epoch_step_counts step serve h p s
    obtain ⟨hc, hd⟩ := ih (runEpoch step serve h p s).state
    cases hz : (runEpoch step serve h p s).outcome <;>
      simp only [run, hz, List.length_append, Nat.succ_mul]
    · exact ⟨ha, hb.trans (Nat.le_add_left h (n * h))⟩
    · exact ⟨Nat.add_le_add ha hc, by linarith⟩
    · exact ⟨ha, hb.trans (Nat.le_add_left h (n * h))⟩

theorem combined_step_bound (step : P → Move P Q O) (serve : S → Q → Reply S)
    (h restarts perRequest : Nat) (p : P) (s : S) :
    let r := run step serve h p (restarts + 1) s
    r.learnerSteps + r.log.length * perRequest ≤ (restarts + 1) * h * (1 + perRequest) := by
  obtain ⟨ha, hb⟩ := total_step_counts step serve h p (restarts + 1) s
  simp only [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add hb (Nat.mul_le_mul_right perRequest (ha.trans hb))

end RestartComposition

/-! ## Section 4: Subspace Presentations, Complementary Bases, and LP Witness Recovery -/

section WitnessAndLP

/-- Result of an `n`-query marked-subspace decision-to-witness recovery. -/
structure WitnessResult (K R : Type*) (n : Nat) where
  primal : Bool
  allowed : Finset (Fin n)
  point : Fin n → K
  queries : List R

section AbstractWitness

variable {K R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : Nat}

/-- Recover a normalized circuit witness from `n` calls to a marked-subspace decision oracle. -/
def recoverWitness (decide : R → Bool) (complement : R → R)
    (restrict : R → Finset (Fin n) → R) (generator : R → Fin n → K) (original : R) (i : Fin n) :
    WitnessResult K R n :=
  let primal := decide original
  let side := if primal then original else complement original
  let r := deleteCoordinates (fun s => decide (restrict side s)) ((List.finRange n).erase i) Finset.univ
  let g := generator (restrict side r.1)
  ⟨primal, r.1, fun j => g j / g i, original :: r.2.map (restrict side)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Semantic fidelity of coordinate restriction on a subspace representation. -/
def Restricts (denote : R → Submodule K (Fin n → K)) (restrict : R → Finset (Fin n) → R) : Prop :=
  ∀ u s x, x ∈ denote (restrict u s) ↔ x ∈ denote u ∧ ∀ j, j ∉ s → x j = 0

/-- Dividing any nonzero generator of a 1-dimensional subspace by its anchor entry recovers the
unique nonnegative generator normalized to `1` at `i`. -/
theorem normalizeGenerator {W : Submodule K (Fin n → K)} (i : Fin n) (hdim : Module.finrank K W = 1)
    {g c : Fin n → K} (hg : g ∈ W) (hn : g ≠ 0) (hc : c ∈ W) (hc₀ : 0 ≤ c) (hi : 0 < c i) :
    g i ≠ 0 ∧ (fun j => g j / g i) ∈ W ∧ 0 ≤ (fun j => g j / g i) ∧ g i / g i = 1 := by
  have hs : W = K ∙ g := eq_span_singleton_of_mem_of_finrank_eq_one hdim hg hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hs ▸ hc)
  have eq j : a * g j = c j := congrFun ha j
  have hgi : g i ≠ 0 := fun h => hi.ne' (by rw [← eq i, h, mul_zero])
  have ha₀ : a ≠ 0 := fun h => hi.ne' (by rw [← eq i, h, zero_mul])
  refine ⟨hgi, ?_, ?_, div_self hgi⟩
  · have heq : (fun j => g j / g i) = (g i)⁻¹ • g := by
      funext j
      exact div_eq_inv_mul _ _
    rw [heq]
    exact W.smul_mem _ hg
  · intro j
    have e : g j / g i = c j / c i := by
      rw [← eq i, ← eq j, mul_div_mul_left _ _ ha₀]
    change 0 ≤ g j / g i
    rw [e]
    exact div_nonneg (hc₀ j) hi.le

/-- `recoverWitness` issues exactly `n` subspace queries and returns a normalized nonnegative
circuit generator on the winning side (`original` or `complement original`). -/
theorem recoverWitness_spec (denote : R → Submodule K (Fin n → K)) (decide : R → Bool)
    (complement : R → R) (restrict : R → Finset (Fin n) → R) (generator : R → Fin n → K)
    (original : R) (i : Fin n)
    (dual : denote (complement original) = (denote original).orthogonalBilin (dotProductBilin K K))
    (cut : Restricts denote restrict)
    (oracle : ∀ r, decide r = true ↔ ∃ x ∈ denote r, 0 ≤ x ∧ 0 < x i)
    (basis : ∀ r, Module.finrank K (denote r) = 1 → (∃ x ∈ denote r, 0 ≤ x ∧ 0 < x i) →
      generator r ∈ denote r ∧ generator r ≠ 0) :
    let result := recoverWitness decide complement restrict generator original i
    let side := if result.primal then original else complement original
    result.queries.length = n ∧ result.primal = decide original ∧
    Module.finrank K (denote (restrict side result.allowed)) = 1 ∧ result.point ∈ denote side ∧
    0 ≤ result.point ∧ result.point i = 1 ∧
    (∀ j, j ∉ result.allowed → result.point j = 0) := by
  let side := if decide original then original else complement original
  let ask := fun s => decide (restrict side s)
  let out := deleteCoordinates ask ((List.finRange n).erase i) Finset.univ
  have win : ∃ x ∈ denote side, 0 ≤ x ∧ 0 < x i := by
    cases h : decide original with
    | true => simpa only [side, h, ite_true] using (oracle original).mp h
    | false =>
      have no : ¬ ∃ x ∈ denote original, 0 ≤ x ∧ 0 < x i := by
        intro h'
        rw [(oracle original).mpr h'] at h
        contradiction
      have win' : ∃ x ∈ (denote original).orthogonalBilin (dotProductBilin K K), 0 ≤ x ∧ 0 < x i := by
        by_contra h'
        exact no ((Farkas.subspace_coordinate_alternative _ _).mpr h')
      simpa only [side, h, Bool.false_eq_true, ite_false, dual] using win'
  have hinit : Finset.univ ∈ witnessSupports (denote side) i := by
    obtain ⟨x, hx, hn, hp⟩ := win
    exact ⟨x, hx, hn, hp, fun j hj => (hj (Finset.mem_univ j)).elim⟩
  have hdec s : ask s = true ↔ s ∈ witnessSupports (denote side) i := by
    rw [show ask s = decide (restrict side s) from rfl, oracle]
    constructor
    · rintro ⟨x, h, nn, pos⟩
      exact ⟨x, ((cut side s x).mp h).1, nn, pos, ((cut side s x).mp h).2⟩
    · rintro ⟨x, h, nn, pos, supp⟩
      exact ⟨x, (cut side s x).mpr ⟨h, supp⟩, nn, pos⟩
  obtain ⟨hlen, c, hc, hn, hp, hs, hline⟩ := witness_line_in_pred_queries (denote side) i ask hdec hinit
  have hzero (j : Fin n) : c j = 0 ↔ j ∉ out.1 := by simpa [out] using (not_congr (hs j))
  have hid : denote (restrict side out.1) = supportSlice (denote side) c := by
    ext x
    rw [cut]
    change _ ↔ x ∈ denote side ∧ ∀ j, c j = 0 → x j = 0
    simp only [hzero]
  have hdim : Module.finrank K (denote (restrict side out.1)) = 1 := hid ▸ hline
  have hcs : c ∈ denote (restrict side out.1) := (cut _ _ _).mpr ⟨hc, fun j h => (hzero j).mpr h⟩
  obtain ⟨hg, hg₀⟩ := basis _ hdim ⟨c, hcs, hn, hp⟩
  obtain ⟨_, normalized, hnn, hi⟩ := normalizeGenerator i hdim hg hg₀ hcs hn hp
  have endPoint := (cut side out.1 _).mp normalized
  change (original :: out.2.map (restrict side)).length = n ∧ _
  refine ⟨by simpa [out] using hlen, rfl, hdim, endPoint.1, hnn, hi, endPoint.2⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem serviceCalls_le (calls : R → Nat) (qs : List R) (restarts h : Nat)
    (each : ∀ q ∈ qs, calls q ≤ (restarts + 1) * h) :
    (qs.map calls).sum ≤ qs.length * ((restarts + 1) * h) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      Nat.add_le_add (each q (by simp)) (ih fun x hx => each x (by simp [hx]))

end AbstractWitness

/-- Explicit finite-matrix presentation `{output *ᵥ z : equations *ᵥ z = 0}` of a subspace of
`Fin n → K`. -/
structure Presentation (K : Type*) (n : Nat) where
  nVars : Nat
  rows : Nat
  equations : Matrix (Fin rows) (Fin nVars) K
  output : Matrix (Fin n) (Fin nVars) K

namespace Presentation

variable {K : Type*} [Field K] {n t : Nat}

def denote (u : Presentation K n) : Submodule K (Fin n → K) :=
  (LinearMap.ker u.equations.mulVecLin).map u.output.mulVecLin

@[simp] theorem mem_denote (u : Presentation K n) (x : Fin n → K) : x ∈ u.denote ↔
    ∃ z, u.equations *ᵥ z = 0 ∧ u.output *ᵥ z = x := Iff.rfl

/-- Coordinate-restricted presentation enforcing `(output *ᵥ z) j = 0` for `j ∉ s`. -/
def restrict (u : Presentation K n) (s : Finset (Fin n)) : Presentation K n :=
  { u with rows := u.rows + n
           equations := Fin.append (fun r j => u.equations r j)
             (fun j => if j ∈ s then 0 else u.output j) }

theorem restrict_equations (u : Presentation K n) (s : Finset (Fin n)) (z : Fin u.nVars → K) :
    (u.restrict s).equations *ᵥ z = 0 ↔
      u.equations *ᵥ z = 0 ∧ ∀ j, j ∉ s → (u.output *ᵥ z) j = 0 := by
  have left (k : Fin u.rows) :
      ((u.restrict s).equations *ᵥ z) (Fin.castAdd n k) = (u.equations *ᵥ z) k := by
    change Fin.append (fun r j => u.equations r j)
      (fun j => if j ∈ s then 0 else u.output j) (Fin.castAdd n k) ⬝ᵥ z = u.equations k ⬝ᵥ z
    rw [Fin.append_left]
  have right (k : Fin n) : ((u.restrict s).equations *ᵥ z) (Fin.natAdd u.rows k) =
      if k ∈ s then (0 : K) else (u.output *ᵥ z) k := by
    change Fin.append (fun r j => u.equations r j)
      (fun j => if j ∈ s then 0 else u.output j) (Fin.natAdd u.rows k) ⬝ᵥ z = _
    rw [Fin.append_right]
    by_cases hk : k ∈ s
    · simp [hk]
    · simp [hk, Matrix.mulVec]
  constructor
  · intro h
    constructor
    · exact funext fun k => (left k).symm.trans (congrFun h _)
    · intro j hj
      have h' := congrFun h (Fin.natAdd u.rows j)
      rw [right j, ite_eq_right hj] at h'
      exact h'
  · rintro ⟨h, zout⟩
    funext r
    refine Fin.addCases (fun k => (left k).trans (congrFun h _)) (fun k => ?_) r
    change ((u.restrict s).equations *ᵥ z) (Fin.natAdd u.rows k) = 0
    rw [right]
    split_ifs with hk
    · rfl
    · exact zout k hk

theorem restrict_spec : Restricts (denote (K := K) (n := n)) restrict := by
  intro u s x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, hs⟩ := (restrict_equations u s z).mp hz
    exact ⟨⟨z, h, rfl⟩, hs⟩
  · rintro ⟨⟨z, h, rfl⟩, hz⟩
    exact ⟨z, (restrict_equations u s z).mpr ⟨h, hz⟩, rfl⟩

def anchorMatrix (u : Presentation K n) (i : Fin n) : Matrix (Fin (u.rows + 1)) (Fin u.nVars) K :=
  Fin.cons (u.output i) u.equations

def anchorRhs (r : Nat) : Fin (r + 1) → K := Fin.cons 1 0

theorem anchor_equations (u : Presentation K n) (i : Fin n) (z : Fin u.nVars → K) :
    u.anchorMatrix i *ᵥ z = anchorRhs u.rows ↔
      (u.output *ᵥ z) i = 1 ∧ u.equations *ᵥ z = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩
  · rintro ⟨hi, h⟩
    exact funext fun j => Fin.cases hi (fun k => congrFun h k) j

def fromColumns (B : Matrix (Fin n) (Fin t) K) : Presentation K n :=
  ⟨t, 0, 0, B⟩

def fromKernel {r : Nat} (B : Matrix (Fin r) (Fin n) K) : Presentation K n :=
  ⟨n, r, B, 1⟩

@[simp] theorem denote_columns (B : Matrix (Fin n) (Fin t) K) :
    (fromColumns B).denote = LinearMap.range B.mulVecLin := by
  ext x
  change (∃ z : Fin t → K, (0 : Matrix (Fin 0) (Fin t) K) *ᵥ z = 0 ∧ B *ᵥ z = x) ↔ _
  simp only [Matrix.zero_mulVec, true_and]
  rfl

@[simp] theorem denote_kernel {r : Nat} (B : Matrix (Fin r) (Fin n) K) :
    (fromKernel B).denote = LinearMap.ker B.mulVecLin := by
  ext x
  change (∃ z, B *ᵥ z = 0 ∧ (1 : Matrix (Fin n) (Fin n) K) *ᵥ z = x) ↔ B *ᵥ x = 0
  simp

theorem transpose_kernel (B : Matrix (Fin n) (Fin t) K) :
    (fromKernel Bᵀ).denote = (fromColumns B).denote.orthogonalBilin (dotProductBilin K K) := by
  rw [denote_kernel, denote_columns]
  ext x
  change Bᵀ *ᵥ x = 0 ↔ ∀ y ∈ LinearMap.range B.mulVecLin, y ⬝ᵥ x = 0
  constructor
  · rintro h _ ⟨z, rfl⟩
    change (B *ᵥ z) ⬝ᵥ x = 0
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, zero_dotProduct]
  · intro h
    apply dotProduct_eq_zero
    intro z
    have hz := h (B *ᵥ z) ⟨z, rfl⟩
    rwa [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hz

end Presentation

section KernelAndComplementaryBasis

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n k : Nat}

/-- Over an ordered field, `range (A * Aᵀ) = range A`. -/
theorem gram_range (A : Matrix (Fin m) (Fin n) K) :
    LinearMap.range (A * Aᵀ).mulVecLin = LinearMap.range A.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro x ⟨v, rfl⟩
    refine ⟨Aᵀ *ᵥ v, ?_⟩
    change A *ᵥ (Aᵀ *ᵥ v) = (A * Aᵀ) *ᵥ v
    exact Matrix.mulVec_mulVec v A Aᵀ
  · exact (Matrix.rank_self_mul_transpose A).ge

/-- Solve `(A * Aᵀ) u_j = A_j` for every column `j`. -/
def gramSolutions (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  let G := Elimination.tabulate (A * Aᵀ)
  let v := Vector.ofFn fun j : Fin n => (Elimination.solve G (A.col j)).getD 0
  Matrix.of fun i j => v[j] i

theorem gramSolutions_spec (A : Matrix (Fin m) (Fin n) K) : (A * Aᵀ) * gramSolutions A = A := by
  ext i j
  have hcol : A.col j ∈ LinearMap.range (A * Aᵀ).mulVecLin := by
    rw [gram_range, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨z, hz⟩ := Elimination.solve_complete (A * Aᵀ) (A.col j) hcol
  have hv := congrFun (Elimination.solve_sound _ _ _ hz) i
  simpa [gramSolutions, Elimination.tabulate_eq, hz, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply] using hv

/-- Projection matrix onto `ker A`: its columns span `ker A`. -/
def kernelMatrix (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Elimination.tabulate (1 - Aᵀ * gramSolutions A)

theorem kernelMatrix_range (A : Matrix (Fin m) (Fin n) K) :
    LinearMap.range (kernelMatrix A).mulVecLin = LinearMap.ker A.mulVecLin := by
  let P := kernelMatrix A
  have hp : P = 1 - Aᵀ * gramSolutions A := Elimination.tabulate_eq _
  have left : A * P = 0 := by
    rw [hp, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, gramSolutions_spec, sub_self]
  have right : LinearMap.ker A.mulVecLin ≤ LinearMap.range Pᵀ.mulVecLin := by
    intro x hx
    change A *ᵥ x = 0 at hx
    refine ⟨x, ?_⟩
    change Pᵀ *ᵥ x = x
    rw [hp, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hx, Matrix.mulVec_zero, sub_zero]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro x ⟨v, rfl⟩
    change A *ᵥ (P *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, left, Matrix.zero_mulVec]
  · have h := Submodule.finrank_mono right
    change Module.finrank K (LinearMap.ker A.mulVecLin) ≤ Pᵀ.rank at h
    rwa [Matrix.rank_transpose] at h

namespace Presentation

def generatorMatrix (u : Presentation K n) : Matrix (Fin n) (Fin u.nVars) K :=
  u.output * kernelMatrix u.equations

theorem generatorMatrix_range (u : Presentation K n) :
    LinearMap.range u.generatorMatrix.mulVecLin = u.denote := by
  rw [generatorMatrix, Matrix.mulVecLin_mul, LinearMap.range_comp, kernelMatrix_range, denote]

def basisRows (G : Matrix (Fin n) (Fin k) K) :
    Matrix (Fin (Elimination.columnBasis G).length) (Fin n) K :=
  (Elimination.columns G (Elimination.columnBasis G))ᵀ

theorem basisRows_independent (G : Matrix (Fin n) (Fin k) K) :
    LinearIndependent K (basisRows G).row :=
  (Elimination.columnBasis_spec G).1

theorem basisRows_span (G : Matrix (Fin n) (Fin k) K) :
    Submodule.span K (Set.range (basisRows G).row) = LinearMap.range G.mulVecLin := by
  rw [Matrix.range_mulVecLin]
  exact (Elimination.columnBasis_spec G).2

def dualGeneratorMatrix (u : Presentation K n) : Matrix (Fin n) (Fin n) K :=
  kernelMatrix u.generatorMatrixᵀ

/-- Constructs independent orthogonal complementary row bases `(basisRows G, basisRows H)` of
`u.denote` and `u.denoteᗮ` whose row counts sum to `n`. -/
theorem complementary_basis_spec (u : Presentation K n) :
    let G := u.generatorMatrix
    let H := u.dualGeneratorMatrix
    LinearIndependent K (basisRows G).row ∧ LinearIndependent K (basisRows H).row ∧
    basisRows G * (basisRows H)ᵀ = 0 ∧
    (Elimination.columnBasis G).length + (Elimination.columnBasis H).length = n ∧
    Submodule.span K (Set.range (basisRows G).row) = u.denote := by
  let G := u.generatorMatrix
  let H := u.dualGeneratorMatrix
  have hH : LinearMap.range H.mulVecLin = LinearMap.ker Gᵀ.mulVecLin := kernelMatrix_range _
  refine ⟨basisRows_independent _, basisRows_independent _, ?_, ?_,
    (basisRows_span G).trans u.generatorMatrix_range⟩
  · ext i j
    change (basisRows G i) ⬝ᵥ (basisRows H j) = 0
    have hi : basisRows G i ∈ LinearMap.range G.mulVecLin := by
      rw [← basisRows_span]; exact Submodule.subset_span ⟨i, rfl⟩
    have hj : basisRows H j ∈ LinearMap.ker Gᵀ.mulVecLin := by
      rw [← hH, ← basisRows_span]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [← denote_kernel, transpose_kernel, denote_columns] at hj
    exact hj _ hi
  · rw [Elimination.columnBasis_length, Elimination.columnBasis_length]
    have rank_nullity := Gᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← hH] at rank_nullity
    change Gᵀ.rank + H.rank = _ at rank_nullity
    simpa only [Matrix.rank_transpose, Module.finrank_pi, Fintype.card_fin] using rank_nullity

def generator (i : Fin n) (u : Presentation K n) : Fin n → K :=
  match Elimination.solve (u.anchorMatrix i) (anchorRhs u.rows) with
  | none => 0
  | some z => Elimination.tabulateVec (u.output *ᵥ z)

theorem generator_spec (u : Presentation K n) (i : Fin n)
    (h : ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x i) :
    generator i u ∈ u.denote ∧ generator i u i = 1 := by
  obtain ⟨x, ⟨z, hz, hx⟩, _, hi⟩ := h
  change u.equations *ᵥ z = 0 at hz
  change u.output *ᵥ z = x at hx
  have hex : ∃ y, u.anchorMatrix i *ᵥ y = anchorRhs u.rows := by
    refine ⟨(x i)⁻¹ • z, (anchor_equations u i _).mpr ⟨?_, ?_⟩⟩
    · simp [Matrix.mulVec_smul, hx, hi.ne']
    · simp [Matrix.mulVec_smul, hz]
  obtain ⟨y, hy⟩ := Elimination.solve_complete _ _ hex
  obtain ⟨hanchor, hker⟩ := (anchor_equations u i y).mp (Elimination.solve_sound _ _ _ hy)
  simpa only [generator, hy, Elimination.tabulateVec_eq] using
    And.intro ((mem_denote u _).mpr ⟨y, hker, rfl⟩) hanchor

end Presentation

end KernelAndComplementaryBasis

section LPRecovery

open Presentation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d n t : Nat}

/-- Concrete `n`-query circuit witness recovery for the column span of `B` vs. `ker Bᵀ`. -/
def recoverColumns (decide : Presentation K n → Bool) (B : Matrix (Fin n) (Fin t) K) (i : Fin n) :=
  recoverWitness decide (fun _ => fromKernel Bᵀ) restrict (generator i) (fromColumns B) i

theorem recoverColumns_spec (decide : Presentation K n → Bool) (B : Matrix (Fin n) (Fin t) K)
    (i : Fin n) (oracle : ∀ r, decide r = true ↔ ∃ x ∈ r.denote, 0 ≤ x ∧ 0 < x i) :
    let r := recoverColumns decide B i
    let side := if r.primal then fromColumns B else fromKernel Bᵀ
    r.queries.length = n ∧ r.primal = decide (fromColumns B) ∧
    Module.finrank K (side.restrict r.allowed).denote = 1 ∧ r.point ∈ side.denote ∧
    0 ≤ r.point ∧ r.point i = 1 ∧ (∀ j, j ∉ r.allowed → r.point j = 0) := by
  apply recoverWitness_spec (denote := denote) (dual := transpose_kernel B) (cut := restrict_spec)
    (oracle := oracle)
  intro u _ h
  obtain ⟨hg, hi⟩ := generator_spec u i h
  refine ⟨hg, fun zero => one_ne_zero (α := K) ?_⟩
  rw [← hi, zero]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Explicit `(m + 1) × (d + 1)` column matrix of the homogeneous slack map `(β, u) ↦ (β, β b - A u)`. -/
def slackColumns (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    Matrix (Fin (m + 1)) (Fin (d + 1)) K :=
  Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons (b i) (fun j => -A i j))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slackColumns_mulVec (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (z : Fin (d + 1) → K) :
    slackColumns A b *ᵥ z = Farkas.slackMap A b (z 0, Fin.tail z) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (Fin.cons 1 (fun _ : Fin d => (0 : K)) ⬝ᵥ z) = z 0
    simp [dotProduct, Fin.sum_univ_succ]
  · change (Fin.cons (b j) (fun a => -A j a) ⬝ᵥ z) = z 0 * b j - A j ⬝ᵥ Fin.tail z
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_mul,
      Finset.sum_neg_distrib, Fin.tail]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slackColumns_range (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    LinearMap.range (slackColumns A b).mulVecLin = LinearMap.range (Farkas.slackMap A b) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z 0, Fin.tail z), (slackColumns_mulVec A b z).symm⟩
  · rintro ⟨⟨β, u⟩, rfl⟩
    refine ⟨Fin.cons β u, ?_⟩
    change slackColumns A b *ᵥ Fin.cons β u = _
    simp [slackColumns_mulVec]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A 1-dimensional subspace contains at most one vector with anchor coordinate `1`. -/
theorem marked_line_unique (W : Submodule K (Fin n → K)) (i : Fin n) (h : Module.finrank K W = 1)
    {x y : Fin n → K} (hx : x ∈ W) (hy : y ∈ W) (hxi : x i = 1) (hyi : y i = 1) : x = y := by
  have hx₀ : x ≠ 0 := fun e => one_ne_zero (α := K) (by rw [← hxi, e]; rfl)
  have line := eq_span_singleton_of_mem_of_finrank_eq_one h hx hx₀
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (line ▸ hy)
  have hi : a * x i = y i := congrFun ha i
  have ha₁ : a = 1 := by simpa [hxi, hyi] using hi
  simpa [ha₁] using ha

omit [LinearOrder K] [IsStrictOrderedRing K] in
def primalPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :=
  fromColumns (slackColumns A b)

omit [LinearOrder K] [IsStrictOrderedRing K] in
def dualPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :=
  fromKernel (slackColumns A b)ᵀ

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_dualPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m + 1) → K) :
    w ∈ (dualPresentation A b).denote ↔ Aᵀ *ᵥ Fin.tail w = 0 ∧ b ⬝ᵥ Fin.tail w = -w 0 := by
  rw [dualPresentation, transpose_kernel, denote_columns, slackColumns_range]
  simpa using Farkas.slack_orthogonal_iff A b (w 0) (Fin.tail w)

theorem decodePrimal (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m + 1) → K)
    (hw : w ∈ (primalPresentation A b).denote) (hn : 0 ≤ w) (hi : w 0 = 1) :
    ∃ x, Elimination.solve A (b - Fin.tail w) = some x ∧ A *ᵥ x ≤ b := by
  rw [primalPresentation, denote_columns, slackColumns_range] at hw
  obtain ⟨⟨β, u⟩, hu⟩ := hw
  have hβ : β = 1 := (congrFun hu 0).trans hi
  have hAu : A *ᵥ u = b - Fin.tail w := by
    funext j
    have he := congrFun hu j.succ
    change β * b j - (A *ᵥ u) j = w j.succ at he
    change (A *ᵥ u) j = b j - w j.succ
    rw [hβ, one_mul] at he
    linarith only [he]
  obtain ⟨x, hx⟩ := Elimination.solve_complete _ _ ⟨u, hAu⟩
  refine ⟨x, hx, ?_⟩
  rw [Elimination.solve_sound _ _ _ hx]
  exact fun j => sub_le_self _ (hn j.succ)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Uniqueness of the normalized Farkas multiplier on the 1-dimensional dual line guarantees
`(rank A + 1)`-sparsity for the exact dual vector returned by `recoverColumns`. -/
theorem sameNormalizedMultiplier (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (w : Fin (m + 1) → K) (S : Finset (Fin (m + 1))) (hw : w ∈ (dualPresentation A b).denote)
    (hi : w 0 = 1) (hz : ∀ j, j ∉ S → w j = 0)
    (hrank : Module.finrank K ((dualPresentation A b).restrict S).denote = 1)
    (z : Fin m → K) (hAz : Aᵀ *ᵥ z = 0) (hbz : b ⬝ᵥ z = -1)
    (hs : Function.support z ⊆ Function.support (Fin.tail w)) : Fin.tail w = z := by
  let z' : Fin (m + 1) → K := Fin.cons 1 z
  have hwS := (restrict_spec (dualPresentation A b) S w).mpr ⟨hw, hz⟩
  have hz'S : z' ∈ ((dualPresentation A b).restrict S).denote := by
    apply (restrict_spec _ _ _).mpr
    constructor
    · exact (mem_dualPresentation A b z').mpr (by simpa [z'] using And.intro hAz hbz)
    · intro j
      refine Fin.cases ?_ (fun k hk => ?_) j
      · intro h0
        exact False.elim (one_ne_zero (α := K) (hi.symm.trans (hz 0 h0)))
      · change z k = 0
        by_contra hnon
        exact hs hnon (hz k.succ hk)
  have him : w = z' := marked_line_unique _ 0 hrank hwS hz'S hi rfl
  rw [him]
  funext j
  rfl

theorem decodeDual (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m + 1) → K)
    (S : Finset (Fin (m + 1))) (hw : w ∈ (dualPresentation A b).denote) (hn : 0 ≤ w)
    (hi : w 0 = 1) (hz : ∀ j, j ∉ S → w j = 0)
    (hrank : Module.finrank K ((dualPresentation A b).restrict S).denote = 1) :
    0 ≤ Fin.tail w ∧ Aᵀ *ᵥ Fin.tail w = 0 ∧ b ⬝ᵥ Fin.tail w = -1 ∧
      (Finset.univ.filter fun j => Fin.tail w j ≠ 0).card ≤ A.rank + 1 := by
  obtain ⟨hA, hb⟩ := (mem_dualPresentation A b w).mp hw
  rw [hi] at hb
  have hy : 0 ≤ Fin.tail w := fun j => hn j.succ
  refine ⟨hy, hA, hb, ?_⟩
  obtain ⟨z, _, hAz, hbz, hcard, hs⟩ :=
    Farkas.sparse_certificate_supported A b (Fin.tail w) hy hA (hb.trans_lt neg_one_lt_zero)
  have ht := sameNormalizedMultiplier A b w S hw hi hz hrank z hAz hbz hs
  simpa [ht] using hcard

/-- Result and recorded subspace query list of `solveLP`. -/
structure LPResult (K : Type*) (m d : Nat) where
  value : Option (Sum (Fin d → K) (Fin m → K))
  queries : List (Presentation K (m + 1))

/-- Solve `A x ≤ b` over an arbitrary ordered field `K` using `(m + 1)` marked-subspace feasibility
decisions and one `Elimination.solve` recovery. -/
def solveLP (decide : Presentation K (m + 1) → Bool) (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) : LPResult K m d :=
  let r := recoverColumns decide (slackColumns A b) 0
  let value := if r.primal then (Elimination.solve A (b - Fin.tail r.point)).map Sum.inl
    else some (.inr (Fin.tail r.point))
  ⟨value, r.queries⟩

/-- **Ordered-Field LP Oracle-to-Witness Theorem (`lp.tex` §2.3–2.4)**:
With a sound marked-subspace feasibility oracle `decide`, `solveLP` makes exactly `m + 1` queries
and returns either an exact primal feasible solution `A *ᵥ x ≤ b` or a normalized
`(rank A + 1)`-sparse Farkas dual certificate `y ≥ 0, Aᵀ *ᵥ y = 0, b ⬝ᵥ y = -1`. -/
theorem solveLP_spec (decide : Presentation K (m + 1) → Bool) (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (oracle : ∀ u, decide u = true ↔ ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x 0) :
    let r := solveLP decide A b
    r.queries.length = m + 1 ∧
    ((∃ x, r.value = some (.inl x) ∧ A *ᵥ x ≤ b) ∨
      ∃ y, r.value = some (.inr y) ∧ 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
        (Finset.univ.filter fun j => y j ≠ 0).card ≤ A.rank + 1) := by
  let r := recoverColumns decide (slackColumns A b) 0
  obtain ⟨hlen, _, hdim, hm, hn, hi, hz⟩ := recoverColumns_spec decide (slackColumns A b) 0 oracle
  change r.point ∈ (if r.primal then primalPresentation A b else dualPresentation A b).denote at hm
  change Module.finrank K ((if r.primal then primalPresentation A b else dualPresentation A b).restrict r.allowed).denote = 1 at hdim
  have hvalue : (solveLP decide A b).value = if r.primal then
      (Elimination.solve A (b - Fin.tail r.point)).map Sum.inl
    else some (Sum.inr (Fin.tail r.point)) := rfl
  refine ⟨hlen, ?_⟩
  cases hp : r.primal with
  | true =>
    left
    have hw : r.point ∈ (primalPresentation A b).denote := by simpa only [hp, ite_true] using hm
    obtain ⟨x, hx, ok⟩ := decodePrimal A b r.point hw hn hi
    exact ⟨x, by rw [hvalue]; simp [hp, hx], ok⟩
  | false =>
    right
    have hw : r.point ∈ (dualPresentation A b).denote := by
      simpa only [hp, Bool.false_eq_true, ite_false] using hm
    have hd : Module.finrank K ((dualPresentation A b).restrict r.allowed).denote = 1 := by
      have sideEq :
          (if r.primal then primalPresentation A b else dualPresentation A b) =
            dualPresentation A b := by simp [hp]
      exact (congrArg (fun side : Presentation K (m + 1) =>
        Module.finrank K (side.restrict r.allowed).denote) sideEq).symm.trans hdim
    exact ⟨Fin.tail r.point, by rw [hvalue]; simp [hp], decodeDual A b r.point r.allowed hw hn hi hz hd⟩

/-- Total service requests across all `m + 1` marked-subspace decisions of `solveLP`. -/
theorem solveLP_service_bound (decide : Presentation K (m + 1) → Bool)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (oracle : ∀ u, decide u = true ↔ ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x 0)
    (calls : Presentation K (m + 1) → Nat) (restarts h : Nat)
    (bounded : ∀ u ∈ (solveLP decide A b).queries, calls u ≤ (restarts + 1) * h) :
    ((solveLP decide A b).queries.map calls).sum ≤ (m + 1) * ((restarts + 1) * h) := by
  have hs := serviceCalls_le calls (solveLP decide A b).queries restarts h bounded
  simpa only [(solveLP_spec decide A b oracle).1] using hs

end LPRecovery

end WitnessAndLP

end CircuitRecovery

end TruthMines.Core.Optimization
