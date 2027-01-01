module

public import TruthMines.Core.LinearAlgebra.PlaneRotations.Plane
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Givens factorization of the real special orthogonal group

An arbitrary real special orthogonal matrix of dimension n can be
written as the product of at most n(n-1)/2 coordinate plane rotations.
The proof performs actual two-row elimination, retaining previously
fixed orthogonal columns. The determinant fixes the final sign.

See Golub--Van Loan, *Matrix Computations*, §5.2 (Givens QR).
-/

@[expose] public section

noncomputable section

open Matrix

namespace TruthMines.Core.LinearAlgebra.PlaneRotations

variable {n : ℕ}

/-- Euclidean radius of the two entries to be combined. -/
def givensRadius (a b : ℝ) : ℝ := Real.sqrt (a^2+b^2)

/-- Cosine of the real Givens operation taking `(a,b)` to the
nonnegative first coordinate, using the identity for a zero pair. -/
def givensCos (a b : ℝ) : ℝ :=
  if givensRadius a b = 0 then 1 else a / givensRadius a b

/-- Sine of the same Givens operation. -/
def givensSin (a b : ℝ) : ℝ :=
  if givensRadius a b = 0 then 0 else -b / givensRadius a b

theorem givensRadius_sq (a b : ℝ) :
    givensRadius a b ^ 2 = a^2+b^2 := by
  unfold givensRadius
  exact Real.sq_sqrt (by positivity)

private theorem givens_pair_zero {a b : ℝ} (h : givensRadius a b = 0) :
    a = 0 ∧ b = 0 := by
  have hh := givensRadius_sq a b
  rw [h] at hh
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem givensCos_sq_add_givensSin_sq (a b : ℝ) :
    givensCos a b ^ 2 + givensSin a b ^ 2 = 1 := by
  by_cases h : givensRadius a b = 0
  · simp [givensCos, givensSin, h]
  · simp [givensCos, givensSin, h]
    field_simp [h]
    nlinarith [givensRadius_sq a b]

theorem givens_second_zero (a b : ℝ) :
    givensSin a b * a + givensCos a b * b = 0 := by
  by_cases h : givensRadius a b = 0
  · obtain ⟨rfl, rfl⟩ := givens_pair_zero h
    simp [givensCos, givensSin]
  · simp [givensCos, givensSin, h]
    field_simp [h]
    ring

theorem givens_first_nonneg (a b : ℝ) :
    0 ≤ givensCos a b * a - givensSin a b * b := by
  by_cases h : givensRadius a b = 0
  · obtain ⟨rfl, rfl⟩ := givens_pair_zero h
    simp [givensCos, givensSin]
  · simp only [givensCos, givensSin, ite_eq_right h]
    have he : a / givensRadius a b * a - (-b / givensRadius a b) * b =
        (a^2+b^2) / givensRadius a b := by ring
    rw [he]
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- Perform the Givens operation on rows `i,j`, eliminating the
row-`j` entry in column `k`. -/
def eliminateEntry (M : Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  planeRotation i j (givensCos (M i k) (M j k)) (givensSin (M i k) (M j k)) * M

theorem eliminateEntry_mem_SO (M : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : i ≠ j) (k : Fin n) (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    eliminateEntry M i j k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  Submonoid.mul_mem _ (planeRotation_mem_SO h
    (givensCos_sq_add_givensSin_sq (M i k) (M j k))) hM

theorem eliminateEntry_second_zero (M : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : i ≠ j) (k : Fin n) : eliminateEntry M i j k j k = 0 := by
  rw [eliminateEntry, planeRotation_mul_apply h]
  simpa [h.symm] using givens_second_zero (M i k) (M j k)

theorem eliminateEntry_first_nonneg (M : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : i ≠ j) (k : Fin n) : 0 ≤ eliminateEntry M i j k i k := by
  rw [eliminateEntry, planeRotation_mul_apply h]
  simpa using givens_first_nonneg (M i k) (M j k)

theorem eliminateEntry_other_row (M : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : i ≠ j) (k : Fin n) {r : Fin n} (hri : r ≠ i) (hrj : r ≠ j) (c : Fin n) :
    eliminateEntry M i j k r c = M r c := by
  rw [eliminateEntry, planeRotation_mul_apply h]
  simp [hri, hrj]

/-- The first `k` columns of the actual matrix are the corresponding
coordinate basis vectors. -/
def FixedInitialColumns (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∀ d : Fin n, d.val < k → ∀ r : Fin n, M r d = if r = d then 1 else 0

theorem eliminateEntry_fixedInitialColumns (M : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) (c : Fin n) {k : ℕ}
    (hi : k ≤ i.val) (hj : k ≤ j.val) (hM : FixedInitialColumns M k) :
    FixedInitialColumns (eliminateEntry M i j c) k := by
  intro d hd r
  have hid : i ≠ d := by intro e; subst d; omega
  have hjd : j ≠ d := by intro e; subst d; omega
  rw [eliminateEntry, planeRotation_mul_apply hij]
  by_cases hr : r = i
  · subst r
    simp [hid, hjd, hM d hd i, hM d hd j]
  · by_cases hrj : r = j
    · subst r
      simp [hij.symm, hid, hjd, hM d hd i, hM d hd j]
    · simp [hr, hrj, hM d hd r]

/-- Orthogonality is the true column inner-product identity. -/
theorem SO_column_inner (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    ∑ r, M r i * M r j = if i = j then 1 else 0 := by
  have hO : Mᵀ * M = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A:=M)).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A ↦ A i j) hO

private theorem fixedInitialColumns_off (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) {k : Fin n}
    (hF : FixedInitialColumns M k.val) {r : Fin n} (hr : r.val < k.val) :
    M r k = 0 := by
  have hrk : r ≠ k := by intro e; subst r; omega
  have hc := SO_column_inner M hM r k
  have hs : (∑ i, M i r * M i k) = M r k := by
    calc
      (∑ i, M i r * M i k) = ∑ i : Fin n, if i = r then M r k else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : i = r
        · subst i
          simp [hF r hr r]
        · simp [hF r hr i, e]
      _ = M r k := by simp
  rwa [hs, ite_eq_right hrk] at hc

private theorem finish_column (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) {k : Fin n}
    (hF : FixedInitialColumns M k.val) (hdiag : 0 ≤ M k k)
    (hBelow : ∀ r : Fin n, k.val < r.val → M r k = 0) :
    FixedInitialColumns M (k.val+1) := by
  have ho : ∀ r : Fin n, r ≠ k → M r k = 0 := by
    intro r hne
    by_cases hr : r.val < k.val
    · exact fixedInitialColumns_off M hM hF hr
    · have hgt : k.val < r.val := by omega
      exact hBelow r hgt
  have hs : (∑ r, M r k * M r k) = M k k * M k k := by
    calc
      (∑ r, M r k * M r k) = ∑ r : Fin n,
          if r = k then M k k * M k k else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases e : r = k
        · subst r; simp
        · simp [ho r e, e]
      _ = _ := by simp
  have hc := SO_column_inner M hM k k
  rw [hs, ite_eq_left rfl] at hc
  have hk : M k k = 1 := by nlinarith
  intro d hd r
  by_cases hlt : d.val < k.val
  · exact hF d hlt r
  · have e : d = k := by omega
    subst d
    by_cases he : r = k
    · subst r; simp [hk]
    · simp [ho r he, he]


private theorem last_column_identity (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hF : FixedInitialColumns M (n-1)) : M = 1 := by
  let k : Fin n := ⟨n-1, by omega⟩
  have ho : ∀ r : Fin n, r ≠ k → M r k = 0 := by
    intro r hr
    exact fixedInitialColumns_off M hM hF (by
      change r.val < n-1
      have hne : r.val ≠ n-1 := by
        intro h
        exact hr (Fin.ext h)
      omega)
  have he : M = Matrix.diagonal (fun i : Fin n ↦ if i = k then M k k else 1) := by
    ext r j
    by_cases hj : j = k
    · subst j
      by_cases hr : r = k
      · subst r; simp
      · simp [hr, ho r hr]
    · have hlt : j.val < n-1 := by
        have hne : j.val ≠ n-1 := by intro h; exact hj (Fin.ext h)
        omega
      by_cases hr : r = j
      · subst r; simp [hF j hlt j, hj]
      · simp [hF j hlt r, hr]
  have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2
  rw [he, Matrix.det_diagonal] at hd
  have hd' : M k k = 1 := by simpa using hd
  simpa [hd'] using he

/-- An actual unit coordinate-plane rotation. -/
def IsPlaneRotation (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ c s : ℝ, c^2+s^2=1 ∧ A=planeRotation i j c s

private theorem eliminate_column_rows
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (k : Fin n) (hF : FixedInitialColumns M k.val)
    (rows : Finset (Fin n)) (hrows : ∀ i ∈ rows, k.val < i.val) :
    ∃ (l : List (Matrix (Fin n) (Fin n) ℝ)) (N : Matrix (Fin n) (Fin n) ℝ),
      (∀ A ∈ l, IsPlaneRotation A) ∧ l.length = rows.card ∧
      N ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      FixedInitialColumns N k.val ∧ (∀ i ∈ rows, N i k = 0) ∧
      (rows.Nonempty → 0 ≤ N k k) ∧ M = l.prod * N := by
  classical
  induction rows using Finset.induction_on with
  | empty =>
    exact ⟨[], M, by simp, by simp, hM, hF, by simp, by simp, by simp⟩
  | @insert i rows hi ih =>
    have hik : k.val < i.val := hrows i (Finset.mem_insert_self i rows)
    have hki : k ≠ i := by intro h; subst i; omega
    obtain ⟨l, N, hl, hlen, hNSO, hNF, hNzero, _, heq⟩ :=
      ih (fun j hj ↦ hrows j (Finset.mem_insert_of_mem hj))
    let c := givensCos (N k k) (N i k)
    let s := givensSin (N k k) (N i k)
    let R := planeRotation k i c (-s)
    let N' := eliminateEntry N k i k
    have hcs : c^2+s^2=1 := givensCos_sq_add_givensSin_sq _ _
    have hR : IsPlaneRotation R := ⟨k,i,hki,c,-s,by nlinarith,rfl⟩
    have hreq : R * N' = N := by
      change planeRotation k i c (-s) * (planeRotation k i c s * N) = N
      rw [← mul_assoc, planeRotation_mul_inverse hki hcs, one_mul]
    refine ⟨l ++ [R], N', ?_, ?_, eliminateEntry_mem_SO N hki k hNSO,
      eliminateEntry_fixedInitialColumns N hki k le_rfl hik.le hNF, ?_,
      fun _ ↦ eliminateEntry_first_nonneg N hki k, ?_⟩
    · intro A hA
      rcases List.mem_append.mp hA with hA | hA
      · exact hl A hA
      · simp only [List.mem_singleton] at hA
        subst A
        exact hR
    · simp [hlen, Finset.card_insert_of_notMem hi]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact eliminateEntry_second_zero N hki k
      · have hjk : j ≠ k := by
          have := hrows j (Finset.mem_insert_of_mem hj)
          intro h
          subst j
          omega
        have hji : j ≠ i := by intro h; subst j; exact hi hj
        change eliminateEntry N k i k j k = 0
        rw [eliminateEntry_other_row N hki k hjk hji]
        exact hNzero j hj
    · rw [List.prod_append, List.prod_singleton, mul_assoc, hreq]
      exact heq

private theorem eliminate_column
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (k : Fin n) (hk : k.val+1 < n) (hF : FixedInitialColumns M k.val) :
    ∃ (l : List (Matrix (Fin n) (Fin n) ℝ)) (N : Matrix (Fin n) (Fin n) ℝ),
      (∀ A ∈ l, IsPlaneRotation A) ∧ l.length = n-1-k.val ∧
      N ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      FixedInitialColumns N (k.val+1) ∧ M = l.prod * N := by
  let rows := Finset.Ioi k
  have hrows : ∀ i ∈ rows, k.val < i.val := by
    intro i hi
    change k < i
    exact Finset.mem_Ioi.mp hi
  obtain ⟨l, N, hl, hlen, hNSO, hNF, hz, hnn, hEq⟩ :=
    eliminate_column_rows M hM k hF rows hrows
  have hNonempty : rows.Nonempty := by
    refine ⟨⟨k.val+1,hk⟩, ?_⟩
    apply Finset.mem_Ioi.mpr
    change k.val < k.val+1
    omega
  refine ⟨l,N,hl,?_,hNSO,finish_column N hNSO hNF (hnn hNonempty)
    (fun r hr ↦ hz r (Finset.mem_Ioi.mpr hr)),hEq⟩
  simpa [rows, Fin.card_Ioi] using hlen

/-- Givens factorization of any real n-by-n special orthogonal matrix:
at most n(n-1)/2 actual unit coordinate-plane rotations suffice. -/
theorem exists_planeRotation_factorization
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ l : List (Matrix (Fin n) (Fin n) ℝ),
      (∀ A ∈ l, IsPlaneRotation A) ∧ l.length ≤ n*(n-1)/2 ∧ M = l.prod := by
  by_cases hn : n = 0
  · subst n
    refine ⟨[],by simp,by simp,?_⟩
    ext i j
    exact Fin.elim0 i
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hreduce : ∀ k ≤ n-1,
      ∃ (l : List (Matrix (Fin n) (Fin n) ℝ)) (N : Matrix (Fin n) (Fin n) ℝ),
        (∀ A ∈ l, IsPlaneRotation A) ∧ l.length = ∑ i ∈ Finset.range k, (n-1-i) ∧
        N ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧ FixedInitialColumns N k ∧
        M = l.prod * N := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨[],M,by simp,by simp,hM,by intro i hi; omega,by simp⟩
    | succ k ih =>
      obtain ⟨l,N,hl,hlen,hNSO,hNF,hEq⟩ := ih (by omega)
      let r : Fin n := ⟨k, by omega⟩
      obtain ⟨l',N',hl',hlen',hNSO',hNF',hEq'⟩ :=
        eliminate_column N hNSO r (by change k+1<n; omega) hNF
      refine ⟨l++l',N',?_,?_,hNSO',hNF',?_⟩
      · intro A hA
        rcases List.mem_append.mp hA with hA|hA
        · exact hl A hA
        · exact hl' A hA
      · rw [List.length_append, hlen, hlen', Finset.sum_range_succ]
      · rw [List.prod_append,mul_assoc,← hEq']
        exact hEq
  obtain ⟨l,N,hl,hlen,hNSO,hNF,hEq⟩ := hreduce (n-1) le_rfl
  have hLast := last_column_identity hn' N hNSO hNF
  have hsum : (∑ i ∈ Finset.range (n-1), (n-1-i)) = n*(n-1)/2 := by
    calc
      (∑ i ∈ Finset.range (n-1), (n-1-i)) =
          (∑ i ∈ Finset.range (n-1), (n-1-i)) + (n-1-(n-1)) := by simp
      _ = ∑ i ∈ Finset.range n, (n-1-i) := by
        rw [← Finset.sum_range_succ, show n-1+1=n by omega]
      _ = n*(n-1)/2 := by
        rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id]
  refine ⟨l,hl,le_of_eq (hlen.trans hsum),?_⟩
  simpa [hLast] using hEq

/-- Any multiplicatively closed set of real matrices containing all
unit coordinate-plane rotations contains SO(n). -/
theorem SO_le_of_planeRotations
    (S : Submonoid (Matrix (Fin n) (Fin n) ℝ))
    (hS : ∀ (i j : Fin n), i ≠ j → ∀ c s : ℝ,
      c^2+s^2=1 → planeRotation i j c s ∈ S)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : M ∈ S := by
  obtain ⟨l,hl,_,hEq⟩ := exists_planeRotation_factorization M hM
  rw [hEq]
  apply S.list_prod_mem
  intro A hA
  obtain ⟨i,j,hij,c,s,hcs,rfl⟩ := hl A hA
  exact hS i j hij c s hcs

end TruthMines.Core.LinearAlgebra.PlaneRotations

end
