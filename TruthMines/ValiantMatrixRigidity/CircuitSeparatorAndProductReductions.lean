import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Matrix Rigidity, Valiant's Wire-Cut Circuit Separator, and Product Non-Rigidity

This module establishes the foundational pure-kernel linear-algebraic and circuit-theoretic
reductions for **Valiant's Matrix Rigidity Problem** (L. G. Valiant, *Graph-theoretic arguments
in low-level complexity*, MFCS 1977, LNCS 53, pp. 162–176) and **Dvir–Liu product decompositions**
(Z. Dvir and A. Liu, *Fourier and circulant matrices are not rigid*, Theory of Computing 16
(2020), 1–48):

1. **Canonical Rank Factorization & Cardinality**: equivalence between Mathlib's `Matrix.rank L ≤ r`
   over any field `F` and outer-product factorization `L = A * B` through `Fin r`
   (`rank_le_iff_hasFactorRankLe`), subadditivity `(M + N).rank ≤ M.rank + N.rank`, and the finite
   field image bound `|{L * v}| ≤ |F| ^ r` (`card_image_mulVec_le_pow`).
2. **Exact Matrix Rigidity Functional**: `matrixRigidity M r` over any field `F`, characterization
   of upper and strict lower bounds, rank monotonicity, submatrix monotonicity, transpose
   invariance, sum subadditivity, and Dvir–Liu row-sparse matrix-product non-rigidity
   (`dvirLiu_product_matrixRigidity_le`).
3. **Valiant's Bit-Projection DAG Wire-Cut Reduction (MFCS 1977)**: formalization of fan-in-bounded
   acyclic linear circuits (`AcyclicLinearCircuit`), an explicit most-significant-differing-bit
   projection separator (`projUncutBits_strict_drop`, `exists_bitCut_wires_le`) that cuts at most
   `(k * W) / L` wires in any depth-`2 ^ L` DAG to reduce residual path depth below `2 ^ (L - k)`,
   and Valiant's decomposition theorem
   `matrixRigidity C.circuitMatrix ((k * C.wireCount) / L) ≤ outDim * Δ ^ (2 ^ (L - k))`
   (`valiant_linearCircuit_rigidity_bound`, `valiant_circuit_lower_bound_of_matrixRigidity`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.ValiantMatrixRigidity

section RankAndRigidity

/-- Explicit outer-product factorization of a matrix `L : Matrix I J R` through `Fin r`. -/
def HasFactorRankLe {I J R : Type*} [Semiring R] (r : ℕ) (L : Matrix I J R) : Prop :=
  ∃ (A : Matrix I (Fin r) R) (B : Matrix (Fin r) J R), L = A * B

/-- Number of nonzero entries of a matrix `S` over finite index types. -/
def matrixSupportCard {I J R : Type*} [Fintype I] [Fintype J] [Zero R] [DecidableEq R]
    (S : Matrix I J R) : ℕ :=
  ((Finset.univ : Finset (I × J)).filter (fun p => S p.1 p.2 ≠ 0)).card

/-- Hamming distance (number of differing entries) between matrices `M` and `L`. -/
def matrixMismatchCard {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq R]
    (M L : Matrix I J R) : ℕ :=
  ((Finset.univ : Finset (I × J)).filter (fun p => M p.1 p.2 ≠ L p.1 p.2)).card

/-- Row-wise sparsity bound: every row of `S` has at most `s` nonzero entries. -/
def HasRowSparsityLe {I J R : Type*} [Fintype J] [Zero R] [DecidableEq R]
    (s : ℕ) (S : Matrix I J R) : Prop :=
  ∀ i : I, ((Finset.univ : Finset J).filter (fun j => S i j ≠ 0)).card ≤ s

/-- Column-wise sparsity bound: every column of `S` has at most `s` nonzero entries. -/
def HasColSparsityLe {I J R : Type*} [Fintype I] [Zero R] [DecidableEq R]
    (s : ℕ) (S : Matrix I J R) : Prop :=
  ∀ j : J, ((Finset.univ : Finset I).filter (fun i => S i j ≠ 0)).card ≤ s

/-- Attainable mismatch counts between `M` and matrices of rank at most `r`. -/
def matrixRigiditySet {I J F : Type*} [Fintype I] [Fintype J] [Field F] [DecidableEq F]
    (M : Matrix I J F) (r : ℕ) : Set ℕ :=
  { k : ℕ | ∃ L : Matrix I J F, L.rank ≤ r ∧ matrixMismatchCard M L = k }

/-- Canonical matrix rigidity `R_M^F(r)`: minimum number of entries of `M` that must be modified
to drop its rank over `F` to at most `r`. -/
noncomputable def matrixRigidity {I J F : Type*} [Fintype I] [Fintype J] [Field F]
    [DecidableEq F] (M : Matrix I J F) (r : ℕ) : ℕ :=
  sInf (matrixRigiditySet M r)

theorem hasFactorRankLe_zero {I J R : Type*} [Semiring R] :
    HasFactorRankLe 0 (0 : Matrix I J R) := by
  refine ⟨0, 0, ?_⟩
  ext i j
  simp [Matrix.mul_apply]

theorem hasFactorRankLe_succ {I J R : Type*} [Semiring R] {r : ℕ}
    {L : Matrix I J R} (hL : HasFactorRankLe r L) : HasFactorRankLe (r + 1) L := by
  rcases hL with ⟨A, B, rfl⟩
  refine ⟨Matrix.of (fun i => Fin.lastCases 0 (A i)),
    Matrix.of (fun s j => Fin.lastCases 0 (fun t => B t j) s), ?_⟩
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem hasFactorRankLe_mono {I J R : Type*} [Semiring R] {r r' : ℕ} (h : r ≤ r')
    {L : Matrix I J R} (hL : HasFactorRankLe r L) : HasFactorRankLe r' L := by
  induction h with
  | refl => exact hL
  | step _ ih => exact hasFactorRankLe_succ ih

theorem rank_le_of_hasFactorRankLe {I J F : Type*} [Fintype J] [Field F] {r : ℕ}
    {L : Matrix I J F} (hL : HasFactorRankLe r L) : L.rank ≤ r := by
  rcases hL with ⟨A, B, rfl⟩
  calc
    (A * B).rank ≤ min A.rank B.rank := Matrix.rank_mul_le A B
    _ ≤ B.rank := min_le_right _ _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_height B
    _ = r := Fintype.card_fin r

theorem rank_le_of_factor_through_fintype {I J K F : Type*} [Fintype J] [Fintype K] [Field F]
    (A : Matrix I K F) (B : Matrix K J F) : (A * B).rank ≤ Fintype.card K := by
  calc
    (A * B).rank ≤ min A.rank B.rank := Matrix.rank_mul_le A B
    _ ≤ B.rank := min_le_right _ _
    _ ≤ Fintype.card K := Matrix.rank_le_card_height B

theorem hasFactorRankLe_of_rank_le {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Field F] {r : ℕ} {L : Matrix I J F} (hr : L.rank ≤ r) : HasFactorRankLe r L := by
  classical
  let W : Submodule F (I → F) := LinearMap.range L.mulVecLin
  have hd : Module.finrank F W ≤ r := hr
  let b := Module.finBasis F W
  let colMem : J → W := fun j => ⟨L.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  have hfactor : HasFactorRankLe (Module.finrank F W) L := by
    refine ⟨Matrix.of (fun i s => (b s : I → F) i),
      Matrix.of (fun s j => b.repr (colMem j) s), ?_⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hrepr : ∑ s : Fin (Module.finrank F W), (b.repr (colMem j) s) • b s = colMem j :=
      b.sum_repr (colMem j)
    have hcoe : (↑(∑ s : Fin (Module.finrank F W), (b.repr (colMem j) s) • b s) : I → F) i =
        (colMem j : I → F) i :=
      congrFun (congrArg Subtype.val hrepr) i
    rw [AddSubmonoidClass.coe_finsetSum] at hcoe
    simp only [SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoe
    have hcol : (colMem j : I → F) i = L i j := by
      change L.mulVec (Pi.single j 1) i = L i j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcol, ← hcoe]
    refine Finset.sum_congr rfl ?_
    intro s _
    ring
  exact hasFactorRankLe_mono hd hfactor

theorem rank_le_iff_hasFactorRankLe {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [Field F] {r : ℕ} {L : Matrix I J F} :
    L.rank ≤ r ↔ HasFactorRankLe r L :=
  ⟨hasFactorRankLe_of_rank_le, rank_le_of_hasFactorRankLe⟩

theorem rank_add_le_add {I J F : Type*} [Fintype I] [Fintype J] [Field F]
    (M N : Matrix I J F) : (M + N).rank ≤ M.rank + N.rank := by
  classical
  obtain ⟨AM, BM, hM⟩ := hasFactorRankLe_of_rank_le (le_refl M.rank)
  obtain ⟨AN, BN, hN⟩ := hasFactorRankLe_of_rank_le (le_refl N.rank)
  let A : Matrix I (Fin M.rank ⊕ Fin N.rank) F :=
    Matrix.of (fun i s => Sum.elim (AM i) (AN i) s)
  let B : Matrix (Fin M.rank ⊕ Fin N.rank) J F :=
    Matrix.of (fun s j => Sum.elim (fun u => BM u j) (fun v => BN v j) s)
  have hsum : M + N = A * B := by
    ext i j
    have hMi : M i j = (AM * BM) i j := congrFun (congrFun hM i) j
    have hNi : N i j = (AN * BN) i j := congrFun (congrFun hN i) j
    rw [Matrix.add_apply, hMi, hNi]
    simp [A, B, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hsum]
  calc
    (A * B).rank ≤ Fintype.card (Fin M.rank ⊕ Fin N.rank) :=
      rank_le_of_factor_through_fintype A B
    _ = M.rank + N.rank := by simp

theorem card_image_mulVec_le_pow {I J F α : Type*} [Fintype I] [Fintype J] [Fintype F]
    [DecidableEq I] [DecidableEq J] [DecidableEq F] [Field F]
    (L : Matrix I J F) {r : ℕ} (hr : L.rank ≤ r)
    (S : Finset α) (v : α → (J → F)) :
    (S.image (fun a => L.mulVec (v a))).card ≤ Fintype.card F ^ r := by
  obtain ⟨A, B, rfl⟩ := hasFactorRankLe_of_rank_le hr
  have himg : S.image (fun a => (A * B).mulVec (v a)) =
      (S.image (fun a => B.mulVec (v a))).image (fun w => A.mulVec w) := by
    ext y
    simp [Finset.mem_image, Matrix.mulVec_mulVec]
  rw [himg]
  calc
    ((S.image (fun a => B.mulVec (v a))).image (fun w => A.mulVec w)).card
      ≤ (S.image (fun a => B.mulVec (v a))).card := Finset.card_image_le
    _ ≤ Fintype.card (Fin r → F) := Finset.card_le_univ _
    _ = Fintype.card F ^ r := by simp [Fintype.card_fin]

theorem matrixMismatchCard_eq_support_sub {I J R : Type*} [Fintype I] [Fintype J]
    [AddGroup R] [DecidableEq R] (M L : Matrix I J R) :
    matrixMismatchCard M L = matrixSupportCard (M - L) := by
  unfold matrixMismatchCard matrixSupportCard
  congr 1
  ext p
  simp [sub_ne_zero]

theorem matrixMismatchCard_self {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq R]
    (M : Matrix I J R) : matrixMismatchCard M M = 0 := by
  simp [matrixMismatchCard]

theorem matrixMismatchCard_comm {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq R]
    (M L : Matrix I J R) : matrixMismatchCard M L = matrixMismatchCard L M := by
  unfold matrixMismatchCard
  congr 1
  ext p
  simp [ne_comm]

theorem matrixSupportCard_add_le {I J R : Type*} [Fintype I] [Fintype J] [AddZeroClass R]
    [DecidableEq R] (A B : Matrix I J R) :
    matrixSupportCard (A + B) ≤ matrixSupportCard A + matrixSupportCard B := by
  classical
  unfold matrixSupportCard
  have hsub :
      (Finset.univ : Finset (I × J)).filter (fun p => (A + B) p.1 p.2 ≠ 0) ⊆
        (Finset.univ : Finset (I × J)).filter (fun p => A p.1 p.2 ≠ 0) ∪
          (Finset.univ : Finset (I × J)).filter (fun p => B p.1 p.2 ≠ 0) := by
    intro p hp
    have hp' : (A + B) p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [Matrix.add_apply] at hp'
    rw [Finset.mem_union]
    by_cases hA : A p.1 p.2 = 0
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩)
      intro hB
      exact hp' (by rw [hA, hB, add_zero])
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hA⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

theorem matrixSupportCard_le_card_mul_of_hasRowSparsityLe {I J R : Type*}
    [Fintype I] [Fintype J] [Zero R] [DecidableEq R] {s : ℕ} {S : Matrix I J R}
    (hS : HasRowSparsityLe s S) :
    matrixSupportCard S ≤ Fintype.card I * s := by
  unfold matrixSupportCard
  have hsum :
      ((Finset.univ : Finset (I × J)).filter (fun p => S p.1 p.2 ≠ 0)).card =
        ∑ i : I, ((Finset.univ : Finset J).filter (fun j => S i j ≠ 0)).card := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.card_filter]
  rw [hsum]
  calc
    ∑ i : I, ((Finset.univ : Finset J).filter (fun j => S i j ≠ 0)).card
      ≤ ∑ _i : I, s := Finset.sum_le_sum (fun i _ => hS i)
    _ = Fintype.card I * s := by simp

theorem matrixRigiditySet_nonempty {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) (r : ℕ) :
    (matrixRigiditySet M r).Nonempty := by
  refine ⟨matrixMismatchCard M 0, 0, ?_, rfl⟩
  exact le_trans (rank_le_of_hasFactorRankLe hasFactorRankLe_zero) (Nat.zero_le r)

theorem matrixRigidity_le_of_rank_le {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M L : Matrix I J F) {r : ℕ} (hr : L.rank ≤ r) :
    matrixRigidity M r ≤ matrixMismatchCard M L :=
  Nat.sInf_le ⟨L, hr, rfl⟩

theorem exists_rank_le_matrixMismatchCard_eq_matrixRigidity {I J F : Type*}
    [Fintype I] [Fintype J] [Field F] [DecidableEq F] (M : Matrix I J F) (r : ℕ) :
    ∃ L : Matrix I J F, L.rank ≤ r ∧ matrixMismatchCard M L = matrixRigidity M r :=
  Nat.sInf_mem (matrixRigiditySet_nonempty M r)

theorem matrixRigidity_le_iff {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) (r k : ℕ) :
    matrixRigidity M r ≤ k ↔
      ∃ L : Matrix I J F, L.rank ≤ r ∧ matrixMismatchCard M L ≤ k := by
  constructor
  · intro h
    obtain ⟨L, hr, hcard⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M r
    exact ⟨L, hr, hcard ▸ h⟩
  · rintro ⟨L, hr, hcard⟩
    exact le_trans (matrixRigidity_le_of_rank_le M L hr) hcard

theorem lt_matrixRigidity_iff {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) (r s : ℕ) :
    s < matrixRigidity M r ↔
      ∀ L : Matrix I J F, L.rank ≤ r → s < matrixMismatchCard M L := by
  constructor
  · intro hs L hr
    exact lt_of_lt_of_le hs (matrixRigidity_le_of_rank_le M L hr)
  · intro hall
    obtain ⟨L, hr, hcard⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M r
    rw [← hcard]
    exact hall L hr

theorem matrixRigidity_anti {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) {r r' : ℕ} (h : r ≤ r') :
    matrixRigidity M r' ≤ matrixRigidity M r := by
  obtain ⟨L, hr, hcard⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M r
  rw [← hcard]
  exact matrixRigidity_le_of_rank_le M L (le_trans hr h)

theorem matrixRigidity_zero_eq_support {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) :
    matrixRigidity M 0 = matrixSupportCard M := by
  classical
  apply le_antisymm
  · have hzero : (0 : Matrix I J F).rank ≤ 0 :=
      rank_le_of_hasFactorRankLe hasFactorRankLe_zero
    calc
      matrixRigidity M 0 ≤ matrixMismatchCard M 0 :=
        matrixRigidity_le_of_rank_le M 0 hzero
      _ = matrixSupportCard M := by simp [matrixMismatchCard_eq_support_sub]
  · obtain ⟨L, hr, hcard⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M 0
    obtain ⟨A, B, rfl⟩ := hasFactorRankLe_of_rank_le hr
    have hAB : A * B = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    rw [← hcard, hAB, matrixMismatchCard_eq_support_sub, sub_zero]

theorem matrixRigidity_eq_zero_iff_rank_le {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) (r : ℕ) :
    matrixRigidity M r = 0 ↔ M.rank ≤ r := by
  constructor
  · intro h
    obtain ⟨L, hr, hcard⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M r
    rw [h] at hcard
    have hML : M = L := by
      ext i j
      by_contra hij
      have hmem : (i, j) ∈ (Finset.univ : Finset (I × J)).filter (fun p => M p.1 p.2 ≠ L p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hpos : 0 < matrixMismatchCard M L := Finset.card_pos.mpr ⟨(i, j), hmem⟩
      omega
    exact hML ▸ hr
  · intro hr
    have hle := matrixRigidity_le_of_rank_le M M hr
    rw [matrixMismatchCard_self] at hle
    exact Nat.eq_zero_of_le_zero hle

theorem matrixRigidity_submatrix_le {I J I' J' F : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    [Field F] [DecidableEq F] (M : Matrix I J F)
    (eI : I' → I) (eJ : J' → J) (heI : Function.Injective eI) (heJ : Function.Injective eJ)
    (r : ℕ) :
    matrixRigidity (M.submatrix eI eJ) r ≤ matrixRigidity M r := by
  obtain ⟨L, hr, hcard⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M r
  rw [← hcard]
  have hr' : (L.submatrix eI eJ).rank ≤ r :=
    le_trans (Matrix.rank_submatrix_le L eI eJ) hr
  refine le_trans (matrixRigidity_le_of_rank_le (M.submatrix eI eJ) (L.submatrix eI eJ) hr') ?_
  unfold matrixMismatchCard
  refine Finset.card_le_card_of_injOn (fun p : I' × J' => (eI p.1, eJ p.2)) ?_ ?_
  · intro p hp
    have hp' : M (eI p.1) (eJ p.2) ≠ L (eI p.1) (eJ p.2) :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩)
  · intro p _ q _ hpq
    exact Prod.ext (heI (congrArg Prod.fst hpq)) (heJ (congrArg Prod.snd hpq))

private theorem matrixRigidity_transpose_le {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) (r : ℕ) :
    matrixRigidity Mᵀ r ≤ matrixRigidity M r := by
  obtain ⟨L, hr, hcard⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M r
  rw [← hcard]
  have hrT : Lᵀ.rank ≤ r := by rwa [Matrix.rank_transpose]
  refine le_trans (matrixRigidity_le_of_rank_le Mᵀ Lᵀ hrT) ?_
  unfold matrixMismatchCard
  refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
  · intro p hp
    have hp' : M p.2 p.1 ≠ L p.2 p.1 :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩)
  · intro p _ q _ hpq
    exact Prod.swap_injective hpq

theorem matrixRigidity_transpose {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M : Matrix I J F) (r : ℕ) :
    matrixRigidity Mᵀ r = matrixRigidity M r :=
  le_antisymm (matrixRigidity_transpose_le M r) (matrixRigidity_transpose_le Mᵀ r)

theorem matrixRigidity_add_le {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] [DecidableEq F] (M N : Matrix I J F) (rM rN : ℕ) :
    matrixRigidity (M + N) (rM + rN) ≤ matrixRigidity M rM + matrixRigidity N rN := by
  obtain ⟨LM, hrM, hcardM⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity M rM
  obtain ⟨LN, hrN, hcardN⟩ := exists_rank_le_matrixMismatchCard_eq_matrixRigidity N rN
  rw [← hcardM, ← hcardN]
  have hr : (LM + LN).rank ≤ rM + rN :=
    le_trans (rank_add_le_add LM LN) (Nat.add_le_add hrM hrN)
  refine le_trans (matrixRigidity_le_of_rank_le (M + N) (LM + LN) hr) ?_
  rw [matrixMismatchCard_eq_support_sub, matrixMismatchCard_eq_support_sub,
    matrixMismatchCard_eq_support_sub]
  have hsub : M + N - (LM + LN) = (M - LM) + (N - LN) := by abel
  rw [hsub]
  exact matrixSupportCard_add_le (M - LM) (N - LN)

/-- Row-sparsity is submultiplicative under matrix multiplication. -/
theorem hasRowSparsityLe_mul {I K J R : Type*} [Fintype K] [Fintype J] [DecidableEq K]
    [DecidableEq J] [Semiring R] [DecidableEq R]
    {s t : ℕ} {S : Matrix I K R} {T : Matrix K J R}
    (hS : HasRowSparsityLe s S) (hT : HasRowSparsityLe t T) :
    HasRowSparsityLe (s * t) (S * T) := by
  intro i
  let Ki : Finset K := (Finset.univ : Finset K).filter (fun k => S i k ≠ 0)
  have hsub :
      (Finset.univ : Finset J).filter (fun j => (S * T) i j ≠ 0) ⊆
        Ki.biUnion (fun k => (Finset.univ : Finset J).filter (fun j => T k j ≠ 0)) := by
    intro j hj
    have hne : ∑ k : K, S i k * T k j ≠ 0 := by
      simpa [Matrix.mul_apply] using (Finset.mem_filter.mp hj).2
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact Finset.mem_biUnion.mpr ⟨k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, left_ne_zero_of_mul hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, right_ne_zero_of_mul hk⟩⟩
  calc
    ((Finset.univ : Finset J).filter (fun j => (S * T) i j ≠ 0)).card
      ≤ (Ki.biUnion (fun k => (Finset.univ : Finset J).filter (fun j => T k j ≠ 0))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Ki, ((Finset.univ : Finset J).filter (fun j => T k j ≠ 0)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Ki, t := Finset.sum_le_sum (fun k _ => hT k)
    _ = Ki.card * t := by simp
    _ ≤ s * t := Nat.mul_le_mul_right t (hS i)

/-- **Dvir–Liu Matrix-Product Non-Rigidity Bound** (Dvir–Liu, *Theory of Computing* 16 (2020)):
if `M = LM + SM` with `LM.rank ≤ rM` and `HasRowSparsityLe sM SM`, and `N = LN + SN`
with `LN.rank ≤ rN` and `HasRowSparsityLe sN SN`, then
`matrixRigidity (M * N) (rM + rN) ≤ |I| * (sM * sN)`. -/
theorem dvirLiu_product_matrixRigidity_le {I K J F : Type*}
    [Fintype I] [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]
    [Field F] [DecidableEq F]
    {M LM SM : Matrix I K F} {N LN SN : Matrix K J F}
    {rM rN sM sN : ℕ}
    (hM : M = LM + SM) (hN : N = LN + SN)
    (hrM : LM.rank ≤ rM) (hrN : LN.rank ≤ rN)
    (hsM : HasRowSparsityLe sM SM) (hsN : HasRowSparsityLe sN SN) :
    matrixRigidity (M * N) (rM + rN) ≤ Fintype.card I * (sM * sN) := by
  let L : Matrix I J F := LM * N + SM * LN
  have hrankLM : (LM * N).rank ≤ rM :=
    le_trans (le_trans (Matrix.rank_mul_le LM N) (min_le_left _ _)) hrM
  have hrankLN : (SM * LN).rank ≤ rN :=
    le_trans (le_trans (Matrix.rank_mul_le SM LN) (min_le_right _ _)) hrN
  have hrankL : L.rank ≤ rM + rN :=
    le_trans (rank_add_le_add (LM * N) (SM * LN)) (Nat.add_le_add hrankLM hrankLN)
  have hdiff : M * N - L = SM * SN := by
    dsimp [L]
    rw [hM, hN, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  calc
    matrixRigidity (M * N) (rM + rN) ≤ matrixMismatchCard (M * N) L :=
      matrixRigidity_le_of_rank_le (M * N) L hrankL
    _ = matrixSupportCard (SM * SN) := by
        rw [matrixMismatchCard_eq_support_sub, hdiff]
    _ ≤ Fintype.card I * (sM * sN) :=
        matrixSupportCard_le_card_mul_of_hasRowSparsityLe (hasRowSparsityLe_mul hsM hsN)

end RankAndRigidity

section ValiantCircuitReduction

/-- A topologically ordered acyclic linear circuit over `F` with `inDim` inputs,
`gateDim` internal linear gates, and `outDim` designated output gates. -/
structure AcyclicLinearCircuit (F : Type*) [Field F] (inDim outDim gateDim : ℕ) where
  inputWeight : Fin gateDim → Fin inDim → F
  gateWeight : Fin gateDim → Fin gateDim → F
  acyclic : ∀ u v : Fin gateDim, u.val ≤ v.val → gateWeight u v = 0
  outputGate : Fin outDim → Fin gateDim

namespace AcyclicLinearCircuit

variable {F : Type*} [Field F] {inDim outDim gateDim : ℕ}

/-- Total fan-in (nonzero input wires plus nonzero gate-to-gate wires) entering gate `u`. -/
def fanInAt [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (u : Fin gateDim) : ℕ :=
  ((Finset.univ : Finset (Fin inDim)).filter (fun j => C.inputWeight u j ≠ 0)).card +
    ((Finset.univ : Finset (Fin gateDim)).filter (fun v => C.gateWeight u v ≠ 0)).card

/-- Uniform fan-in bound `Δ` across all gates of `C`. -/
def HasFanInLe [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim) (Δ : ℕ) : Prop :=
  ∀ u : Fin gateDim, C.fanInAt u ≤ Δ

/-- Set of active internal gate-to-gate wires `(u, v)` (`gateWeight u v ≠ 0`). -/
def activeWires [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    Finset (Fin gateDim × Fin gateDim) :=
  (Finset.univ : Finset (Fin gateDim × Fin gateDim)).filter
    (fun e => C.gateWeight e.1 e.2 ≠ 0)

/-- Number of active internal gate-to-gate wires in `C`. -/
def wireCount [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim) : ℕ :=
  C.activeWires.card

/-- Step-`t` unfolded gate-to-input matrix of `C`. -/
def evalStep (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    ℕ → Matrix (Fin gateDim) (Fin inDim) F
  | 0 => 0
  | t + 1 => Matrix.of (fun u j =>
      C.inputWeight u j + ∑ v : Fin gateDim, C.gateWeight u v * evalStep C t v j)

/-- Full gate-to-input matrix computed by `C`. -/
def gateMatrix (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    Matrix (Fin gateDim) (Fin inDim) F :=
  C.evalStep gateDim

/-- Output-to-input linear transformation matrix computed by `C`. -/
def circuitMatrix (C : AcyclicLinearCircuit F inDim outDim gateDim) :
    Matrix (Fin outDim) (Fin inDim) F :=
  Matrix.of (fun i j => C.gateMatrix (C.outputGate i) j)

/-- Strict topological depth labeling of range `D`: every active wire `(u, v)` strictly lowers
the depth label (`level v < level u < D`). -/
def HasDepthLabeling (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (D : ℕ) (level : Fin gateDim → ℕ) : Prop :=
  (∀ u : Fin gateDim, level u < D) ∧
    (∀ u v : Fin gateDim, C.gateWeight u v ≠ 0 → level v < level u)

/-- Circuit obtained by deleting (zeroing) a set of internal wires `W`. -/
def cutWires (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (W : Finset (Fin gateDim × Fin gateDim)) : AcyclicLinearCircuit F inDim outDim gateDim where
  inputWeight := C.inputWeight
  gateWeight := fun u v => if (u, v) ∈ W then 0 else C.gateWeight u v
  acyclic := by
    intro u v huv
    split_ifs
    · rfl
    · exact C.acyclic u v huv
  outputGate := C.outputGate

/-- Step-`t` propagation of unit impulses injected at the head of each cut wire `e ∈ W`. -/
def wireImpulseStep (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (W : Finset (Fin gateDim × Fin gateDim)) :
    ℕ → Matrix (Fin gateDim) { e // e ∈ W } F
  | 0 => 0
  | t + 1 => Matrix.of (fun u e =>
      (if u = e.1.1 then (1 : F) else 0) +
        ∑ v : Fin gateDim, (C.cutWires W).gateWeight u v * wireImpulseStep C W t v e)

theorem hasFanInLe_cutWires [DecidableEq F] (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (W : Finset (Fin gateDim × Fin gateDim)) {Δ : ℕ} (hΔ : C.HasFanInLe Δ) :
    (C.cutWires W).HasFanInLe Δ := by
  intro u
  refine le_trans ?_ (hΔ u)
  unfold fanInAt cutWires
  dsimp
  refine Nat.add_le_add_left (Finset.card_le_card ?_) _
  intro v hv
  have hv' : (if (u, v) ∈ W then (0 : F) else C.gateWeight u v) ≠ 0 :=
    (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
  intro hzero
  simp [hzero] at hv'

theorem evalStep_stabilizes_of_depth (C : AcyclicLinearCircuit F inDim outDim gateDim)
    {level : Fin gateDim → ℕ}
    (hstep : ∀ u v : Fin gateDim, C.gateWeight u v ≠ 0 → level v < level u) :
    ∀ (m : ℕ) (u : Fin gateDim), level u ≤ m →
      ∀ {t t' : ℕ}, level u < t → level u < t' →
        ∀ j : Fin inDim, C.evalStep t u j = C.evalStep t' u j := by
  intro m
  induction m with
  | zero =>
      intro u hu t t' ht ht' j
      cases t with
      | zero => omega
      | succ t =>
          cases t' with
          | zero => omega
          | succ t' =>
              simp only [evalStep, Matrix.of_apply]
              congr 1
              refine Finset.sum_congr rfl ?_
              intro v _
              by_cases hw : C.gateWeight u v = 0
              · simp [hw]
              · exfalso
                have := hstep u v hw
                omega
  | succ m ih =>
      intro u hu t t' ht ht' j
      by_cases hum : level u ≤ m
      · exact ih u hum ht ht' j
      · cases t with
        | zero => omega
        | succ t =>
            cases t' with
            | zero => omega
            | succ t' =>
                simp only [evalStep, Matrix.of_apply]
                congr 1
                refine Finset.sum_congr rfl ?_
                intro v _
                by_cases hw : C.gateWeight u v = 0
                · simp [hw]
                · have hlt : level v < level u := hstep u v hw
                  have hvm : level v ≤ m := by omega
                  rw [ih v hvm (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp ht))
                    (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp ht')) j]

theorem gateMatrix_fixedPoint (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (u : Fin gateDim) (j : Fin inDim) :
    C.gateMatrix u j = C.inputWeight u j + ∑ v, C.gateWeight u v * C.gateMatrix v j := by
  have hstep : ∀ w v : Fin gateDim, C.gateWeight w v ≠ 0 → v.val < w.val := by
    intro w v hw
    by_contra hge
    exact hw (C.acyclic w v (Nat.not_lt.mp hge))
  unfold gateMatrix
  rw [evalStep_stabilizes_of_depth C hstep u.val u (le_refl _)
    u.isLt (lt_trans u.isLt (Nat.lt_succ_self gateDim)) j]
  simp only [evalStep, Matrix.of_apply]

theorem gateMatrix_eq_evalStep_of_depthLabeling (C : AcyclicLinearCircuit F inDim outDim gateDim)
    {D : ℕ} {level : Fin gateDim → ℕ} (hD : C.HasDepthLabeling D level) :
    C.gateMatrix = C.evalStep D := by
  ext u j
  have hind : ∀ (m : ℕ) (w : Fin gateDim), level w ≤ m →
      C.gateMatrix w j = C.evalStep D w j := by
    intro m
    induction m with
    | zero =>
        intro w hw
        have hpos : level w < D := hD.1 w
        cases D with
        | zero => omega
        | succ D' =>
            rw [C.gateMatrix_fixedPoint w j]
            simp only [evalStep, Matrix.of_apply]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro v _
            by_cases hgw : C.gateWeight w v = 0
            · simp [hgw]
            · exfalso
              have := hD.2 w v hgw
              omega
    | succ m ih =>
        intro w hw
        by_cases hwm : level w ≤ m
        · exact ih w hwm
        · have hpos : level w < D := hD.1 w
          cases D with
          | zero => omega
          | succ D' =>
              have hstab := evalStep_stabilizes_of_depth C hD.2 (level w) w (le_refl _)
                hpos (lt_trans hpos (Nat.lt_succ_self _)) j
              have hfpD : C.evalStep (D' + 1) w j =
                  C.inputWeight w j + ∑ v, C.gateWeight w v * C.evalStep (D' + 1) v j := by
                rw [hstab]
                rfl
              rw [C.gateMatrix_fixedPoint w j, hfpD]
              congr 1
              refine Finset.sum_congr rfl ?_
              intro v _
              by_cases hgw : C.gateWeight w v = 0
              · simp [hgw]
              · have hlt : level v < level w := hD.2 w v hgw
                have hvm : level v ≤ m := by omega
                rw [ih v hvm]
  exact hind (level u) u (le_refl _)

theorem hasRowSparsityLe_evalStep [DecidableEq F]
    (C : AcyclicLinearCircuit F inDim outDim gateDim)
    {Δ : ℕ} (hpos : 1 ≤ Δ) (hΔ : C.HasFanInLe Δ) :
    ∀ t : ℕ, HasRowSparsityLe (Δ ^ t) (C.evalStep t) := by
  intro t
  induction t with
  | zero =>
      intro u
      simp [evalStep]
  | succ t ih =>
      intro u
      let Jin : Finset (Fin inDim) :=
        (Finset.univ : Finset (Fin inDim)).filter (fun j => C.inputWeight u j ≠ 0)
      let Vact : Finset (Fin gateDim) :=
        (Finset.univ : Finset (Fin gateDim)).filter (fun v => C.gateWeight u v ≠ 0)
      have hsub :
          (Finset.univ : Finset (Fin inDim)).filter
            (fun j => C.evalStep (t + 1) u j ≠ 0) ⊆
            Jin ∪ Vact.biUnion (fun v =>
              (Finset.univ : Finset (Fin inDim)).filter
                (fun j => C.evalStep t v j ≠ 0)) := by
        intro j hj
        have hne : C.inputWeight u j + ∑ v, C.gateWeight u v * C.evalStep t v j ≠ 0 := by
          simpa [evalStep] using (Finset.mem_filter.mp hj).2
        rw [Finset.mem_union, Finset.mem_biUnion]
        by_contra h
        push Not at h
        have hin0 : C.inputWeight u j = 0 := by
          by_contra hne_in
          exact h.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_in⟩)
        have hsum0 : ∑ v : Fin gateDim, C.gateWeight u v * C.evalStep t v j = 0 := by
          refine Finset.sum_eq_zero ?_
          intro v _
          by_cases hw : C.gateWeight u v = 0
          · simp [hw]
          · have hv_mem : v ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hw⟩
            have hev0 : C.evalStep t v j = 0 := by
              by_contra hne_ev
              exact h.2 v hv_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_ev⟩)
            simp [hev0]
        exact hne (by rw [hin0, hsum0, add_zero])
      have hpow : 1 ≤ Δ ^ t := Nat.one_le_pow t Δ hpos
      calc
        ((Finset.univ : Finset (Fin inDim)).filter
            (fun j => C.evalStep (t + 1) u j ≠ 0)).card
          ≤ (Jin ∪ Vact.biUnion (fun v =>
              (Finset.univ : Finset (Fin inDim)).filter
                (fun j => C.evalStep t v j ≠ 0))).card := Finset.card_le_card hsub
        _ ≤ Jin.card + (Vact.biUnion (fun v =>
              (Finset.univ : Finset (Fin inDim)).filter
                (fun j => C.evalStep t v j ≠ 0))).card := Finset.card_union_le _ _
        _ ≤ Jin.card + ∑ v ∈ Vact,
              ((Finset.univ : Finset (Fin inDim)).filter
                (fun j => C.evalStep t v j ≠ 0)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ Jin.card + ∑ _v ∈ Vact, Δ ^ t :=
            Nat.add_le_add_left (Finset.sum_le_sum (fun v _ => ih v)) _
        _ = Jin.card * 1 + Vact.card * Δ ^ t := by simp
        _ ≤ Jin.card * Δ ^ t + Vact.card * Δ ^ t :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) _
        _ = (Jin.card + Vact.card) * Δ ^ t := by rw [← Nat.add_mul]
        _ ≤ Δ * Δ ^ t := Nat.mul_le_mul_right _ (hΔ u)
        _ = Δ ^ (t + 1) := by rw [pow_succ']

/-- Cutting a wire set `W` changes `C.circuitMatrix` by a matrix of rank at most `W.card`. -/
theorem rank_circuitMatrix_sub_cutWires_le (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (W : Finset (Fin gateDim × Fin gateDim)) :
    (C.circuitMatrix - (C.cutWires W).circuitMatrix).rank ≤ W.card := by
  classical
  let C' := C.cutWires W
  let T : Matrix (Fin gateDim) { e // e ∈ W } F := C.wireImpulseStep W gateDim
  let B : Matrix { e // e ∈ W } (Fin inDim) F :=
    Matrix.of (fun e j => C.gateWeight e.1.1 e.1.2 * C.gateMatrix e.1.2 j)
  have hT_fp : ∀ (u : Fin gateDim) (e : { e // e ∈ W }),
      T u e = (if u = e.1.1 then (1 : F) else 0) + ∑ v, C'.gateWeight u v * T v e := by
    intro u e
    have hstab : ∀ (m : ℕ) (w : Fin gateDim), w.val ≤ m →
        ∀ {t t' : ℕ}, w.val < t → w.val < t' →
          C.wireImpulseStep W t w e = C.wireImpulseStep W t' w e := by
      intro m
      induction m with
      | zero =>
          intro w hw t t' ht ht'
          cases t with
          | zero => omega
          | succ t =>
              cases t' with
              | zero => omega
              | succ t' =>
                  simp only [wireImpulseStep, Matrix.of_apply]
                  congr 1
                  refine Finset.sum_congr rfl ?_
                  intro v _
                  have hge : w.val ≤ v.val := by omega
                  simp [(C.cutWires W).acyclic w v hge]
      | succ m ih =>
          intro w hw t t' ht ht'
          by_cases hwm : w.val ≤ m
          · exact ih w hwm ht ht'
          · cases t with
            | zero => omega
            | succ t =>
                cases t' with
                | zero => omega
                | succ t' =>
                    simp only [wireImpulseStep, Matrix.of_apply]
                    congr 1
                    refine Finset.sum_congr rfl ?_
                    intro v _
                    by_cases hgw : (C.cutWires W).gateWeight w v = 0
                    · simp [hgw]
                    · have hlt : v.val < w.val := by
                        by_contra hge
                        exact hgw ((C.cutWires W).acyclic w v (Nat.not_lt.mp hge))
                      have hvm : v.val ≤ m := by omega
                      rw [ih v hvm (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp ht))
                        (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp ht'))]
    dsimp [T, C']
    rw [hstab u.val u (le_refl _) u.isLt (lt_trans u.isLt (Nat.lt_succ_self _))]
    simp only [wireImpulseStep, Matrix.of_apply]
  have hgate_diff : ∀ (m : ℕ) (u : Fin gateDim), u.val ≤ m →
      ∀ j : Fin inDim, C.gateMatrix u j - C'.gateMatrix u j = (T * B) u j := by
    intro m
    induction m with
    | zero =>
        intro u hu j
        rw [C.gateMatrix_fixedPoint u j, C'.gateMatrix_fixedPoint u j]
        have hsumC : ∑ v, C.gateWeight u v * C.gateMatrix v j = 0 :=
          Finset.sum_eq_zero (fun v _ => by simp [C.acyclic u v (by omega)])
        have hsumC' : ∑ v, C'.gateWeight u v * C'.gateMatrix v j = 0 :=
          Finset.sum_eq_zero (fun v _ => by simp [C'.acyclic u v (by omega)])
        have hTB0 : (T * B) u j = 0 := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_eq_zero ?_
          intro e _
          have hTe : T u e = if u = e.1.1 then 1 else 0 := by
            rw [hT_fp u e]
            have hz : ∑ v, C'.gateWeight u v * T v e = 0 :=
              Finset.sum_eq_zero (fun v _ => by simp [C'.acyclic u v (by omega)])
            rw [hz, add_zero]
          rw [hTe]
          by_cases hue : u = e.1.1
          · have hge : e.1.1.val ≤ e.1.2.val := by
              have : u.val = e.1.1.val := congrArg Fin.val hue
              omega
            simp [hue, B, C.acyclic e.1.1 e.1.2 hge]
          · simp [hue]
        have hin : C'.inputWeight u j = C.inputWeight u j := rfl
        rw [hin, hsumC, hsumC', hTB0]
        ring
    | succ m ih =>
        intro u hu j
        by_cases hum : u.val ≤ m
        · exact ih u hum j
        · rw [C.gateMatrix_fixedPoint u j, C'.gateMatrix_fixedPoint u j]
          have hin : C'.inputWeight u j = C.inputWeight u j := rfl
          rw [hin, add_sub_add_left_eq_sub]
          have hsplit :
              ∑ v, C.gateWeight u v * C.gateMatrix v j -
                ∑ v, C'.gateWeight u v * C'.gateMatrix v j =
              (∑ v : Fin gateDim, (if (u, v) ∈ W then C.gateWeight u v * C.gateMatrix v j else 0)) +
                ∑ v : Fin gateDim, C'.gateWeight u v * (C.gateMatrix v j - C'.gateMatrix v j) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro v _
            change C.gateWeight u v * C.gateMatrix v j -
                (if (u, v) ∈ W then 0 else C.gateWeight u v) * C'.gateMatrix v j =
              (if (u, v) ∈ W then C.gateWeight u v * C.gateMatrix v j else 0) +
                (if (u, v) ∈ W then 0 else C.gateWeight u v) * (C.gateMatrix v j - C'.gateMatrix v j)
            by_cases hmem : (u, v) ∈ W
            · simp [hmem]
            · simp [hmem, mul_sub]
          rw [hsplit]
          have hrec :
              ∑ v : Fin gateDim, C'.gateWeight u v * (C.gateMatrix v j - C'.gateMatrix v j) =
                ∑ v : Fin gateDim, C'.gateWeight u v * (T * B) v j := by
            refine Finset.sum_congr rfl ?_
            intro v _
            by_cases hgw : C'.gateWeight u v = 0
            · simp [hgw]
            · have hlt : v.val < u.val := by
                by_contra hge
                exact hgw (C'.acyclic u v (Nat.not_lt.mp hge))
              have hvm : v.val ≤ m := by omega
              rw [ih v hvm j]
          rw [hrec]
          simp only [Matrix.mul_apply]
          have hTB :
              ∑ e : { e // e ∈ W }, T u e * B e j =
                (∑ e : { e // e ∈ W }, (if u = e.1.1 then (1 : F) else 0) * B e j) +
                  ∑ e : { e // e ∈ W }, (∑ v, C'.gateWeight u v * T v e) * B e j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro e _
            rw [hT_fp u e, add_mul]
          rw [hTB]
          congr 1
          · have hcoe :
                ∑ e : { e // e ∈ W }, (if u = e.1.1 then (1 : F) else 0) * B e j =
                  ∑ p ∈ W, (if u = p.1 then C.gateWeight p.1 p.2 * C.gateMatrix p.2 j else 0) := by
              rw [← Finset.sum_coe_sort W
                (fun p => if u = p.1 then C.gateWeight p.1 p.2 * C.gateMatrix p.2 j else 0)]
              refine Finset.sum_congr rfl ?_
              intro e _
              by_cases hup : u = e.1.1 <;> simp [hup, B]
            rw [hcoe]
            have huniv :
                ∑ p ∈ W, (if u = p.1 then C.gateWeight p.1 p.2 * C.gateMatrix p.2 j else 0) =
                  ∑ p : Fin gateDim × Fin gateDim,
                    (if p ∈ W then (if u = p.1 then C.gateWeight p.1 p.2 * C.gateMatrix p.2 j else 0)
                      else 0) := by
              have hsubW :
                  ∑ p ∈ W, (if u = p.1 then C.gateWeight p.1 p.2 * C.gateMatrix p.2 j else 0) =
                    ∑ p ∈ W, (if p ∈ W then
                      (if u = p.1 then C.gateWeight p.1 p.2 * C.gateMatrix p.2 j else 0) else 0) := by
                refine Finset.sum_congr rfl ?_
                intro p hp
                simp [hp]
              rw [hsubW]
              refine Finset.sum_subset (Finset.subset_univ W) ?_
              intro p _ hp
              simp [hp]
            rw [huniv, Fintype.sum_prod_type]
            have hcollapse :
                (∑ x : Fin gateDim, ∑ y : Fin gateDim,
                    if (x, y) ∈ W then
                      if u = x then C.gateWeight x y * C.gateMatrix y j else 0
                    else 0) =
                  ∑ x : Fin gateDim,
                    if u = x then
                      ∑ y : Fin gateDim,
                        (if (x, y) ∈ W then C.gateWeight x y * C.gateMatrix y j else 0)
                    else 0 := by
              refine Finset.sum_congr rfl ?_
              intro x _
              by_cases hux : u = x <;> simp [hux]
            rw [hcollapse]
            simp
          · trans (∑ v : Fin gateDim, ∑ e : { e // e ∈ W }, C'.gateWeight u v * (T v e * B e j))
            · refine Finset.sum_congr rfl ?_
              intro v _
              rw [Finset.mul_sum]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro e _
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro v _
              ring
  let Tout : Matrix (Fin outDim) { e // e ∈ W } F :=
    Matrix.of (fun i e => T (C.outputGate i) e)
  have hout : C.circuitMatrix - C'.circuitMatrix = Tout * B := by
    ext i j
    simp only [Matrix.sub_apply, circuitMatrix, Matrix.of_apply, Matrix.mul_apply, Tout]
    exact hgate_diff (C.outputGate i).val (C.outputGate i) (le_refl _) j
  rw [hout]
  calc
    (Tout * B).rank ≤ Fintype.card { e // e ∈ W } := rank_le_of_factor_through_fintype Tout B
    _ = W.card := Fintype.card_coe W

/-- General wire-cut decomposition theorem: if cutting a wire set `W` yields a circuit with a
strict depth labeling of range `d`, and every gate of `C` has fan-in at most `Δ ≥ 1`, then
`matrixRigidity C.circuitMatrix W.card ≤ outDim * Δ ^ d`. -/
theorem wireCut_matrixRigidity_le [DecidableEq F]
    (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (W : Finset (Fin gateDim × Fin gateDim))
    {Δ d : ℕ} {level' : Fin gateDim → ℕ}
    (hpos : 1 ≤ Δ) (hΔ : C.HasFanInLe Δ)
    (hd : (C.cutWires W).HasDepthLabeling d level') :
    matrixRigidity C.circuitMatrix W.card ≤ outDim * Δ ^ d := by
  let C' := C.cutWires W
  let L := C.circuitMatrix - C'.circuitMatrix
  have hrank : L.rank ≤ W.card := rank_circuitMatrix_sub_cutWires_le C W
  have hgate_eq : C'.gateMatrix = C'.evalStep d :=
    gateMatrix_eq_evalStep_of_depthLabeling C' hd
  have hrow_gate : HasRowSparsityLe (Δ ^ d) C'.gateMatrix := by
    rw [hgate_eq]
    exact hasRowSparsityLe_evalStep C' hpos (hasFanInLe_cutWires C W hΔ) d
  have hrow_out : HasRowSparsityLe (Δ ^ d) C'.circuitMatrix := by
    intro i
    exact hrow_gate (C'.outputGate i)
  have hsub : C.circuitMatrix - L = C'.circuitMatrix := by
    dsimp [L]
    abel
  calc
    matrixRigidity C.circuitMatrix W.card ≤ matrixMismatchCard C.circuitMatrix L :=
      matrixRigidity_le_of_rank_le C.circuitMatrix L hrank
    _ = matrixSupportCard C'.circuitMatrix := by
        rw [matrixMismatchCard_eq_support_sub, hsub]
    _ ≤ Fintype.card (Fin outDim) * Δ ^ d :=
        matrixSupportCard_le_card_mul_of_hasRowSparsityLe hrow_out
    _ = outDim * Δ ^ d := by rw [Fintype.card_fin]

end AcyclicLinearCircuit

/-! ### Valiant's Bit-Projection DAG Separator -/

/-- Binary digit `i` of a natural number `x`. -/
def natBitAt (x i : ℕ) : ℕ :=
  (x / 2 ^ i) % 2

theorem natBitAt_le_one (x i : ℕ) : natBitAt x i ≤ 1 := by
  unfold natBitAt
  omega

theorem sum_natBitAt_mul_pow : ∀ (L x : ℕ), x < 2 ^ L →
    ∑ i ∈ Finset.range L, natBitAt x i * 2 ^ i = x
  | 0, x, hx => by
      have hx0 : x = 0 := by
        simp at hx
        omega
      simp [hx0]
  | L + 1, x, hx => by
      rw [Finset.sum_range_succ']
      unfold natBitAt
      simp only [pow_zero, Nat.div_one]
      have hdiv : x / 2 < 2 ^ L := by
        rw [pow_succ'] at hx
        omega
      have hrec : ∑ k ∈ Finset.range L, ((x / 2 ^ (k + 1)) % 2) * 2 ^ (k + 1) =
          2 * ∑ k ∈ Finset.range L, natBitAt (x / 2) k * 2 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        unfold natBitAt
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        ring
      rw [hrec, sum_natBitAt_mul_pow L (x / 2) hdiv]
      omega

/-- Set of bit positions `< L` where `x` and `y` have differing binary digits. -/
def diffBitFinset (L x y : ℕ) : Finset (Fin L) :=
  (Finset.univ : Finset (Fin L)).filter (fun i => natBitAt x i.val ≠ natBitAt y i.val)

theorem diffBitFinset_nonempty {L x y : ℕ} (hxy : x ≠ y) (hx : x < 2 ^ L) (hy : y < 2 ^ L) :
    (diffBitFinset L x y).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hxy
  rw [← sum_natBitAt_mul_pow L x hx, ← sum_natBitAt_mul_pow L y hy]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have hnot : (⟨i, hi⟩ : Fin L) ∉ diffBitFinset L x y := by simp [hemp]
  simp only [diffBitFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
  rw [hnot]

/-- Projection of `x` onto the binary digits indexed by `U ⊆ Fin L`, compressed in order. -/
def projBitsOn {L : ℕ} (U : Finset (Fin L)) (x : ℕ) : ℕ :=
  ∑ i ∈ U, natBitAt x i.val * 2 ^ (U.filter (fun j => j < i)).card

theorem projBitsOn_lt_two_pow {L : ℕ} :
    ∀ (U : Finset (Fin L)) (x : ℕ), projBitsOn U x < 2 ^ U.card := by
  intro U
  induction hn : U.card generalizing U with
  | zero =>
      intro x
      have hU : U = ∅ := Finset.card_eq_zero.mp hn
      simp [projBitsOn, hU]
  | succ m ih =>
      intro x
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      let top := U.max' hne
      have htop_mem : top ∈ U := Finset.max'_mem U hne
      let U' := U.erase top
      have hcard' : U'.card = m := by
        rw [Finset.card_erase_of_mem htop_mem, hn]
        omega
      unfold projBitsOn
      rw [← Finset.add_sum_erase U _ htop_mem]
      have hflt_top : U.filter (fun j => j < top) = U' := by
        ext j
        simp only [Finset.mem_filter, U', Finset.mem_erase]
        constructor
        · rintro ⟨hj, hlt⟩
          exact ⟨ne_of_lt hlt, hj⟩
        · rintro ⟨hne_j, hj⟩
          exact ⟨hj, lt_of_le_of_ne (Finset.le_max' U j hj) hne_j⟩
      have hrest :
          ∑ i ∈ U', natBitAt x i.val * 2 ^ (U.filter (fun j => j < i)).card =
            projBitsOn U' x := by
        unfold projBitsOn
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hflt_eq : U.filter (fun j => j < i) = U'.filter (fun j => j < i) := by
          ext j
          simp only [Finset.mem_filter, U', Finset.mem_erase] at hi ⊢
          constructor
          · rintro ⟨hjU, hji⟩
            have hij_top : i ≤ top := Finset.le_max' U i hi.2
            exact ⟨⟨ne_of_lt (lt_of_lt_of_le hji hij_top), hjU⟩, hji⟩
          · rintro ⟨⟨_, hjU⟩, hji⟩
            exact ⟨hjU, hji⟩
        rw [hflt_eq]
      rw [hflt_top, hrest, hcard']
      have hrec := ih U' hcard' x
      have hbit : natBitAt x top.val ≤ 1 := natBitAt_le_one x top.val
      calc
        natBitAt x top.val * 2 ^ m + projBitsOn U' x
          ≤ 1 * 2 ^ m + projBitsOn U' x := Nat.add_le_add_right (Nat.mul_le_mul_right _ hbit) _
        _ < 2 ^ m + 2 ^ m := Nat.add_lt_add_of_le_of_lt (by simp) hrec
        _ = 2 ^ (m + 1) := by ring

/-- At the most significant differing bit `b` of `y < x < 2 ^ L`, `x` has bit `1` and `y` has bit `0`. -/
theorem natBitAt_max_diffBit_of_lt {L x y : ℕ} (hyx : y < x) (hx : x < 2 ^ L) :
    let hne := diffBitFinset_nonempty (ne_of_gt hyx) hx (lt_trans hyx hx)
    let b := (diffBitFinset L x y).max' hne
    natBitAt x b.val = 1 ∧ natBitAt y b.val = 0 ∧
      ∀ i : Fin L, b < i → natBitAt x i.val = natBitAt y i.val := by
  intro hne b
  have hb_mem : b ∈ diffBitFinset L x y := Finset.max'_mem _ hne
  have hhigh : ∀ i : Fin L, b < i → natBitAt x i.val = natBitAt y i.val := by
    intro i hbi
    by_contra hne_i
    have hi_mem : i ∈ diffBitFinset L x y := by simp [diffBitFinset, hne_i]
    exact not_le_of_gt hbi (Finset.le_max' _ i hi_mem)
  have hb_diff : natBitAt x b.val ≠ natBitAt y b.val := by
    simpa [diffBitFinset] using hb_mem
  have hxb_le : natBitAt x b.val ≤ 1 := natBitAt_le_one x b.val
  have hyb_le : natBitAt y b.val ≤ 1 := natBitAt_le_one y b.val
  by_cases hxb : natBitAt x b.val = 1
  · refine ⟨hxb, ?_, hhigh⟩
    omega
  · exfalso
    have hxb0 : natBitAt x b.val = 0 := by omega
    have hyb1 : natBitAt y b.val = 1 := by omega
    let Ulow : Finset (Fin L) := (Finset.univ : Finset (Fin L)).filter (fun j => j < b)
    let Uhigh : Finset (Fin L) := (Finset.univ : Finset (Fin L)).filter (fun j => b < j)
    have hsplit_sum : ∀ z : ℕ,
        ∑ i : Fin L, natBitAt z i.val * 2 ^ i.val =
          (∑ i ∈ Ulow, natBitAt z i.val * 2 ^ i.val) +
            natBitAt z b.val * 2 ^ b.val +
            (∑ i ∈ Uhigh, natBitAt z i.val * 2 ^ i.val) := by
      intro z
      have h1 : (Finset.univ : Finset (Fin L)) = insert b (Ulow ∪ Uhigh) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_filter, true_and, true_iff, Ulow, Uhigh]
        rcases lt_trichotomy i b with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      have hb_not : b ∉ Ulow ∪ Uhigh := by simp [Ulow, Uhigh]
      have hdisj : Disjoint Ulow Uhigh := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Ulow, Uhigh, Finset.mem_filter] at hi1 hi2
        exact lt_asymm hi1.2 hi2.2
      conv_lhs => rw [h1]
      rw [Finset.sum_insert hb_not, Finset.sum_union hdisj]
      ring
    have hx_eq : x = ∑ i : Fin L, natBitAt x i.val * 2 ^ i.val := by
      rw [Fin.sum_univ_eq_sum_range (fun t => natBitAt x t * 2 ^ t), sum_natBitAt_mul_pow L x hx]
    have hy_eq : y = ∑ i : Fin L, natBitAt y i.val * 2 ^ i.val := by
      rw [Fin.sum_univ_eq_sum_range (fun t => natBitAt y t * 2 ^ t),
        sum_natBitAt_mul_pow L y (lt_trans hyx hx)]
    have hhigh_eq :
        ∑ i ∈ Uhigh, natBitAt x i.val * 2 ^ i.val =
          ∑ i ∈ Uhigh, natBitAt y i.val * 2 ^ i.val := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [Uhigh, Finset.mem_filter] at hi
      rw [hhigh i hi.2]
    have hlow_lt : ∑ i ∈ Ulow, natBitAt x i.val * 2 ^ i.val < 2 ^ b.val := by
      have hpeq : ∑ i ∈ Ulow, natBitAt x i.val * 2 ^ i.val = projBitsOn Ulow x := by
        unfold projBitsOn
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hbij : (Ulow.filter (fun j => j < i)).image Fin.val = Finset.range i.val := by
          ext t
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range, Ulow]
          simp only [Ulow, Finset.mem_filter] at hi
          constructor
          · rintro ⟨j, ⟨_, hji⟩, rfl⟩
            exact hji
          · intro hti
            exact ⟨⟨t, lt_trans hti i.isLt⟩, ⟨lt_trans hti hi.2, hti⟩, rfl⟩
        have hci : (Ulow.filter (fun j => j < i)).card = i.val := by
          rw [← Finset.card_range i.val, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]
        rw [hci]
      have hcard_b : Ulow.card = b.val := by
        have hbij : Ulow.image Fin.val = Finset.range b.val := by
          ext t
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range, Ulow]
          constructor
          · rintro ⟨j, hjb, rfl⟩
            exact hjb
          · intro htb
            exact ⟨⟨t, lt_trans htb b.isLt⟩, htb, rfl⟩
        rw [← Finset.card_range b.val, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]
      rw [hpeq, ← hcard_b]
      exact projBitsOn_lt_two_pow Ulow x
    rw [hx_eq, hy_eq, hsplit_sum x, hsplit_sum y, hxb0, hyb1, hhigh_eq] at hyx
    omega

/-- **Valiant's Uncut-Bit Strict Drop Lemma**: if `y < x < 2 ^ L` and their most significant
differing bit `b` is not in the cut set `B`, then `projBitsOn (Finset.univ \ B) y <
projBitsOn (Finset.univ \ B) x`. -/
theorem projUncutBits_strict_drop {L x y : ℕ} (B : Finset (Fin L))
    (hyx : y < x) (hx : x < 2 ^ L)
    (hb_uncut : (diffBitFinset L x y).max'
      (diffBitFinset_nonempty (ne_of_gt hyx) hx (lt_trans hyx hx)) ∉ B) :
    projBitsOn ((Finset.univ : Finset (Fin L)) \ B) y <
      projBitsOn ((Finset.univ : Finset (Fin L)) \ B) x := by
  let hne := diffBitFinset_nonempty (ne_of_gt hyx) hx (lt_trans hyx hx)
  let b := (diffBitFinset L x y).max' hne
  obtain ⟨hxb1, hyb0, hhigh⟩ := natBitAt_max_diffBit_of_lt hyx hx
  change natBitAt x b.val = 1 at hxb1
  change natBitAt y b.val = 0 at hyb0
  let U : Finset (Fin L) := (Finset.univ : Finset (Fin L)) \ B
  have hbU : b ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_uncut⟩
  let Ulow : Finset (Fin L) := U.filter (fun j => j < b)
  let Uhigh : Finset (Fin L) := U.filter (fun j => b < j)
  have hsplit : ∀ z : ℕ,
      projBitsOn U z =
        (∑ i ∈ Ulow, natBitAt z i.val * 2 ^ (U.filter (fun j => j < i)).card) +
          natBitAt z b.val * 2 ^ Ulow.card +
          (∑ i ∈ Uhigh, natBitAt z i.val * 2 ^ (U.filter (fun j => j < i)).card) := by
    intro z
    have hUeq : U = insert b (Ulow ∪ Uhigh) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Ulow, Uhigh]
      constructor
      · intro hi
        rcases lt_trichotomy i b with h | rfl | h
        · exact Or.inr (Or.inl ⟨hi, h⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hi, h⟩)
      · rintro (rfl | ⟨hi, _⟩ | ⟨hi, _⟩)
        · exact hbU
        · exact hi
        · exact hi
    have hb_not : b ∉ Ulow ∪ Uhigh := by simp [Ulow, Uhigh]
    have hdisj : Disjoint Ulow Uhigh := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Ulow, Uhigh, Finset.mem_filter] at hi1 hi2
      exact lt_asymm hi1.2 hi2.2
    let f : Fin L → ℕ := fun i => natBitAt z i.val * 2 ^ (U.filter (fun j => j < i)).card
    have hsumU : ∑ i ∈ U, f i = f b + ((∑ i ∈ Ulow, f i) + (∑ i ∈ Uhigh, f i)) := by
      conv_lhs => rw [hUeq]
      rw [Finset.sum_insert hb_not, Finset.sum_union hdisj]
    change ∑ i ∈ U, f i = _
    rw [hsumU]
    dsimp [f, Ulow]
    ring
  have hhigh_eq :
      ∑ i ∈ Uhigh, natBitAt y i.val * 2 ^ (U.filter (fun j => j < i)).card =
        ∑ i ∈ Uhigh, natBitAt x i.val * 2 ^ (U.filter (fun j => j < i)).card := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Uhigh, Finset.mem_filter] at hi
    rw [hhigh i hi.2]
  have hlow_eq :
      ∑ i ∈ Ulow, natBitAt y i.val * 2 ^ (U.filter (fun j => j < i)).card =
        projBitsOn Ulow y := by
    unfold projBitsOn
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hflt_eq : U.filter (fun j => j < i) = Ulow.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_filter, Ulow] at hi ⊢
      constructor
      · rintro ⟨hjU, hji⟩
        exact ⟨⟨hjU, lt_trans hji hi.2⟩, hji⟩
      · rintro ⟨⟨hjU, _⟩, hji⟩
        exact ⟨hjU, hji⟩
    rw [hflt_eq]
  have hlow_lt : projBitsOn Ulow y < 2 ^ Ulow.card := projBitsOn_lt_two_pow Ulow y
  rw [hsplit y, hsplit x, hyb0, hxb1, hhigh_eq, hlow_eq]
  omega

/-- Averaging over `k`-element bit-position subsets selects a bit-cut `B ⊆ Fin L` of size `k`
hitting at most `(k * E.card) / L` labeled items in `E`. -/
theorem exists_bitCut_wires_le {α : Type*} [DecidableEq α] {L k : ℕ}
    (hL : 1 ≤ L) (hk : k ≤ L) (E : Finset α) (bitOf : α → Fin L) :
    ∃ B : Finset (Fin L), B.card = k ∧
      (E.filter (fun e => bitOf e ∈ B)).card ≤ (k * E.card) / L := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨∅, by simp, by simp⟩
  · let Pk : Finset (Finset (Fin L)) := (Finset.univ : Finset (Fin L)).powersetCard k
    have hPk_card : Pk.card = L.choose k := by simp [Pk]
    have hPk_ne : Pk.Nonempty := Finset.card_pos.mp (by rw [hPk_card]; exact Nat.choose_pos hk)
    have hfiber : ∀ b : Fin L,
        (Pk.filter (fun B => b ∈ B)).card * L = k * L.choose k := by
      intro b
      let S : Finset (Fin L) := (Finset.univ : Finset (Fin L)).erase b
      have hS_card : S.card = L - 1 := by simp [S]
      have hbij_card : (Pk.filter (fun B => b ∈ B)).card = (S.powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun B _ => B.erase b) ?hmem ?hinj ?hsurj
        · intro B hB
          simp only [Finset.mem_filter, Pk, Finset.mem_powersetCard] at hB
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_erase] at hx
            exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ x⟩
          · rw [Finset.card_erase_of_mem hB.2, hB.1.2]
        · intro B₁ hB₁ B₂ hB₂ hEq
          simp only [Finset.mem_filter] at hB₁ hB₂
          rw [← Finset.insert_erase hB₁.2, hEq, Finset.insert_erase hB₂.2]
        · intro C hC
          rw [Finset.mem_powersetCard] at hC
          have hbC : b ∉ C := by
            intro hmem
            have := hC.1 hmem
            simp [S] at this
          refine ⟨insert b C, ?_, Finset.erase_insert hbC⟩
          simp only [Finset.mem_filter, Pk, Finset.mem_powersetCard, Finset.mem_insert,
            true_or, and_true]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_insert_of_notMem hbC, hC.2]
          omega
      rw [hbij_card, Finset.card_powersetCard, hS_card]
      cases L with
      | zero => omega
      | succ L' =>
          cases k with
          | zero => omega
          | succ k' =>
              simp only [Nat.add_sub_cancel]
              have hid := Nat.add_one_mul_choose_eq L' k'
              linarith
    have hsum :
        ∑ B ∈ Pk, (E.filter (fun e => bitOf e ∈ B)).card * L =
          (k * E.card) * Pk.card := by
      have hswap :
          ∑ B ∈ Pk, (E.filter (fun e => bitOf e ∈ B)).card * L =
            ∑ e ∈ E, (Pk.filter (fun B => bitOf e ∈ B)).card * L := by
        simp only [Finset.card_filter, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hswap]
      calc
        ∑ e ∈ E, (Pk.filter (fun B => bitOf e ∈ B)).card * L
          = ∑ _e ∈ E, k * L.choose k := Finset.sum_congr rfl (fun e _ => hfiber (bitOf e))
        _ = E.card * (k * L.choose k) := by simp
        _ = (k * E.card) * Pk.card := by rw [hPk_card]; ring
    by_contra hnone
    push Not at hnone
    have hgt :
        (k * E.card) * Pk.card < ∑ B ∈ Pk, (E.filter (fun e => bitOf e ∈ B)).card * L := by
      have hterm : ∀ B ∈ Pk, k * E.card < (E.filter (fun e => bitOf e ∈ B)).card * L := by
        intro B hB
        have hdiv := hnone B (Finset.mem_powersetCard.mp hB).2
        exact (Nat.div_lt_iff_lt_mul (by omega)).mp hdiv
      calc
        (k * E.card) * Pk.card = ∑ _B ∈ Pk, k * E.card := by simp [Nat.mul_comm]
        _ < ∑ B ∈ Pk, (E.filter (fun e => bitOf e ∈ B)).card * L :=
          Finset.sum_lt_sum_of_nonempty hPk_ne hterm
    omega

/-- **Valiant's (MFCS 1977) Unconditional Linear-Circuit Rigidity Bound**:
for any fan-in-`Δ` (`Δ ≥ 1`) acyclic linear circuit `C` over any field `F` admitting a depth
labeling of range `2 ^ L` (`L ≥ 1`), and any `k ≤ L`, cutting at most `(k * C.wireCount) / L`
internal wires reduces residual path depth below `2 ^ (L - k)`, yielding
`matrixRigidity C.circuitMatrix ((k * C.wireCount) / L) ≤ outDim * Δ ^ (2 ^ (L - k))`. -/
theorem valiant_linearCircuit_rigidity_bound {F : Type*} [Field F] [DecidableEq F]
    {inDim outDim gateDim : ℕ}
    (C : AcyclicLinearCircuit F inDim outDim gateDim) {Δ L k : ℕ} {level : Fin gateDim → ℕ}
    (hΔpos : 1 ≤ Δ) (hΔ : C.HasFanInLe Δ)
    (hL : 1 ≤ L) (hk : k ≤ L) (hdepth : C.HasDepthLabeling (2 ^ L) level) :
    matrixRigidity C.circuitMatrix ((k * C.wireCount) / L) ≤
      outDim * Δ ^ (2 ^ (L - k)) := by
  let bitOf : (Fin gateDim × Fin gateDim) → Fin L := fun e =>
    if h : e ∈ C.activeWires then
      have hlt : level e.2 < level e.1 :=
        hdepth.2 e.1 e.2 ((Finset.mem_filter.mp h).2)
      (diffBitFinset L (level e.1) (level e.2)).max'
        (diffBitFinset_nonempty (ne_of_gt hlt) (hdepth.1 e.1)
          (lt_trans hlt (hdepth.1 e.1)))
    else
      ⟨0, by omega⟩
  obtain ⟨B, hBcard, hWcard⟩ := exists_bitCut_wires_le hL hk C.activeWires bitOf
  let W := C.activeWires.filter (fun e => bitOf e ∈ B)
  let U : Finset (Fin L) := (Finset.univ : Finset (Fin L)) \ B
  have hUcard : U.card = L - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
      Fintype.card_fin, hBcard]
  have hres_depth : (C.cutWires W).HasDepthLabeling (2 ^ (L - k))
      (fun u => projBitsOn U (level u)) := by
    refine ⟨?_, ?_⟩
    · intro u
      rw [← hUcard]
      exact projBitsOn_lt_two_pow U (level u)
    · intro u v hgw
      change (if (u, v) ∈ W then (0 : F) else C.gateWeight u v) ≠ 0 at hgw
      have hnotW : (u, v) ∉ W := by
        intro hmem
        have hz : (if (u, v) ∈ W then (0 : F) else C.gateWeight u v) = 0 := by simp [hmem]
        exact hgw hz
      have hgw' : C.gateWeight u v ≠ 0 := by
        have hnz : (if (u, v) ∈ W then (0 : F) else C.gateWeight u v) = C.gateWeight u v := by
          simp [hnotW]
        rwa [hnz] at hgw
      have hact : (u, v) ∈ C.activeWires :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), hgw'⟩
      have hnotB : bitOf (u, v) ∉ B := by
        intro hmemB
        exact hnotW (Finset.mem_filter.mpr ⟨hact, hmemB⟩)
      have hbit_eq : bitOf (u, v) =
          (diffBitFinset L (level u) (level v)).max'
            (diffBitFinset_nonempty (ne_of_gt (hdepth.2 u v hgw'))
              (hdepth.1 u) (lt_trans (hdepth.2 u v hgw') (hdepth.1 u))) := by
        dsimp [bitOf]
        split_ifs
        rfl
      rw [hbit_eq] at hnotB
      exact projUncutBits_strict_drop B (hdepth.2 u v hgw') (hdepth.1 u) hnotB
  exact le_trans (matrixRigidity_anti C.circuitMatrix hWcard)
    (C.wireCut_matrixRigidity_le W hΔpos hΔ hres_depth)

/-- **Contrapositive Circuit Size-Depth Lower Bound from Matrix Rigidity** (Valiant 1977):
if `M : Matrix (Fin outDim) (Fin inDim) F` satisfies `outDim * Δ ^ (2 ^ (L - k)) < matrixRigidity M r`,
then every fan-in-`Δ` acyclic linear circuit of depth `< 2 ^ L` computing `M` must satisfy
`r < (k * C.wireCount) / L`. -/
theorem valiant_circuit_lower_bound_of_matrixRigidity {F : Type*} [Field F] [DecidableEq F]
    {inDim outDim gateDim Δ L k r : ℕ} (M : Matrix (Fin outDim) (Fin inDim) F)
    (hΔpos : 1 ≤ Δ) (hL : 1 ≤ L) (hk : k ≤ L)
    (hrig : outDim * Δ ^ (2 ^ (L - k)) < matrixRigidity M r)
    (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (hmat : C.circuitMatrix = M)
    (hΔ : C.HasFanInLe Δ)
    {level : Fin gateDim → ℕ} (hdepth : C.HasDepthLabeling (2 ^ L) level) :
    r < (k * C.wireCount) / L := by
  by_contra hle
  push Not at hle
  have hbound := valiant_linearCircuit_rigidity_bound C hΔpos hΔ hL hk hdepth
  have hmono := matrixRigidity_anti C.circuitMatrix hle
  rw [hmat] at hbound hmono
  omega

end ValiantCircuitReduction

end TruthMines.ValiantMatrixRigidity
