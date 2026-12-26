module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Results.PazMatrixAlgebraLength.Defs

/-!
# Scalar Extension, Block Triangular Reduction, Burnside's Theorem, and Pappacena's Lemma

This module proves the foundational structural reductions for Paz's matrix-algebra length problem
from first principles (zero external axioms):

* **Conjugation & Scalar Extension Invariance** (`subsetLength_conj`,
  `subsetLength_scalarExtend`, `subsetLength_algebraicClosure`): `ℓ(S)` is invariant under
  simultaneous similarity `M ↦ C * M * C⁻¹` and under any field extension `E / F` (in particular
  into `AlgebraicClosure F`), proved via an `F`-linear retraction `E →ₗ[F] F` sending `1 ↦ 1`.
* **Markova's Block Upper-Triangular Reduction** (`subsetLength_reducible_le`): if `S` leaves a
  proper nonzero subspace `W < F^n` (`0 < p < n`, `p + q = n`) invariant, then simultaneous block
  upper-triangularization yields `S_top ⊆ Mat_p(F)` and `S_bot ⊆ Mat_q(F)` satisfying
  `ℓ(S) ≤ ℓ(S_top) + ℓ(S_bot) + 1`.
* **Lomonosov–Rosenthal Proof of Burnside's Theorem** (`burnside_generatedSubalgebra_eq_top`):
  over an algebraically closed field `K` (`n ≥ 1`), any irreducible `S ⊆ Mat_n(K)` generates the
  full matrix algebra `K[S] = Mat_n(K)`.
* **Pappacena's Rank-`r` Finishing Lemma** (`pappacena_finishing_le`): if `F[S] = Mat_n(F)` and
  `wordSpan F S k` contains a matrix of rank `r ≥ 1`, then `ℓ(S) ≤ r * n + n - r + k - 1`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

@[expose] public section

namespace TruthMines.Results.PazMatrixAlgebraLength

section ConjugationAndScalarExtension

variable {F : Type*} [Field F] {n : ℕ}

/-- Simultaneous conjugation `M ↦ C * M * C⁻¹` of a matrix subset `S` along a matrix equivalence
`e : Fin n ≃ Fin m` and an invertible matrix `C` on `Fin m`. -/
def conjReindexMatrix {m : ℕ} (e : Fin n ≃ Fin m)
    (C Cinv : Matrix (Fin m) (Fin m) F) (M : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin m) (Fin m) F :=
  C * Matrix.reindex e e M * Cinv

/-- Simultaneous conjugation `M ↦ C * M * C⁻¹` as an `F`-algebra equivalence when
`C * Cinv = 1` and `Cinv * C = 1`. -/
noncomputable def conjReindexAlgEquiv {m : ℕ} (e : Fin n ≃ Fin m)
    (C Cinv : Matrix (Fin m) (Fin m) F)
    (hMul : C * Cinv = 1) (hRev : Cinv * C = 1) :
    Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin m) (Fin m) F :=
  (Matrix.reindexAlgEquiv F F e).trans
    { toFun := fun M => C * M * Cinv
      invFun := fun N => Cinv * N * C
      left_inv := fun M => by
        simp only [← Matrix.mul_assoc, hRev, one_mul]
        simp only [Matrix.mul_assoc, hRev, mul_one]
      right_inv := fun N => by
        simp only [← Matrix.mul_assoc, hMul, one_mul]
        simp only [Matrix.mul_assoc, hMul, mul_one]
      map_mul' := fun M N => by
        calc
          C * (M * N) * Cinv = C * M * (Cinv * C) * N * Cinv := by
            simp only [Matrix.mul_assoc, hRev, mul_one]
          _ = (C * M * Cinv) * (C * N * Cinv) := by
            simp only [Matrix.mul_assoc]
      map_add' := fun M N => by simp [mul_add, add_mul]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hMul] }

theorem algEquiv_image_exactWordSet {m : ℕ}
    (φ : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin m) (Fin m) F)
    (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    exactWordSet (φ '' S) k = φ '' exactWordSet S k := by
  induction k with
  | zero =>
      ext N
      simp [exactWordSet]
  | succ k ih =>
      ext N
      constructor
      · rintro ⟨B, ⟨A, hA, rfl⟩, W', hW', rfl⟩
        rw [ih] at hW'
        rcases hW' with ⟨W, hW, rfl⟩
        exact ⟨A * W, ⟨A, hA, W, hW, rfl⟩, map_mul φ A W⟩
      · rintro ⟨M, ⟨A, hA, W, hW, rfl⟩, rfl⟩
        rw [map_mul]
        exact ⟨φ A, ⟨A, hA, rfl⟩, φ W, ih.symm ▸ ⟨W, hW, rfl⟩, rfl⟩

theorem algEquiv_image_wordSet {m : ℕ}
    (φ : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin m) (Fin m) F)
    (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    wordSet (φ '' S) k = φ '' wordSet S k := by
  ext N
  constructor
  · rintro ⟨j, hj, hN⟩
    rw [algEquiv_image_exactWordSet φ S j] at hN
    rcases hN with ⟨M, hM, rfl⟩
    exact ⟨M, ⟨j, hj, hM⟩, rfl⟩
  · rintro ⟨M, ⟨j, hj, hM⟩, rfl⟩
    exact ⟨j, hj, (algEquiv_image_exactWordSet φ S j).symm ▸ ⟨M, hM, rfl⟩⟩

theorem subsetLength_algEquiv {m : ℕ}
    (φ : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin m) (Fin m) F)
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    subsetLength F (φ '' S) = subsetLength F S := by
  have hiff : ∀ k : ℕ,
      wordSpan F (φ '' S) k = (generatedSubalgebra F (φ '' S)).toSubmodule ↔
        wordSpan F S k = (generatedSubalgebra F S).toSubmodule := by
    intro k
    have hSpan : wordSpan F (φ '' S) k = Submodule.map φ.toLinearMap (wordSpan F S k) := by
      unfold wordSpan
      rw [algEquiv_image_wordSet φ S k, Submodule.map_span]
      rfl
    have hGen : (generatedSubalgebra F (φ '' S)).toSubmodule =
        Submodule.map φ.toLinearMap (generatedSubalgebra F S).toSubmodule := by
      have hMap : generatedSubalgebra F (φ '' S) =
          (generatedSubalgebra F S).map φ.toAlgHom := by
        unfold generatedSubalgebra
        exact (AlgHom.map_adjoin φ.toAlgHom S).symm
      ext N
      rw [hMap]
      rfl
    rw [hSpan, hGen]
    constructor
    · intro hEq
      ext M
      constructor
      · intro hM
        have hIm : φ M ∈ Submodule.map φ.toLinearMap (wordSpan F S k) := ⟨M, hM, rfl⟩
        rw [hEq] at hIm
        rcases hIm with ⟨M', hM', hφ⟩
        exact φ.injective hφ ▸ hM'
      · intro hM
        have hIm : φ M ∈ Submodule.map φ.toLinearMap (generatedSubalgebra F S).toSubmodule :=
          ⟨M, hM, rfl⟩
        rw [← hEq] at hIm
        rcases hIm with ⟨M', hM', hφ⟩
        exact φ.injective hφ ▸ hM'
    · intro hEq
      rw [hEq]
  simp only [subsetLength, hiff]

/-- Scalar extension of a matrix subset `S ⊆ Mat_n(F)` to `Mat_n(E)` along `algebraMap F E`. -/
def scalarExtendSet (F E : Type*) [Field F] [Field E] [Algebra F E] {m : ℕ}
    (S : Set (Matrix (Fin m) (Fin m) F)) : Set (Matrix (Fin m) (Fin m) E) :=
  (fun M => M.map (algebraMap F E)) '' S

theorem map_algebraMap_exactWordSet (E : Type*) [Field E] [Algebra F E]
    (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    exactWordSet (scalarExtendSet F E S) k =
      (fun M : Matrix (Fin n) (Fin n) F => M.map (algebraMap F E)) '' exactWordSet S k := by
  have hMapOne : (1 : Matrix (Fin n) (Fin n) F).map (algebraMap F E) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hMapMul : ∀ A W : Matrix (Fin n) (Fin n) F,
      (A * W).map (algebraMap F E) = A.map (algebraMap F E) * W.map (algebraMap F E) := by
    intro A W
    ext i j
    simp [Matrix.mul_apply]
  induction k with
  | zero =>
      ext N
      simp only [exactWordSet, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro rfl
        exact ⟨1, rfl, hMapOne⟩
      · rintro ⟨M, rfl, rfl⟩
        exact hMapOne
  | succ k ih =>
      ext N
      constructor
      · rintro ⟨B, ⟨A, hA, rfl⟩, W', hW', rfl⟩
        rw [ih] at hW'
        rcases hW' with ⟨W, hW, rfl⟩
        exact ⟨A * W, ⟨A, hA, W, hW, rfl⟩, hMapMul A W⟩
      · rintro ⟨M, ⟨A, hA, W, hW, rfl⟩, rfl⟩
        show (A * W).map (algebraMap F E) ∈ _
        rw [hMapMul A W]
        exact ⟨A.map (algebraMap F E), ⟨A, hA, rfl⟩, W.map (algebraMap F E),
          ih.symm ▸ ⟨W, hW, rfl⟩, rfl⟩

theorem map_algebraMap_wordSet (E : Type*) [Field E] [Algebra F E]
    (S : Set (Matrix (Fin n) (Fin n) F)) (k : ℕ) :
    wordSet (scalarExtendSet F E S) k =
      (fun M : Matrix (Fin n) (Fin n) F => M.map (algebraMap F E)) '' wordSet S k := by
  ext N
  constructor
  · rintro ⟨j, hj, hN⟩
    rw [map_algebraMap_exactWordSet E S j] at hN
    rcases hN with ⟨M, hM, rfl⟩
    exact ⟨M, ⟨j, hj, hM⟩, rfl⟩
  · rintro ⟨M, ⟨j, hj, hM⟩, rfl⟩
    exact ⟨j, hj, (map_algebraMap_exactWordSet E S j).symm ▸ ⟨M, hM, rfl⟩⟩

/-- Matrix-algebra length `ℓ(S)` is invariant under arbitrary field extensions `E / F`. -/
theorem subsetLength_scalarExtend (E : Type*) [Field E] [Algebra F E]
    (S : Set (Matrix (Fin n) (Fin n) F)) :
    subsetLength E (scalarExtendSet F E S) = subsetLength F S := by
  have hKer : LinearMap.ker (Algebra.linearMap F E) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap F E).injective
  obtain ⟨π, hπ⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective hKer
  have hπAlg : ∀ a : F, π (algebraMap F E a) = a := fun a =>
    LinearMap.congr_fun hπ a
  let πMat : Matrix (Fin n) (Fin n) E →ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun N i j => π (N i j)
      map_add' := fun M N => by
        ext i j
        exact map_add π (M i j) (N i j)
      map_smul' := fun c N => by
        ext i j
        exact π.map_smul c (N i j) }
  have hπMatId : ∀ M : Matrix (Fin n) (Fin n) F, πMat (M.map (algebraMap F E)) = M := by
    intro M
    ext i j
    exact hπAlg (M i j)
  have hπSpan : ∀ k : ℕ, ∀ N ∈ wordSpan E (scalarExtendSet F E S) k,
      πMat N ∈ wordSpan F S k := by
    intro k N hN
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hN
    · intro X hX
      rw [map_algebraMap_wordSet E S k] at hX
      rcases hX with ⟨M, hM, rfl⟩
      rw [hπMatId M]
      exact Submodule.subset_span hM
    · simp only [map_zero, Submodule.zero_mem]
    · intro Xleft Xright _ _ hLeft hRight
      rw [map_add]
      exact Submodule.add_mem _ hLeft hRight
    · intro c X hXspan _
      -- Any `X ∈ wordSpan E (scalarExtendSet F E S) k` is an `E`-linear combination of `F`-matrices,
      -- so `c • X` also maps into `wordSpan F S k` by induction on `X ∈ wordSpan`!
      have hSmul : ∀ d : E, πMat (d • X) ∈ wordSpan F S k := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hXspan
        · intro Y hY d
          rw [map_algebraMap_wordSet E S k] at hY
          rcases hY with ⟨M, hM, rfl⟩
          have hEq : πMat (d • M.map (algebraMap F E)) = (π d) • M := by
            ext i j
            change π (d * algebraMap F E (M i j)) = π d * M i j
            rw [mul_comm d _, ← Algebra.smul_def, π.map_smul, smul_eq_mul, mul_comm]
          rw [hEq]
          exact Submodule.smul_mem _ (π d) (Submodule.subset_span hM)
        · intro d
          simp only [smul_zero, map_zero, Submodule.zero_mem]
        · intro Yleft Yright _ _ hYl hYr d
          rw [smul_add, map_add]
          exact Submodule.add_mem _ (hYl d) (hYr d)
        · intro e Y _ hY d
          rw [smul_smul]
          exact hY (d * e)
      exact hSmul c
  have hMapMem : ∀ k : ℕ, ∀ M ∈ wordSpan F S k,
      M.map (algebraMap F E) ∈ wordSpan E (scalarExtendSet F E S) k := by
    intro k M hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · intro X hX
      refine Submodule.subset_span ?_
      rw [map_algebraMap_wordSet E S k]
      exact ⟨X, hX, rfl⟩
    · have hZero : (0 : Matrix (Fin n) (Fin n) F).map (algebraMap F E) = 0 := by
        ext i j; simp
      rw [hZero]
      exact Submodule.zero_mem _
    · intro Xleft Xright _ _ hLeft hRight
      have hAdd : (Xleft + Xright).map (algebraMap F E) =
          Xleft.map (algebraMap F E) + Xright.map (algebraMap F E) := by
        ext i j; simp
      rw [hAdd]
      exact Submodule.add_mem _ hLeft hRight
    · intro c X _ hX
      have hEq : (c • X).map (algebraMap F E) = (algebraMap F E c) • X.map (algebraMap F E) := by
        ext i j
        change algebraMap F E (c * X i j) = algebraMap F E c * algebraMap F E (X i j)
        exact map_mul (algebraMap F E) c (X i j)
      rw [hEq]
      exact Submodule.smul_mem _ (algebraMap F E c) hX
  have hiff : ∀ k : ℕ,
      wordSpan E (scalarExtendSet F E S) k =
          (generatedSubalgebra E (scalarExtendSet F E S)).toSubmodule ↔
        wordSpan F S k = (generatedSubalgebra F S).toSubmodule := by
    intro k
    constructor
    · intro hEq
      apply le_antisymm (wordSpan_le_generatedSubalgebra F S k)
      rw [← iSup_wordSpan_eq_generatedSubalgebra F S]
      refine iSup_le fun m M hM => ?_
      have hMe : M.map (algebraMap F E) ∈ (generatedSubalgebra E (scalarExtendSet F E S)).toSubmodule :=
        wordSpan_le_generatedSubalgebra E (scalarExtendSet F E S) m (hMapMem m M hM)
      rw [← hEq] at hMe
      have hBack := hπSpan k _ hMe
      rwa [hπMatId M] at hBack
    · intro hEq
      apply wordSpan_eq_generatedSubalgebra_of_succ_le
      refine Submodule.span_le.mpr ?_
      rintro N hN
      rw [map_algebraMap_wordSet E S (k + 1)] at hN
      rcases hN with ⟨M, hM, rfl⟩
      have hMk : M ∈ wordSpan F S k := by
        have hGen : M ∈ (generatedSubalgebra F S).toSubmodule :=
          wordSpan_le_generatedSubalgebra F S (k + 1) (Submodule.subset_span hM)
        rwa [← hEq] at hGen
      exact hMapMem k M hMk
  simp only [subsetLength, hiff]

/-- Reduction of `ℓ(S)` from an arbitrary field `F` to `AlgebraicClosure F`. -/
theorem subsetLength_algebraicClosure (S : Set (Matrix (Fin n) (Fin n) F)) :
    subsetLength (AlgebraicClosure F) (scalarExtendSet F (AlgebraicClosure F) S) =
      subsetLength F S :=
  subsetLength_scalarExtend (AlgebraicClosure F) S

end ConjugationAndScalarExtension
section BlockReductionAndBurnside

variable {F : Type*} [Field F] {n : ℕ}

/-- A subspace `W ≤ (Fin n → F)` is `S`-invariant if `A.mulVec v ∈ W` for all `A ∈ S` and
`v ∈ W`. -/
def IsInvariantSubspace (F : Type*) [Field F] {m : ℕ}
    (S : Set (Matrix (Fin m) (Fin m) F)) (W : Submodule F (Fin m → F)) : Prop :=
  ∀ A ∈ S, ∀ v ∈ W, A.mulVec v ∈ W

/-- A matrix subset `S ⊆ Mat_n(F)` is irreducible when `0` and `F^n` are its only `S`-invariant
subspaces. -/
def IsIrreducibleMatrixSet (F : Type*) [Field F] {m : ℕ}
    (S : Set (Matrix (Fin m) (Fin m) F)) : Prop :=
  ∀ W : Submodule F (Fin m → F), IsInvariantSubspace F S W → W = ⊥ ∨ W = ⊤

/-- Block upper-triangularity of an `n × n` matrix with respect to an index split
`e : Fin p ⊕ Fin q ≃ Fin n`. -/
def IsBlockUpper {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ j : Fin q, ∀ i : Fin p, M (e (Sum.inr j)) (e (Sum.inl i)) = 0

/-- Top-left `p × p` block projection along `e : Fin p ⊕ Fin q ≃ Fin n`. -/
def topBlockProj {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n) :
    Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin p) (Fin p) F where
  toFun M i i' := M (e (Sum.inl i)) (e (Sum.inl i'))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bottom-right `q × q` block projection along `e : Fin p ⊕ Fin q ≃ Fin n`. -/
def botBlockProj {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n) :
    Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin q) (Fin q) F where
  toFun M j j' := M (e (Sum.inr j)) (e (Sum.inr j'))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem isBlockUpper_one {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n) :
    IsBlockUpper e (1 : Matrix (Fin n) (Fin n) F) := by
  intro j i
  have hNe : e (Sum.inr j) ≠ e (Sum.inl i) := fun h => Sum.inr_ne_inl (e.injective h)
  simp [Matrix.one_apply_ne hNe]

@[simp]
theorem topBlockProj_apply {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) F) (i i' : Fin p) :
    topBlockProj e M i i' = M (e (Sum.inl i)) (e (Sum.inl i')) :=
  rfl

@[simp]
theorem botBlockProj_apply {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) F) (j j' : Fin q) :
    botBlockProj e M j j' = M (e (Sum.inr j)) (e (Sum.inr j')) :=
  rfl

theorem isBlockUpper_zero {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n) :
    IsBlockUpper e (0 : Matrix (Fin n) (Fin n) F) := fun _ _ => rfl

theorem isBlockUpper_add {p q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {M N : Matrix (Fin n) (Fin n) F} (hM : IsBlockUpper e M) (hN : IsBlockUpper e N) :
    IsBlockUpper e (M + N) := by
  intro j i
  simp [hM j i, hN j i]

theorem isBlockUpper_sub {p q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {M N : Matrix (Fin n) (Fin n) F} (hM : IsBlockUpper e M) (hN : IsBlockUpper e N) :
    IsBlockUpper e (M - N) := by
  intro j i
  simp [hM j i, hN j i]

theorem isBlockUpper_smul {p q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    (c : F) {M : Matrix (Fin n) (Fin n) F} (hM : IsBlockUpper e M) :
    IsBlockUpper e (c • M) := by
  intro j i
  simp [hM j i]

private theorem sum_fin_split {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n) (f : Fin n → F) :
    (∑ k : Fin n, f k) = (∑ i : Fin p, f (e (Sum.inl i))) + (∑ j : Fin q, f (e (Sum.inr j))) := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]

theorem isBlockUpper_mul {p q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {M N : Matrix (Fin n) (Fin n) F} (hM : IsBlockUpper e M) (hN : IsBlockUpper e N) :
    IsBlockUpper e (M * N) := by
  intro j i
  rw [Matrix.mul_apply, sum_fin_split e]
  have hLeft : (∑ a : Fin p, M (e (Sum.inr j)) (e (Sum.inl a)) * N (e (Sum.inl a)) (e (Sum.inl i))) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [hM j a]
  have hRight : (∑ b : Fin q, M (e (Sum.inr j)) (e (Sum.inr b)) * N (e (Sum.inr b)) (e (Sum.inl i))) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [hN b i]
  rw [hLeft, hRight, add_zero]

theorem topBlockProj_one {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n) :
    topBlockProj e (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i i'
  rw [topBlockProj_apply]
  by_cases h : i = i'
  · subst h; simp
  · have hNe : e (Sum.inl i) ≠ e (Sum.inl i') := fun heq => h (Sum.inl.inj (e.injective heq))
    simp [h, hNe]

theorem botBlockProj_one {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n) :
    botBlockProj e (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext j j'
  rw [botBlockProj_apply]
  by_cases h : j = j'
  · subst h; simp
  · have hNe : e (Sum.inr j) ≠ e (Sum.inr j') := fun heq => h (Sum.inr.inj (e.injective heq))
    simp [h, hNe]

theorem topBlockProj_mul {p q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {M N : Matrix (Fin n) (Fin n) F} (_ : IsBlockUpper e M) (hN : IsBlockUpper e N) :
    topBlockProj e (M * N) = topBlockProj e M * topBlockProj e N := by
  ext i i'
  simp only [topBlockProj_apply, Matrix.mul_apply]
  rw [sum_fin_split e]
  have hRight : (∑ b : Fin q, M (e (Sum.inl i)) (e (Sum.inr b)) * N (e (Sum.inr b)) (e (Sum.inl i'))) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [hN b i']
  rw [hRight, add_zero]

theorem botBlockProj_mul {p q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {M N : Matrix (Fin n) (Fin n) F} (hM : IsBlockUpper e M) (_ : IsBlockUpper e N) :
    botBlockProj e (M * N) = botBlockProj e M * botBlockProj e N := by
  ext j j'
  simp only [botBlockProj_apply, Matrix.mul_apply]
  rw [sum_fin_split e]
  have hLeft : (∑ a : Fin p, M (e (Sum.inr j)) (e (Sum.inl a)) * N (e (Sum.inl a)) (e (Sum.inr j'))) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [hM j a]
  rw [hLeft, zero_add]

theorem mul_eq_zero_of_top_zero_of_bot_zero {p q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {X Y : Matrix (Fin n) (Fin n) F}
    (hXu : IsBlockUpper e X) (hYu : IsBlockUpper e Y)
    (hXtop : topBlockProj e X = 0) (hYbot : botBlockProj e Y = 0) :
    X * Y = 0 := by
  ext r c
  rw [Matrix.mul_apply, sum_fin_split e, Matrix.zero_apply]
  obtain ⟨i | j, rfl⟩ := e.surjective r
  · have hLeft : (∑ a : Fin p, X (e (Sum.inl i)) (e (Sum.inl a)) * Y (e (Sum.inl a)) (c)) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have hZero : X (e (Sum.inl i)) (e (Sum.inl a)) = 0 :=
          congrFun (congrFun hXtop i) a
        simp [hZero]
    obtain ⟨i' | j', rfl⟩ := e.surjective c
    · have hRight : (∑ b : Fin q, X (e (Sum.inl i)) (e (Sum.inr b)) * Y (e (Sum.inr b)) (e (Sum.inl i'))) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [hYu b i']
      rw [hLeft, hRight, add_zero]
    · have hRight : (∑ b : Fin q, X (e (Sum.inl i)) (e (Sum.inr b)) * Y (e (Sum.inr b)) (e (Sum.inr j'))) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have hZero : Y (e (Sum.inr b)) (e (Sum.inr j')) = 0 :=
            congrFun (congrFun hYbot b) j'
          simp [hZero]
      rw [hLeft, hRight, add_zero]
  · have hLeft : (∑ a : Fin p, X (e (Sum.inr j)) (e (Sum.inl a)) * Y (e (Sum.inl a)) c) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hXu j a]
    obtain ⟨i' | j', rfl⟩ := e.surjective c
    · have hRight : (∑ b : Fin q, X (e (Sum.inr j)) (e (Sum.inr b)) * Y (e (Sum.inr b)) (e (Sum.inl i'))) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [hYu b i']
      rw [hLeft, hRight, add_zero]
    · have hRight : (∑ b : Fin q, X (e (Sum.inr j)) (e (Sum.inr b)) * Y (e (Sum.inr b)) (e (Sum.inr j'))) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have hZero : Y (e (Sum.inr b)) (e (Sum.inr j')) = 0 :=
            congrFun (congrFun hYbot b) j'
          simp [hZero]
      rw [hLeft, hRight, add_zero]

theorem subsetLength_blockUpper_le {p q : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (S : Set (Matrix (Fin n) (Fin n) F))
    (hUpper : ∀ A ∈ S, IsBlockUpper e A) :
    subsetLength F S ≤
      subsetLength F (topBlockProj e '' S) + subsetLength F (botBlockProj e '' S) + 1 := by
  let Stop := topBlockProj e '' S
  let Sbot := botBlockProj e '' S
  let ktop := subsetLength F Stop
  let kbot := subsetLength F Sbot
  have hExactUpper : ∀ m : ℕ, ∀ M ∈ exactWordSet S m, IsBlockUpper e M := by
    intro m
    induction m with
    | zero =>
        rintro M rfl
        exact isBlockUpper_one e
    | succ m ih =>
        rintro M ⟨A, hA, W, hW, rfl⟩
        exact isBlockUpper_mul (hUpper A hA) (ih W hW)
  have hSpanUpper : ∀ m : ℕ, ∀ M ∈ wordSpan F S m, IsBlockUpper e M := by
    intro m M hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro X ⟨j, _, hX⟩
      exact hExactUpper j X hX
    · exact isBlockUpper_zero e
    · intro Xl Xr _ _ hl hr
      exact isBlockUpper_add hl hr
    · intro c X _ hX
      exact isBlockUpper_smul c hX
  have hExactTop : ∀ m : ℕ, ∀ M ∈ exactWordSet S m, topBlockProj e M ∈ exactWordSet Stop m := by
    intro m
    induction m with
    | zero =>
        rintro M rfl
        rw [topBlockProj_one e]
        rfl
    | succ m ih =>
        rintro M ⟨A, hA, W, hW, rfl⟩
        rw [topBlockProj_mul (hUpper A hA) (hExactUpper m W hW)]
        exact ⟨topBlockProj e A, ⟨A, hA, rfl⟩, topBlockProj e W, ih W hW, rfl⟩
  have hExactBot : ∀ m : ℕ, ∀ M ∈ exactWordSet S m, botBlockProj e M ∈ exactWordSet Sbot m := by
    intro m
    induction m with
    | zero =>
        rintro M rfl
        rw [botBlockProj_one e]
        rfl
    | succ m ih =>
        rintro M ⟨A, hA, W, hW, rfl⟩
        rw [botBlockProj_mul (hUpper A hA) (hExactUpper m W hW)]
        exact ⟨botBlockProj e A, ⟨A, hA, rfl⟩, botBlockProj e W, ih W hW, rfl⟩
  have hMapTop : ∀ m : ℕ, Submodule.map (topBlockProj e) (wordSpan F S m) = wordSpan F Stop m := by
    intro m
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro M ⟨j, hj, hM⟩
      exact Submodule.subset_span ⟨j, hj, hExactTop j M hM⟩
    · refine Submodule.span_le.mpr ?_
      have hExactLift : ∀ j : ℕ, ∀ P ∈ exactWordSet Stop j,
          ∃ M ∈ exactWordSet S j, topBlockProj e M = P := by
        intro j
        induction j with
        | zero =>
            rintro P rfl
            exact ⟨1, rfl, topBlockProj_one e⟩
        | succ j ih =>
            rintro P ⟨A', ⟨A, hA, rfl⟩, W', hW', rfl⟩
            rcases ih W' hW' with ⟨W, hW, rfl⟩
            refine ⟨A * W, ⟨A, hA, W, hW, rfl⟩, ?_⟩
            exact topBlockProj_mul (hUpper A hA) (hExactUpper j W hW)
      rintro P ⟨j, hj, hP⟩
      rcases hExactLift j P hP with ⟨M, hM, rfl⟩
      exact ⟨M, Submodule.subset_span ⟨j, hj, hM⟩, rfl⟩
  have hMapBot : ∀ m : ℕ, Submodule.map (botBlockProj e) (wordSpan F S m) = wordSpan F Sbot m := by
    intro m
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro M ⟨j, hj, hM⟩
      exact Submodule.subset_span ⟨j, hj, hExactBot j M hM⟩
    · refine Submodule.span_le.mpr ?_
      have hExactLift : ∀ j : ℕ, ∀ Q ∈ exactWordSet Sbot j,
          ∃ M ∈ exactWordSet S j, botBlockProj e M = Q := by
        intro j
        induction j with
        | zero =>
            rintro Q rfl
            exact ⟨1, rfl, botBlockProj_one e⟩
        | succ j ih =>
            rintro Q ⟨A', ⟨A, hA, rfl⟩, W', hW', rfl⟩
            rcases ih W' hW' with ⟨W, hW, rfl⟩
            refine ⟨A * W, ⟨A, hA, W, hW, rfl⟩, ?_⟩
            exact botBlockProj_mul (hUpper A hA) (hExactUpper j W hW)
      rintro Q ⟨j, hj, hQ⟩
      rcases hExactLift j Q hQ with ⟨M, hM, rfl⟩
      exact ⟨M, Submodule.subset_span ⟨j, hj, hM⟩, rfl⟩
  -- Stabilization at `(ktop + kbot + 1) + 1 = (ktop + 1) + (kbot + 1)`:
  rw [subsetLength_le_iff]
  apply wordSpan_eq_generatedSubalgebra_of_succ_le
  refine Submodule.span_le.mpr ?_
  rintro M ⟨j, hj, hM⟩
  rcases lt_or_eq_of_le hj with hlt | rfl
  · exact Submodule.subset_span ⟨j, Nat.lt_succ_iff.mp hlt, hM⟩
  · have hSplitExact : ∀ a b : ℕ, ∀ Z ∈ exactWordSet S (a + b),
        ∃ U ∈ exactWordSet S a, ∃ V ∈ exactWordSet S b, Z = U * V := by
      intro a b
      induction a with
      | zero =>
          intro Z hZ
          rw [Nat.zero_add] at hZ
          exact ⟨1, rfl, Z, hZ, (one_mul Z).symm⟩
      | succ a ih =>
          intro Z hZ
          rw [Nat.succ_add] at hZ
          rcases hZ with ⟨A, hA, W, hW, rfl⟩
          rcases ih W hW with ⟨U, hU, V, hV, rfl⟩
          exact ⟨A * U, ⟨A, hA, U, hU, rfl⟩, V, hV, (Matrix.mul_assoc A U V).symm⟩
    have hSumEq : ktop + kbot + 1 + 1 = (ktop + 1) + (kbot + 1) := by omega
    rw [hSumEq] at hM
    rcases hSplitExact (ktop + 1) (kbot + 1) M hM with ⟨U, hU, V, hV, rfl⟩
    have hUspan : U ∈ wordSpan F S (ktop + 1) := Submodule.subset_span ⟨ktop + 1, le_rfl, hU⟩
    have hVspan : V ∈ wordSpan F S (kbot + 1) := Submodule.subset_span ⟨kbot + 1, le_rfl, hV⟩
    have hTopEq : wordSpan F Stop (ktop + 1) = wordSpan F Stop ktop := by
      have hk := wordSpan_subsetLength_eq F Stop
      exact (le_antisymm (hk ▸ wordSpan_le_generatedSubalgebra F Stop (ktop + 1))
        (wordSpan_mono F Stop (Nat.le_succ ktop)))
    have hBotEq : wordSpan F Sbot (kbot + 1) = wordSpan F Sbot kbot := by
      have hk := wordSpan_subsetLength_eq F Sbot
      exact (le_antisymm (hk ▸ wordSpan_le_generatedSubalgebra F Sbot (kbot + 1))
        (wordSpan_mono F Sbot (Nat.le_succ kbot)))
    have hTopMem : topBlockProj e U ∈ Submodule.map (topBlockProj e) (wordSpan F S ktop) := by
      rw [hMapTop ktop, ← hTopEq, ← hMapTop (ktop + 1)]
      exact ⟨U, hUspan, rfl⟩
    have hBotMem : botBlockProj e V ∈ Submodule.map (botBlockProj e) (wordSpan F S kbot) := by
      rw [hMapBot kbot, ← hBotEq, ← hMapBot (kbot + 1)]
      exact ⟨V, hVspan, rfl⟩
    rcases hTopMem with ⟨X, hX, hXeq⟩
    rcases hBotMem with ⟨Y, hY, hYeq⟩
    have hProdZero : (U - X) * (V - Y) = 0 := by
      apply mul_eq_zero_of_top_zero_of_bot_zero
        (isBlockUpper_sub (hExactUpper _ U hU) (hSpanUpper _ X hX))
        (isBlockUpper_sub (hExactUpper _ V hV) (hSpanUpper _ Y hY))
      · simp [map_sub, hXeq]
      · simp [map_sub, hYeq]
    have hDecomp : U * V = X * V + U * Y - X * Y := by
      have hSubZero : U * V - (X * V + U * Y - X * Y) = 0 := by
        calc
          U * V - (X * V + U * Y - X * Y) = (U - X) * (V - Y) := by
            simp only [sub_mul, mul_sub]
            abel
          _ = 0 := hProdZero
      exact sub_eq_zero.mp hSubZero
    rw [hDecomp]
    have hXV : X * V ∈ wordSpan F S (ktop + kbot + 1) := by
      have h := mul_mem_wordSpan F S hX hVspan
      have hIdx : ktop + (kbot + 1) = ktop + kbot + 1 := by omega
      rwa [hIdx] at h
    have hUY : U * Y ∈ wordSpan F S (ktop + kbot + 1) := by
      have h := mul_mem_wordSpan F S hUspan hY
      have hIdx : (ktop + 1) + kbot = ktop + kbot + 1 := by omega
      rwa [hIdx] at h
    have hXY : X * Y ∈ wordSpan F S (ktop + kbot + 1) :=
      wordSpan_mono F S (Nat.le_succ (ktop + kbot)) (mul_mem_wordSpan F S hX hY)
    exact Submodule.sub_mem _ (Submodule.add_mem _ hXV hUY) hXY

private noncomputable def blockCoordEquivInv {p q : ℕ}
    {W U : Submodule F (Fin n → F)}
    (bW : Module.Basis (Fin p) F W) (bU : Module.Basis (Fin q) F U)
    (e : Fin p ⊕ Fin q ≃ Fin n) : (W × U) ≃ₗ[F] (Fin n → F) where
  toFun wu k := Sum.elim (bW.equivFun wu.fst) (bU.equivFun wu.snd) (e.symm k)
  invFun x :=
    (bW.equivFun.symm (fun i => x (e (Sum.inl i))),
     bU.equivFun.symm (fun j => x (e (Sum.inr j))))
  left_inv := fun ⟨w, u⟩ => by
    refine Prod.ext ?_ ?_
    · change bW.equivFun.symm (fun i => Sum.elim (bW.equivFun w) (bU.equivFun u) (e.symm (e (Sum.inl i)))) = w
      simp
    · change bU.equivFun.symm (fun j => Sum.elim (bW.equivFun w) (bU.equivFun u) (e.symm (e (Sum.inr j)))) = u
      simp
  right_inv x := by
    ext k
    obtain ⟨i | j, rfl⟩ := e.surjective k
    · change Sum.elim _ _ (e.symm (e (Sum.inl i))) = x (e (Sum.inl i))
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact congrFun (bW.equivFun.apply_symm_apply (fun i' => x (e (Sum.inl i')))) i
    · change Sum.elim _ _ (e.symm (e (Sum.inr j))) = x (e (Sum.inr j))
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact congrFun (bU.equivFun.apply_symm_apply (fun j' => x (e (Sum.inr j')))) j
  map_add' wu wu' := by
    ext k
    show Sum.elim (bW.equivFun (wu + wu').fst) (bU.equivFun (wu + wu').snd) (e.symm k) =
      Sum.elim (bW.equivFun wu.fst) (bU.equivFun wu.snd) (e.symm k) +
        Sum.elim (bW.equivFun wu'.fst) (bU.equivFun wu'.snd) (e.symm k)
    cases e.symm k <;> simp [map_add]
  map_smul' c wu := by
    ext k
    show Sum.elim (bW.equivFun (c • wu).fst) (bU.equivFun (c • wu).snd) (e.symm k) =
      c * Sum.elim (bW.equivFun wu.fst) (bU.equivFun wu.snd) (e.symm k)
    cases e.symm k <;> simp

/-- Markova's reducible block upper-triangular reduction: if `S ⊆ Mat_n(F)` is NOT irreducible
(with `n ≥ 2`), then there exist `p, q ≥ 1` with `p + q = n` and subsets `Stop ⊆ Mat_p(F)`,
`Sbot ⊆ Mat_q(F)` such that `ℓ(S) ≤ ℓ(Stop) + ℓ(Sbot) + 1`. -/
theorem subsetLength_reducible_le (S : Set (Matrix (Fin n) (Fin n) F))
    (hNotIrr : ¬ IsIrreducibleMatrixSet F S) :
    ∃ (p q : ℕ) (Stop : Set (Matrix (Fin p) (Fin p) F)) (Sbot : Set (Matrix (Fin q) (Fin q) F)),
      1 ≤ p ∧ 1 ≤ q ∧ p + q = n ∧
        subsetLength F S ≤ subsetLength F Stop + subsetLength F Sbot + 1 := by
  unfold IsIrreducibleMatrixSet at hNotIrr
  push Not at hNotIrr
  rcases hNotIrr with ⟨W, hInv, hNeBot, hNeTop⟩
  obtain ⟨U, hCompl⟩ := Submodule.exists_isCompl W
  let p := Module.finrank F W
  let q := Module.finrank F U
  have hpPos : 1 ≤ p := by
    have hBotLt : (⊥ : Submodule F (Fin n → F)) < W := bot_lt_iff_ne_bot.mpr hNeBot
    have hLt := Submodule.finrank_lt_finrank_of_lt hBotLt
    omega
  have hSum : p + q = n := by
    have hSup := Submodule.finrank_sup_add_finrank_inf_eq W U
    rw [hCompl.sup_eq_top, hCompl.inf_eq_bot] at hSup
    have hTop : Module.finrank F (⊤ : Submodule F (Fin n → F)) = n := by
      rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
    have hBot : Module.finrank F (⊥ : Submodule F (Fin n → F)) = 0 := finrank_bot F (Fin n → F)
    omega
  have hqPos : 1 ≤ q := by
    have hLtTop : W < ⊤ := lt_top_iff_ne_top.mpr hNeTop
    have hLt := Submodule.finrank_lt hNeTop
    have hFn : Module.finrank F (Fin n → F) = n := by
      rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let bW : Module.Basis (Fin p) F W := Module.finBasisOfFinrankEq F W rfl
  let bU : Module.Basis (Fin q) F U := Module.finBasisOfFinrankEq F U rfl
  let e : Fin p ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr hSum)
  -- Build the linear equivalence `(Fin n → F) ≃ₗ[F] (Fin n → F)` sending `stdBasis (e (.inl i))`
  -- to `bW i` and `stdBasis (e (.inr j))` to `bU j` via `W.prodEquivOfIsCompl U hCompl`:
  let equivProd : (W × U) ≃ₗ[F] (Fin n → F) := Submodule.prodEquivOfIsCompl W U hCompl
  let L : (Fin n → F) ≃ₗ[F] (Fin n → F) := (blockCoordEquivInv bW bU e).symm.trans equivProd
  let C : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' L.toLinearMap
  let Cinv : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' L.symm.toLinearMap
  have hCCinv : C * Cinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hComp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => L.apply_symm_apply x
    rw [hComp, LinearMap.toMatrix'_id]
  have hCinvC : Cinv * C = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hComp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => L.symm_apply_apply x
    rw [hComp, LinearMap.toMatrix'_id]
  let φ : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
    conjReindexAlgEquiv (Equiv.refl (Fin n)) Cinv C hCinvC hCCinv
  have hConjUpper : ∀ B ∈ φ '' S, IsBlockUpper e B := by
    rintro B ⟨A, hA, rfl⟩ j i
    change (Cinv * Matrix.reindex (Equiv.refl _) (Equiv.refl _) A * C)
        (e (Sum.inr j)) (e (Sum.inl i)) = 0
    have hRe : Matrix.reindex (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) A = A := by
      ext r c; rfl
    rw [hRe]
    have hEntry : (Cinv * A * C) (e (Sum.inr j)) (e (Sum.inl i)) =
        ((Cinv * A * C).mulVec (Pi.single (e (Sum.inl i)) 1)) (e (Sum.inr j)) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hEntry, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hColC : C.mulVec (Pi.single (e (Sum.inl i)) 1) = (bW i : Fin n → F) := by
      have hMulVec := LinearMap.toMatrix'_mulVec L.toLinearMap (Pi.single (e (Sum.inl i)) 1)
      rw [hMulVec]
      have hFst : (fun i' : Fin p => (Pi.single (e (Sum.inl i)) (1 : F) : Fin n → F) (e (Sum.inl i'))) =
          Pi.single i 1 := by
        ext i'
        by_cases hEq : i' = i
        · subst hEq; simp
        · have hNe : e (Sum.inl i') ≠ e (Sum.inl i) := fun h => hEq (Sum.inl.inj (e.injective h))
          simp [hEq, hNe]
      have hSnd : (fun j' : Fin q => (Pi.single (e (Sum.inl i)) (1 : F) : Fin n → F) (e (Sum.inr j'))) =
          0 := by
        ext j'
        have hNe : e (Sum.inr j') ≠ e (Sum.inl i) := fun h => Sum.inr_ne_inl (e.injective h)
        simp [hNe]
      have hSymm : (blockCoordEquivInv bW bU e).symm (Pi.single (e (Sum.inl i)) 1) =
          (bW i, 0) := by
        change (bW.equivFun.symm _, bU.equivFun.symm _) = (bW i, 0)
        rw [hFst, hSnd]
        simp
      change equivProd ((blockCoordEquivInv bW bU e).symm (Pi.single (e (Sum.inl i)) 1)) = _
      rw [hSymm]
      simp [equivProd]
    rw [hColC]
    have hAwMem : A.mulVec (bW i : Fin n → F) ∈ W := hInv A hA (bW i) (bW i).coe_prop
    let wAw : W := ⟨A.mulVec (bW i : Fin n → F), hAwMem⟩
    have hCinvW : Cinv.mulVec (A.mulVec (bW i : Fin n → F)) =
        blockCoordEquivInv bW bU e (wAw, 0) := by
      have hMulVec := LinearMap.toMatrix'_mulVec L.symm.toLinearMap (A.mulVec (bW i : Fin n → F))
      rw [hMulVec]
      have hLapply : L (blockCoordEquivInv bW bU e (wAw, 0)) = A.mulVec (bW i : Fin n → F) := by
        change equivProd ((blockCoordEquivInv bW bU e).symm (blockCoordEquivInv bW bU e (wAw, 0))) = _
        rw [(blockCoordEquivInv bW bU e).symm_apply_apply]
        simp [equivProd, wAw]
      rw [← hLapply]
      exact L.symm_apply_apply (blockCoordEquivInv bW bU e (wAw, 0))
    rw [hCinvW]
    simp [blockCoordEquivInv]
  refine ⟨p, q, topBlockProj e '' (φ '' S), botBlockProj e '' (φ '' S), hpPos, hqPos, hSum, ?_⟩
  rw [← subsetLength_algEquiv φ S]
  exact subsetLength_blockUpper_le e (φ '' S) hConjUpper
/-- Cyclic orbit subspace `{ M.mulVec v | M ∈ generatedSubalgebra F S }` of a vector `v : Fin n → F`,
which is `S`-invariant and contains `v`. -/
noncomputable def cyclicOrbitSubmodule (F : Type*) [Field F] {m : ℕ}
    (S : Set (Matrix (Fin m) (Fin m) F)) (v : Fin m → F) :
    Submodule F (Fin m → F) where
  carrier := { w | ∃ M ∈ generatedSubalgebra F S, M.mulVec v = w }
  add_mem' := by
    rintro _ _ ⟨M, hM, rfl⟩ ⟨N, hN, rfl⟩
    exact ⟨M + N, (generatedSubalgebra F S).add_mem hM hN, Matrix.add_mulVec M N v⟩
  zero_mem' := ⟨0, (generatedSubalgebra F S).zero_mem, Matrix.zero_mulVec v⟩
  smul_mem' := by
    rintro c _ ⟨M, hM, rfl⟩
    refine ⟨c • M, Subalgebra.smul_mem (generatedSubalgebra F S) hM c, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem cyclicOrbit_eq_top_of_irreducible {S : Set (Matrix (Fin n) (Fin n) F)}
    (hIrr : IsIrreducibleMatrixSet F S) {v : Fin n → F} (hv : v ≠ 0) :
    ∀ w : Fin n → F, ∃ M ∈ generatedSubalgebra F S, M.mulVec v = w := by
  have hInv : IsInvariantSubspace F S (cyclicOrbitSubmodule F S v) := by
    rintro A hA _ ⟨M, hM, rfl⟩
    refine ⟨A * M, (generatedSubalgebra F S).mul_mem (Algebra.subset_adjoin hA) hM, ?_⟩
    rw [Matrix.mulVec_mulVec]
  have hNeBot : cyclicOrbitSubmodule F S v ≠ ⊥ := by
    intro hBot
    have hvMem : v ∈ cyclicOrbitSubmodule F S v :=
      ⟨1, (generatedSubalgebra F S).one_mem, Matrix.one_mulVec v⟩
    rw [hBot] at hvMem
    exact hv hvMem
  rcases hIrr (cyclicOrbitSubmodule F S v) hInv with hBot | hTop
  · exact False.elim (hNeBot hBot)
  · intro w
    have hw : w ∈ cyclicOrbitSubmodule F S v := hTop ▸ Submodule.mem_top
    exact hw

theorem transpose_generatedSubalgebra (S : Set (Matrix (Fin n) (Fin n) F))
    {M : Matrix (Fin n) (Fin n) F}
    (hM : M ∈ generatedSubalgebra F ((fun A : Matrix (Fin n) (Fin n) F => Aᵀ) '' S)) :
    Mᵀ ∈ generatedSubalgebra F S := by
  let trSub : Subalgebra F (Matrix (Fin n) (Fin n) F) :=
    { carrier := { X | Xᵀ ∈ generatedSubalgebra F S }
      mul_mem' := fun {X Y} hX hY => by
        show (X * Y)ᵀ ∈ generatedSubalgebra F S
        rw [Matrix.transpose_mul]
        exact (generatedSubalgebra F S).mul_mem hY hX
      one_mem' := by
        show (1 : Matrix (Fin n) (Fin n) F)ᵀ ∈ generatedSubalgebra F S
        rw [Matrix.transpose_one]
        exact (generatedSubalgebra F S).one_mem
      add_mem' := fun {X Y} hX hY => by
        show (X + Y)ᵀ ∈ generatedSubalgebra F S
        rw [Matrix.transpose_add]
        exact (generatedSubalgebra F S).add_mem hX hY
      zero_mem' := by
        show (0 : Matrix (Fin n) (Fin n) F)ᵀ ∈ generatedSubalgebra F S
        rw [Matrix.transpose_zero]
        exact (generatedSubalgebra F S).zero_mem
      algebraMap_mem' := fun c => by
        show (algebraMap F (Matrix (Fin n) (Fin n) F) c)ᵀ ∈ generatedSubalgebra F S
        rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
          ← Algebra.algebraMap_eq_smul_one]
        exact (generatedSubalgebra F S).algebraMap_mem c }
  have hSub : generatedSubalgebra F ((fun A : Matrix (Fin n) (Fin n) F => Aᵀ) '' S) ≤ trSub := by
    refine Algebra.adjoin_le ?_
    rintro B ⟨A, hA, rfl⟩
    show Aᵀᵀ ∈ generatedSubalgebra F S
    rw [Matrix.transpose_transpose]
    exact Algebra.subset_adjoin hA
  exact hSub hM

theorem isIrreducible_transpose {S : Set (Matrix (Fin n) (Fin n) F)}
    (hIrr : IsIrreducibleMatrixSet F S) :
    IsIrreducibleMatrixSet F ((fun A : Matrix (Fin n) (Fin n) F => Aᵀ) '' S) := by
  intro W hInvT
  let Wperp : Submodule F (Fin n → F) :=
    { carrier := { x | ∀ y ∈ W, dotProduct x y = 0 }
      add_mem' := fun {x x'} hx hx' y hy => by simp [add_dotProduct, hx y hy, hx' y hy]
      zero_mem' := fun y _ => by simp
      smul_mem' := fun c {x} hx y hy => by simp [smul_dotProduct, hx y hy] }
  have hInvPerp : IsInvariantSubspace F S Wperp := by
    intro A hA x hx y hy
    have hAy : Aᵀ.mulVec y ∈ W := hInvT Aᵀ ⟨A, hA, rfl⟩ y hy
    calc
      dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = 0 := hx _ hAy
  rcases hIrr Wperp hInvPerp with hPerpBot | hPerpTop
  · -- If `Wperp = ⊥`, the map `Fin n → F` into `Module.Dual F W` sending `x ↦ (y ↦ dotProduct x y)`
    -- is injective, so `n ≤ finrank F (Module.Dual F W) = finrank F W`, hence `W = ⊤`!
    right
    let pairMap : (Fin n → F) →ₗ[F] Module.Dual F W :=
      { toFun := fun x =>
          { toFun := fun y => dotProduct x (y : Fin n → F)
            map_add' := fun y y' => by simp [dotProduct_add]
            map_smul' := fun c y => by simp [dotProduct_smul] }
        map_add' := fun x x' => by ext y; simp [add_dotProduct]
        map_smul' := fun c x => by ext y; simp [smul_dotProduct] }
    have hInj : Function.Injective pairMap := by
      rw [← LinearMap.ker_eq_bot]
      rw [eq_bot_iff]
      intro x hx
      have hxPerp : x ∈ Wperp := by
        intro y hy
        exact LinearMap.congr_fun hx ⟨y, hy⟩
      rw [hPerpBot] at hxPerp
      exact hxPerp
    have hDimLe : Module.finrank F (Fin n → F) ≤ Module.finrank F (Module.Dual F W) :=
      LinearMap.finrank_le_finrank_of_injective hInj
    have hDualDim : Module.finrank F (Module.Dual F W) = Module.finrank F W :=
      Subspace.dual_finrank_eq
    have hSubLe : Module.finrank F W ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le W
    exact Submodule.eq_top_of_finrank_eq (le_antisymm hSubLe (hDualDim ▸ hDimLe))
  · left
    rw [eq_bot_iff]
    intro y hy
    ext i
    have hStdMem : (Pi.single i (1 : F) : Fin n → F) ∈ Wperp := hPerpTop ▸ Submodule.mem_top
    have hDot := hStdMem y hy
    simpa [dotProduct, Pi.single_apply] using hDot

/-- **Lomonosov–Rosenthal Proof of Burnside's Theorem**: over an algebraically closed field `K`
(`n ≥ 1`), any irreducible subset `S ⊆ Mat_n(K)` generates the full matrix algebra
`K[S] = Mat_n(K)`. -/
theorem burnside_generatedSubalgebra_eq_top {K : Type*} [Field K] [IsAlgClosed K]
    (hn : 1 ≤ n) {S : Set (Matrix (Fin n) (Fin n) K)}
    (hIrr : IsIrreducibleMatrixSet K S) :
    generatedSubalgebra K S = ⊤ := by
  classical
  have hExPos : ∃ r : ℕ, 1 ≤ r ∧ ∃ T ∈ generatedSubalgebra K S, T.rank = r := by
    refine ⟨n, hn, (1 : Matrix (Fin n) (Fin n) K), (generatedSubalgebra K S).one_mem, ?_⟩
    simp [Matrix.rank_one, Fintype.card_fin]
  let rMin := Nat.find hExPos
  have hrSpec := Nat.find_spec hExPos
  rcases hrSpec with ⟨hrPos, T, hTmem, hTrank⟩
  have hrOne : rMin = 1 := by
    by_contra hrNe
    have hrGeTwo : 2 ≤ rMin := by omega
    let WT : Submodule K (Fin n → K) := LinearMap.range T.mulVecLin
    have hWTdim : Module.finrank K WT = rMin := by
      change T.rank = rMin
      exact hTrank
    -- Pick two linearly independent elements in `WT` via `Module.finBasisOfFinrankEq`:
    let bWT : Module.Basis (Fin rMin) K WT := Module.finBasisOfFinrankEq K WT hWTdim
    let idxFirst : Fin rMin := ⟨0, by omega⟩
    let idxSecond : Fin rMin := ⟨1, by omega⟩
    have hIdxNe : idxFirst ≠ idxSecond := by
      intro h
      have hv := congrArg Fin.val h
      norm_num [idxFirst, idxSecond] at hv
    have hyFirst : (bWT idxFirst : Fin n → K) ∈ WT := (bWT idxFirst).coe_prop
    have hySecond : (bWT idxSecond : Fin n → K) ∈ WT := (bWT idxSecond).coe_prop
    rcases hyFirst with ⟨v, hvEq⟩
    rcases hySecond with ⟨u, huEq⟩
    have hTvNe : T.mulVec v ≠ 0 := by
      change T.mulVec v = _ at hvEq
      rw [hvEq]
      intro hZero
      have hbZero : bWT idxFirst = 0 := Subtype.ext hZero
      exact bWT.ne_zero idxFirst hbZero
    rcases cyclicOrbit_eq_top_of_irreducible hIrr hTvNe u with ⟨B, hBmem, hBTv⟩
    -- Restrict `(T * B).mulVecLin` to `WT`:
    let fTB : Module.End K WT :=
      { toFun := fun w =>
          ⟨(T * B).mulVec (w : Fin n → K), by
            rw [← Matrix.mulVec_mulVec]
            exact ⟨B.mulVec (w : Fin n → K), rfl⟩⟩
        map_add' := fun w w' => Subtype.ext (Matrix.mulVec_add (T * B) _ _)
        map_smul' := fun c w => Subtype.ext (Matrix.mulVec_smul (T * B) c _) }
    have : Nontrivial WT := by
      refine ⟨⟨bWT idxFirst, 0, ?_⟩⟩
      exact bWT.ne_zero idxFirst
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fTB
    obtain ⟨wEig, hwEigMem, hwEigNe⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_genEigenspace_one] at hwEigMem
    let T' : Matrix (Fin n) (Fin n) K := T * B * T - μ • T
    have hT'mem : T' ∈ generatedSubalgebra K S := by
      refine (generatedSubalgebra K S).sub_mem ?_ (Subalgebra.smul_mem _ hTmem μ)
      exact (generatedSubalgebra K S).mul_mem
        ((generatedSubalgebra K S).mul_mem hTmem hBmem) hTmem
    -- Evaluate `T'` on `v`: `T'.mulVec v = T.mulVec u - μ • T.mulVec v ≠ 0`
    have hSmulMulVec : ∀ (c : K) (X : Matrix (Fin n) (Fin n) K) (z : Fin n → K),
        (c • X).mulVec z = c • X.mulVec z := by
      intro c X z
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have hT'v : T'.mulVec v = (bWT idxSecond : Fin n → K) - μ • (bWT idxFirst : Fin n → K) := by
      change (T * B * T - μ • T).mulVec v = _
      rw [Matrix.sub_mulVec, hSmulMulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec v T (B * T), ← Matrix.mulVec_mulVec v B T, hBTv]
      change T.mulVecLin u - μ • T.mulVecLin v = _
      rw [huEq, hvEq]
    have hT'neZero : T' ≠ 0 := by
      intro hZero
      have hvZ : T'.mulVec v = 0 := by simp [hZero]
      rw [hT'v] at hvZ
      have hSubZ : bWT idxSecond - μ • bWT idxFirst = 0 := Subtype.ext hvZ
      have hEqSmul : bWT idxSecond = μ • bWT idxFirst := sub_eq_zero.mp hSubZ
      have hCoord := congrArg (fun z => bWT.repr z idxSecond) hEqSmul
      simp [hIdxNe.symm] at hCoord
    have hT'rankPos : 1 ≤ T'.rank := by
      by_contra hNotPos
      have hRankZ : T'.rank = 0 := by omega
      have hRangeBot : LinearMap.range T'.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hRankZ
      refine hT'neZero ?_
      ext i j
      have hCol : T'.mulVec (Pi.single j 1) ∈ LinearMap.range T'.mulVecLin := ⟨_, rfl⟩
      rw [hRangeBot] at hCol
      have hEntry : (T'.mulVec (Pi.single j 1)) i = 0 := congrFun hCol i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hEntry
    -- Bound `T'.rank < rMin`: `LinearMap.range T'.mulVecLin ≤ LinearMap.range (fTB - μ • 1)`
    let g : WT →ₗ[K] WT := fTB - μ • LinearMap.id
    have hRangeLe : LinearMap.range T'.mulVecLin ≤ Submodule.map WT.subtype (LinearMap.range g) := by
      rintro z ⟨x, rfl⟩
      let tx : WT := ⟨T.mulVec x, ⟨x, rfl⟩⟩
      refine ⟨g tx, ⟨tx, rfl⟩, ?_⟩
      change (T * B).mulVec (T.mulVec x) - μ • T.mulVec x = (T * B * T - μ • T).mulVec x
      rw [Matrix.sub_mulVec, hSmulMulVec, Matrix.mulVec_mulVec]
    have hKerNeBot : 1 ≤ Module.finrank K (LinearMap.ker g) := by
      have hwKer : wEig ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker]
        change fTB wEig - μ • wEig = 0
        exact sub_eq_zero.mpr hwEigMem
      have hBotLt : (⊥ : Submodule K WT) < LinearMap.ker g := by
        rw [bot_lt_iff_ne_bot]
        intro hB
        rw [hB] at hwKer
        exact hwEigNe hwKer
      have hLt := Submodule.finrank_lt_finrank_of_lt hBotLt
      omega
    have hRankNull := LinearMap.finrank_range_add_finrank_ker g
    have hMapDim : Module.finrank K (Submodule.map WT.subtype (LinearMap.range g)) ≤
        Module.finrank K (LinearMap.range g) := by
      have hEqRange : Submodule.map WT.subtype (LinearMap.range g) =
          LinearMap.range (WT.subtype.comp (LinearMap.range g).subtype) := by
        ext z
        simp
      rw [hEqRange]
      exact LinearMap.finrank_range_le _
    have hT'rankLe : T'.rank ≤ Module.finrank K (Submodule.map WT.subtype (LinearMap.range g)) :=
      Submodule.finrank_mono hRangeLe
    have hT'lt : T'.rank < rMin := by omega
    exact Nat.find_min hExPos hT'lt ⟨hT'rankPos, T', hT'mem, rfl⟩
  -- Since `T.rank = 1`, `T = vecMulVec xBase yBase` with `xBase ≠ 0` and `yBase ≠ 0`:
  have hWTone : Module.finrank K (LinearMap.range T.mulVecLin) = 1 := hTrank.trans hrOne
  let bOne : Module.Basis (Fin 1) K (LinearMap.range T.mulVecLin) :=
    Module.finBasisOfFinrankEq K _ hWTone
  let xBase : Fin n → K := (bOne 0 : Fin n → K)
  have hxNe : xBase ≠ 0 := by
    intro hZ
    exact bOne.ne_zero 0 (Subtype.ext hZ)
  let yBase : Fin n → K := fun j =>
    bOne.repr ⟨T.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ 0
  have hTdecomp : ∀ i j : Fin n, T i j = xBase i * yBase j := by
    intro i j
    have hCol : (⟨T.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ : LinearMap.range T.mulVecLin) =
        (yBase j) • bOne 0 := by
      have hSum := bOne.sum_repr ⟨T.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
      simpa [yBase] using hSum.symm
    have hVal : (T.mulVec (Pi.single j 1)) i = (yBase j • xBase) i :=
      congrFun (congrArg Subtype.val hCol) i
    have hColEntry : (T.mulVec (Pi.single j 1)) i = T i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hColEntry, hVal]
    simp [mul_comm]
  have hyNe : yBase ≠ 0 := by
    intro hyZ
    have hTz : T = 0 := by
      ext i j
      rw [hTdecomp i j, hyZ, Pi.zero_apply, mul_zero, Matrix.zero_apply]
    have hrZ : T.rank = 0 := by simp [hTz]
    omega
  -- Now construct every elementary matrix `Matrix.single a b 1` inside `generatedSubalgebra K S`:
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem (generatedSubalgebra K S).toSubmodule fun a _ =>
    Submodule.sum_mem (generatedSubalgebra K S).toSubmodule fun b _ => ?_
  have hSingleSmul : Matrix.single a b (M a b) = (M a b) • Matrix.single a b (1 : K) := by
    ext i j
    simp [Matrix.single]
  rw [hSingleSmul]
  refine Subalgebra.smul_mem (generatedSubalgebra K S) ?_ (M a b)
  rcases cyclicOrbit_eq_top_of_irreducible hIrr hxNe (Pi.single a 1) with ⟨Lmat, hLmem, hLx⟩
  rcases cyclicOrbit_eq_top_of_irreducible (isIrreducible_transpose hIrr) hyNe (Pi.single b 1)
    with ⟨Rtr, hRtrMem, hRy⟩
  have hRmem : Rtrᵀ ∈ generatedSubalgebra K S := transpose_generatedSubalgebra S hRtrMem
  have hProdEq : Lmat * T * Rtrᵀ = Matrix.single a b (1 : K) := by
    ext i j
    have hLTR : (Lmat * T * Rtrᵀ) i j = (Lmat.mulVec xBase) i * (Rtr.mulVec yBase) j := by
      simp only [Matrix.mul_apply, hTdecomp, Matrix.transpose_apply]
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ u : Fin n, (∑ w : Fin n, Lmat i w * (xBase w * yBase u)) * Rtr j u
            = ∑ u : Fin n, (∑ w : Fin n, Lmat i w * xBase w) * (yBase u * Rtr j u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => by ring
        _ = (∑ w : Fin n, Lmat i w * xBase w) * (∑ u : Fin n, Rtr j u * yBase u) := by
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun u _ => mul_comm _ _
    rw [hLTR, hLx, hRy]
    by_cases hi : i = a <;> by_cases hj : j = b
    · subst hi hj; simp [Matrix.single]
    · subst hi; simp [Matrix.single, Ne.symm hj]
    · subst hj; simp [Matrix.single, Ne.symm hi]
    · simp [Matrix.single, Ne.symm hi, Ne.symm hj]
  rw [← hProdEq]
  exact (generatedSubalgebra K S).mul_mem ((generatedSubalgebra K S).mul_mem hLmem hTmem) hRmem

/-- **Pappacena's Rank-`r` Finishing Lemma** (Pappacena 1997, Theorem 4.1(a)):
if `generatedSubalgebra F S = ⊤` (`F[S] = Mat_n(F)`) and `wordSpan F S k` contains a matrix `M`
of rank `r ≥ 1`, then `subsetLength F S ≤ r * n + n - r + k - 1`. -/
theorem pappacena_finishing_le {S : Set (Matrix (Fin n) (Fin n) F)}
    (hGenTop : generatedSubalgebra F S = ⊤) {k : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : M ∈ wordSpan F S k) (hr : 1 ≤ M.rank) :
    subsetLength F S ≤ M.rank * n + n - M.rank + k - 1 := by
  classical
  let r := M.rank
  have hnPos : 1 ≤ n := by
    have hLe : r ≤ n := by simpa [Fintype.card_fin] using Matrix.rank_le_card_width M
    omega
  have hrLeN : r ≤ n := by simpa [Fintype.card_fin] using Matrix.rank_le_card_width M
  have hMneZero : M ≠ 0 := by
    intro hZ
    have hrZ : M.rank = 0 := by simp [hZ]
    omega
  -- 1. Left chain `LSub t = { X * M | X ∈ wordSpan F S t }` inside `LAll = { X * M | X ∈ Mat_n(F) }`:
  let mulRightM : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun X => X * M
      map_add' := fun X Y => add_mul X Y M
      map_smul' := fun c X => smul_mul_assoc c X M }
  let LSub (t : ℕ) : Submodule F (Matrix (Fin n) (Fin n) F) :=
    Submodule.map mulRightM (wordSpan F S t)
  let LAll : Submodule F (Matrix (Fin n) (Fin n) F) := LinearMap.range mulRightM
  have hLSubLe : ∀ t : ℕ, LSub t ≤ LAll := fun t => by
    rintro _ ⟨X, _, rfl⟩
    exact ⟨X, rfl⟩
  -- Bound `finrank F LAll ≤ r * n` via embedding into `Fin n → LinearMap.range Mᵀ.mulVecLin`:
  let rowSpaceM : Submodule F (Fin n → F) := LinearMap.range Mᵀ.mulVecLin
  have hRowDim : Module.finrank F rowSpaceM = r := by
    change Mᵀ.rank = M.rank
    exact Matrix.rank_transpose M
  let toRows : LAll →ₗ[F] (Fin n → rowSpaceM) :=
    { toFun := fun Z i =>
        ⟨(Z : Matrix (Fin n) (Fin n) F) i, by
          rcases Z.prop with ⟨X, hX⟩
          refine ⟨X i, ?_⟩
          ext j
          have hEntry : (∑ u : Fin n, X i u * M u j) = (Z : Matrix (Fin n) (Fin n) F) i j :=
            congrFun (congrFun hX i) j
          change (∑ u : Fin n, M u j * X i u) = (Z : Matrix (Fin n) (Fin n) F) i j
          rw [← hEntry]
          exact Finset.sum_congr rfl fun u _ => mul_comm _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hToRowsInj : Function.Injective toRows := by
    intro Z Z' hEq
    apply Subtype.ext
    ext i j
    exact congrFun (congrArg Subtype.val (congrFun hEq i)) j
  have hLAllDim : Module.finrank F LAll ≤ r * n := by
    have hLe := LinearMap.finrank_le_finrank_of_injective hToRowsInj
    have hPi : Module.finrank F (Fin n → rowSpaceM) = r * n := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        hRowDim, smul_eq_mul, Nat.mul_comm]
    exact hPi ▸ hLe
  have hLZeroDim : 1 ≤ Module.finrank F (LSub 0) := by
    have hMem : M ∈ LSub 0 := ⟨1, one_mem_wordSpan F S 0, by simp [mulRightM]⟩
    have hBot : (⊥ : Submodule F (Matrix (Fin n) (Fin n) F)) < LSub 0 := by
      rw [bot_lt_iff_ne_bot]
      intro hB
      rw [hB] at hMem
      exact hMneZero hMem
    have hLt := Submodule.finrank_lt_finrank_of_lt hBot
    omega
  have hLStab : ∀ t : ℕ, LSub (t + 1) ≤ LSub t → LSub t = LAll := by
    intro t hStep
    apply le_antisymm (hLSubLe t)
    have hStepInd : ∀ m : ℕ, LSub (t + m) ≤ LSub t := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
          rw [← Nat.add_assoc]
          rintro _ ⟨X, hX, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
          · rintro W ⟨j, hj, hW⟩
            rcases lt_or_eq_of_le hj with hlt | rfl
            · exact ih ⟨W, Submodule.subset_span ⟨j, Nat.lt_succ_iff.mp hlt, hW⟩, rfl⟩
            · rcases hW with ⟨A, hA, U, hU, rfl⟩
              have hUM : U * M ∈ LSub t :=
                ih ⟨U, Submodule.subset_span ⟨t + m, le_rfl, hU⟩, rfl⟩
              rcases hUM with ⟨U', hU', hU'eq⟩
              change U' * M = U * M at hU'eq
              change (A * U) * M ∈ LSub t
              rw [Matrix.mul_assoc, ← hU'eq, ← Matrix.mul_assoc]
              have hAU' : A * U' ∈ wordSpan F S (t + 1) := by
                have hOne := mul_mem_wordSpan F S (subset_wordSpan_one F S hA) hU'
                rwa [Nat.add_comm 1 t] at hOne
              exact hStep ⟨A * U', hAU', rfl⟩
          · simp only [map_zero, Submodule.zero_mem]
          · intro Xl Xr _ _ hl hr
            rw [map_add]
            exact Submodule.add_mem _ hl hr
          · intro c X' _ hX'
            rw [map_smul]
            exact Submodule.smul_mem _ c hX'
    rintro _ ⟨X, rfl⟩
    have hXtop : X ∈ (generatedSubalgebra F S).toSubmodule := hGenTop ▸ Submodule.mem_top
    rw [← iSup_wordSpan_eq_generatedSubalgebra F S,
      Submodule.mem_iSup_of_directed _ (fun a b => ⟨max a b,
        wordSpan_mono F S (le_max_left a b), wordSpan_mono F S (le_max_right a b)⟩)] at hXtop
    rcases hXtop with ⟨m, hm⟩
    rcases le_or_gt m t with hmt | htm
    · exact ⟨X, wordSpan_mono F S hmt hm, rfl⟩
    · have hmEq : m = t + (m - t) := (Nat.add_sub_of_le (le_of_lt htm)).symm
      rw [hmEq] at hm
      exact hStepInd (m - t) ⟨X, hm, rfl⟩
  have hLSubMono : ∀ t : ℕ, LSub t ≤ LSub (t + 1) :=
    fun t => Submodule.map_mono (wordSpan_mono F S (Nat.le_succ t))
  have hLEqAll : LSub (r * n - 1) = LAll := by
    by_contra hNe
    have hChain : ∀ t ≤ r * n, t + 1 ≤ Module.finrank F (LSub t) := by
      intro t
      induction t with
      | zero => intro _; exact hLZeroDim
      | succ t ih =>
          intro ht
          have htLe : t ≤ r * n - 1 := by omega
          have hStrict : LSub t < LSub (t + 1) := by
            refine lt_of_le_of_ne (hLSubMono t) fun hEq => hNe ?_
            have hAll := hLStab t (le_of_eq hEq.symm)
            exact le_antisymm (hLSubLe _) (hAll ▸ Submodule.map_mono (wordSpan_mono F S htLe))
          have hLt := Submodule.finrank_lt_finrank_of_lt hStrict
          have hPrev := ih (by omega)
          omega
    have hOver := hChain (r * n) le_rfl
    have hUnder := le_trans (Submodule.finrank_mono (hLSubLe (r * n))) hLAllDim
    omega
  -- 2. Right chain `RSub s = span { (M * Y) i | i : Fin n, Y ∈ wordSpan F S s }` inside `Fin n → F`:
  let RSub (s : ℕ) : Submodule F (Fin n → F) :=
    Submodule.span F { v | ∃ i : Fin n, ∃ Y ∈ wordSpan F S s, v = (M * Y) i }
  have hRSubMono : ∀ s : ℕ, RSub s ≤ RSub (s + 1) := fun s => by
    refine Submodule.span_mono ?_
    rintro v ⟨i, Y, hY, rfl⟩
    exact ⟨i, Y, wordSpan_mono F S (Nat.le_succ s) hY, rfl⟩
  have hRZeroDim : r ≤ Module.finrank F (RSub 0) := by
    have hRowLe : rowSpaceM ≤ RSub 0 := by
      rintro v ⟨x, rfl⟩
      change Mᵀ.mulVec x ∈ RSub 0
      have hExpand : Mᵀ.mulVec x = ∑ i : Fin n, x i • M i := by
        ext j
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hExpand]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) ?_
      refine Submodule.subset_span ⟨i, 1, one_mem_wordSpan F S 0, ?_⟩
      rw [mul_one]
    rw [← hRowDim]
    exact Submodule.finrank_mono hRowLe
  have hRStab : ∀ s : ℕ, RSub (s + 1) ≤ RSub s → RSub s = ⊤ := by
    intro s hStep
    -- First show `Aᵀ.mulVec v ∈ RSub s` for every `A ∈ S` and `v ∈ RSub s`:
    have hInvS : ∀ A ∈ S, ∀ v ∈ RSub s, Aᵀ.mulVec v ∈ RSub s := by
      intro A hA v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, Y, hY, rfl⟩
        have hRow : Aᵀ.mulVec ((M * Y) i) = (M * (Y * A)) i := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
        rw [hRow]
        have hYA : Y * A ∈ wordSpan F S (s + 1) :=
          mul_mem_wordSpan F S hY (subset_wordSpan_one F S hA)
        exact hStep (Submodule.subset_span ⟨i, Y * A, hYA, rfl⟩)
      · simp only [Matrix.mulVec_zero, Submodule.zero_mem]
      · intro vl vr _ _ hl hr
        rw [Matrix.mulVec_add]
        exact Submodule.add_mem _ hl hr
      · intro c v' _ hv'
        rw [Matrix.mulVec_smul]
        exact Submodule.smul_mem _ c hv'
    -- Hence `Zᵀ.mulVec v ∈ RSub s` for all `Z ∈ wordSpan F S m`, hence for all `Z ∈ Mat_n(F)`:
    have hInvExact : ∀ m : ℕ, ∀ Z ∈ exactWordSet S m, ∀ v ∈ RSub s, Zᵀ.mulVec v ∈ RSub s := by
      intro m
      induction m with
      | zero =>
          rintro Z rfl v hv
          simpa using hv
      | succ m ih =>
          rintro Z ⟨A, hA, W, hW, rfl⟩ v hv
          rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
          exact ih W hW _ (hInvS A hA v hv)
    have hInvSpan : ∀ m : ℕ, ∀ Z ∈ wordSpan F S m, ∀ v ∈ RSub s, Zᵀ.mulVec v ∈ RSub s := by
      intro m Z hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro W ⟨j, _, hW⟩ v hv
        exact hInvExact j W hW v hv
      · intro v _; simp
      · intro Zl Zr _ _ hl hr v hv
        rw [Matrix.transpose_add, Matrix.add_mulVec]
        exact Submodule.add_mem _ (hl v hv) (hr v hv)
      · intro c Z' _ hZ' v hv
        have hSmul : (c • Z'ᵀ).mulVec v = c • (Z'ᵀ.mulVec v) := by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [Matrix.transpose_smul, hSmul]
        exact Submodule.smul_mem _ c (hZ' v hv)
    -- Pick a nonzero entry `M iNZ jNZ ≠ 0`, so row `M iNZ ∈ RSub s` has `jNZ`-entry nonzero:
    have hExEntry : ∃ iRow jCol : Fin n, M iRow jCol ≠ 0 := by
      by_contra hAllZ
      push Not at hAllZ
      exact hMneZero (Matrix.ext hAllZ)
    rcases hExEntry with ⟨iNZ, jNZ, hEntryNZ⟩
    have hRowMem : M iNZ ∈ RSub s := by
      have hBase : M iNZ ∈ RSub 0 :=
        Submodule.subset_span ⟨iNZ, 1, one_mem_wordSpan F S 0, by rw [mul_one]⟩
      have hMono : ∀ m : ℕ, RSub 0 ≤ RSub m := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ih => exact le_trans ih (hRSubMono m)
      exact hMono s hBase
    rw [eq_top_iff]
    intro w _
    let Zmat : Matrix (Fin n) (Fin n) F := Matrix.of fun row col =>
      if row = jNZ then (M iNZ jNZ)⁻¹ * w col else 0
    have hZtop : Zmat ∈ (generatedSubalgebra F S).toSubmodule := hGenTop ▸ Submodule.mem_top
    rw [← iSup_wordSpan_eq_generatedSubalgebra F S,
      Submodule.mem_iSup_of_directed _ (fun a b => ⟨max a b,
        wordSpan_mono F S (le_max_left a b), wordSpan_mono F S (le_max_right a b)⟩)] at hZtop
    rcases hZtop with ⟨m, hm⟩
    have hVecMem := hInvSpan m Zmat hm (M iNZ) hRowMem
    have hVecEq : Zmatᵀ.mulVec (M iNZ) = w := by
      ext col
      simp [Zmat, Matrix.mulVec, dotProduct, mul_left_comm, mul_assoc, hEntryNZ]
    rwa [hVecEq] at hVecMem
  have hREqTop : RSub (n - r) = ⊤ := by
    by_contra hNe
    have hChain : ∀ s ≤ n - r + 1, r + s ≤ Module.finrank F (RSub s) := by
      intro s
      induction s with
      | zero => intro _; simpa using hRZeroDim
      | succ s ih =>
          intro hs
          have hsLe : s ≤ n - r := by omega
          have hStrict : RSub s < RSub (s + 1) := by
            refine lt_of_le_of_ne (hRSubMono s) fun hEq => hNe ?_
            have hTop := hRStab s (le_of_eq hEq.symm)
            have hMono : ∀ a b : ℕ, a ≤ b → RSub a ≤ RSub b := by
              intro a b hab
              induction hab with
              | refl => exact le_rfl
              | step _ ih' => exact le_trans ih' (hRSubMono _)
            exact eq_top_iff.mpr (hTop ▸ hMono s (n - r) hsLe)
          have hLt := Submodule.finrank_lt_finrank_of_lt hStrict
          have hPrev := ih (by omega)
          omega
    have hOver := hChain (n - r + 1) le_rfl
    have hUnder : Module.finrank F (RSub (n - r + 1)) ≤ n := by
      have h := Submodule.finrank_le (RSub (n - r + 1))
      rwa [Module.finrank_pi, Fintype.card_fin] at h
    omega
  -- 3. Combine `LSub (r * n - 1) = LAll` and `RSub (n - r) = ⊤` to span all `Mat_n(F)`:
  rw [subsetLength_le_iff]
  apply le_antisymm (wordSpan_le_generatedSubalgebra F S _)
  rw [hGenTop]
  intro Z _
  let Ktot := r * n + n - r + k - 1
  -- Embed rows at index `a`: `rowEmbed a v` puts vector `v` in row `a` and `0` elsewhere
  let rowEmbedFn (a : Fin n) (v : Fin n → F) : Matrix (Fin n) (Fin n) F :=
    fun row col => if row = a then v col else 0
  let rowEmbed (a : Fin n) : (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := rowEmbedFn a
      map_add' := fun v w => by
        ext row col
        change rowEmbedFn a (v + w) row col = rowEmbedFn a v row col + rowEmbedFn a w row col
        by_cases h : row = a <;> simp [rowEmbedFn, h]
      map_smul' := fun c v => by
        ext row col
        change rowEmbedFn a (c • v) row col = c * rowEmbedFn a v row col
        by_cases h : row = a <;> simp [rowEmbedFn, h] }
  have hRowEmbedMem : ∀ (a : Fin n), ∀ v ∈ RSub (n - r),
      rowEmbed a v ∈ wordSpan F S Ktot := by
    intro a v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, Y, hY, rfl⟩
      have hPaiM : Matrix.single a i (1 : F) * M ∈ LAll := ⟨Matrix.single a i (1 : F), rfl⟩
      rw [← hLEqAll] at hPaiM
      rcases hPaiM with ⟨X, hX, hXeq⟩
      change X * M = Matrix.single a i (1 : F) * M at hXeq
      have hEmbedEq : rowEmbed a ((M * Y) i) = X * M * Y := by
        calc
          rowEmbed a ((M * Y) i) = (Matrix.single a i (1 : F) * M) * Y := by
            ext row col
            change rowEmbedFn a ((M * Y) i) row col = ((Matrix.single a i (1 : F) * M) * Y) row col
            by_cases hrow : row = a
            · subst hrow
              simp [rowEmbedFn, Matrix.mul_apply, Matrix.single]
            · simp [rowEmbedFn, hrow, Ne.symm hrow, Matrix.mul_apply, Matrix.single]
          _ = (X * M) * Y := by rw [← hXeq]
      rw [hEmbedEq]
      have hXMY := mul_mem_wordSpan F S (mul_mem_wordSpan F S hX hM) hY
      have hLenEq : (r * n - 1) + k + (n - r) = Ktot := by
        have hrn : 1 ≤ r * n := Nat.mul_le_mul hr hnPos
        omega
      rwa [hLenEq] at hXMY
    · simp only [map_zero, Submodule.zero_mem]
    · intro vl vr _ _ hl hr
      rw [map_add]
      exact Submodule.add_mem _ hl hr
    · intro c v' _ hv'
      rw [map_smul]
      exact Submodule.smul_mem _ c hv'
  have hZsum : Z = ∑ a : Fin n, rowEmbed a (Z a) := by
    ext row col
    rw [Matrix.sum_apply]
    change Z row col = ∑ a : Fin n, (if row = a then Z a col else 0)
    simp
  rw [hZsum]
  refine Submodule.sum_mem _ fun a _ => hRowEmbedMem a (Z a) ?_
  rw [hREqTop]
  exact Submodule.mem_top

end BlockReductionAndBurnside

end TruthMines.Results.PazMatrixAlgebraLength
