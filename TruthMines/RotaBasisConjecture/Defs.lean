import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace TruthMines.RotaBasisConjecture

/-!
# Rota's Basis Conjecture: Vector-Space & Matroid Formulations, GL-Equivariance, Rank ≤ 2, and Greedy Barrier

Gian-Carlo Rota (1989; published in Huang and Rota, *Adv. Math.* 107:280–330, 1994) conjectured
that given `n` bases `B_0, ..., B_{n-1}` of an `n`-dimensional vector space `K^n` (or of an
arbitrary rank-`n` matroid), there exist row permutations `π_0, ..., π_{n-1} ∈ S_n` reindexing each
basis so that every column `(B_0 (π_0 j), ..., B_{n-1} (π_{n-1} j))` (`j ∈ Fin n`) is also a basis.
-/

/-- Given `n` matrices `A : Fin n → Matrix (Fin n) (Fin n) R` (where `A i r` is the `r`-th vector
of the `i`-th family) and row permutations `π : Fin n → Equiv.Perm (Fin n)`, the `j`-th rainbow
transversal matrix `transversalMatrix A π j` takes its `i`-th row to be `A i (π i j)`. -/
def transversalMatrix {n : ℕ} {R : Type*}
    (A : Fin n → Matrix (Fin n) (Fin n) R)
    (π : Fin n → Equiv.Perm (Fin n)) (j : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun i k => A i (π i j) k

/-- Over a commutative ring `R`, `A : Fin n → Matrix (Fin n) (Fin n) R` is an `n`-tuple of bases of
`R^n` if `IsUnit (A i).det` for every `i : Fin n` (over a field `K`, `(A i).det ≠ 0`). -/
def IsBasisTuple {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i : Fin n, IsUnit (A i).det

/-- `π : Fin n → Equiv.Perm (Fin n)` is a valid **Rota transversal decomposition** of `A` if all
`n` rainbow column matrices `transversalMatrix A π j` (`j : Fin n`) have unit determinant. -/
def IsRotaTransversal {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin n) (Fin n) R)
    (π : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, IsUnit (transversalMatrix A π j).det

/-- **Rota's Basis Conjecture for Vector Spaces (`RBC(K, n)`)**:
Every `n`-tuple of bases of `K^n` admits a rainbow decomposition into `n` transversal bases. -/
def RotaVectorSpaceConjecture (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin n) (Fin n) K,
    (∀ i : Fin n, (A i).det ≠ 0) →
    ∃ π : Fin n → Equiv.Perm (Fin n), ∀ j : Fin n, (transversalMatrix A π j).det ≠ 0

theorem rotaVectorSpaceConjecture_iff_isUnit (K : Type*) [Field K] (n : ℕ) :
    RotaVectorSpaceConjecture K n ↔
      ∀ A : Fin n → Matrix (Fin n) (Fin n) K,
        IsBasisTuple A → ∃ π : Fin n → Equiv.Perm (Fin n), IsRotaTransversal A π := by
  simp only [RotaVectorSpaceConjecture, IsBasisTuple, IsRotaTransversal, isUnit_iff_ne_zero]

/-- Right-multiplying every vector (row) in every basis `A i` by a fixed matrix `P` multiplies
each `transversalMatrix` on the right by `P`. -/
theorem transversalMatrix_mul_right {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin n) (Fin n) R)
    (P : Matrix (Fin n) (Fin n) R)
    (π : Fin n → Equiv.Perm (Fin n)) (j : Fin n) :
    transversalMatrix (fun i => A i * P) π j = transversalMatrix A π j * P := by
  ext i k
  simp [transversalMatrix, Matrix.mul_apply]

/-- **Simultaneous `GL_n(R)` Basis Normalization**:
Applying any invertible linear transformation `P` (`IsUnit P.det`) simultaneously to all `n` input
bases preserves `IsRotaTransversal` in both directions. -/
theorem isRotaTransversal_mul_right_iff {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin n) (Fin n) R)
    {P : Matrix (Fin n) (Fin n) R} (hP : IsUnit P.det)
    (π : Fin n → Equiv.Perm (Fin n)) :
    IsRotaTransversal (fun i => A i * P) π ↔ IsRotaTransversal A π := by
  constructor
  · intro h j
    have hj := h j
    rw [transversalMatrix_mul_right, Matrix.det_mul] at hj
    exact isUnit_of_mul_isUnit_left hj
  · intro h j
    rw [transversalMatrix_mul_right, Matrix.det_mul]
    exact (h j).mul hP

/-- An abstract rank-`n` ordered-basis matroid structure on `α`, closed under reordering and
equipped with Brualdi's symmetric basis exchange axiom (satisfied by all matroids). -/
structure SymmetricExchangeMatroid (n : ℕ) (α : Type*) where
  IsBasis : (Fin n → α) → Prop
  perm_closed : ∀ (b : Fin n → α) (σ : Equiv.Perm (Fin n)), IsBasis b → IsBasis (b ∘ σ)
  symm_exchange : ∀ (b₁ b₂ : Fin n → α) (i : Fin n),
    IsBasis b₁ → IsBasis b₂ →
    ∃ j : Fin n,
      IsBasis (Function.update b₁ i (b₂ j)) ∧
      IsBasis (Function.update b₂ j (b₁ i))

/-- **Rota's Basis Conjecture for a Rank-`n` Matroid**:
Given `n` bases `B_0, ..., B_{n-1}`, there exist permutations `π_0, ..., π_{n-1} ∈ S_n` such that
every rainbow column `i ↦ B_i (π_i j)` (`j : Fin n`) is a basis. -/
def RotaMatroidConjecture {n : ℕ} {α : Type*} (M : SymmetricExchangeMatroid n α) : Prop :=
  ∀ B : Fin n → Fin n → α,
    (∀ i : Fin n, M.IsBasis (B i)) →
    ∃ π : Fin n → Equiv.Perm (Fin n), ∀ j : Fin n, M.IsBasis (fun i => B i (π i j))

/-- **Unconditional Rank-0 Rota's Basis Conjecture** over every field `K`. -/
theorem rotaVectorSpaceConjecture_zero (K : Type*) [Field K] :
    RotaVectorSpaceConjecture K 0 := by
  intro _ _
  exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩

/-- **Unconditional Rank-1 Rota's Basis Conjecture** over every field `K`. -/
theorem rotaVectorSpaceConjecture_one (K : Type*) [Field K] :
    RotaVectorSpaceConjecture K 1 := by
  intro A hA
  refine ⟨fun _ => Equiv.refl (Fin 1), fun j => ?_⟩
  fin_cases j
  dsimp
  have h0 := hA 0
  have heq : transversalMatrix A (fun _ => Equiv.refl (Fin 1)) 0 = A 0 := by
    ext i k; fin_cases i; rfl
  rwa [heq]

/-- **Unconditional Rank-2 Rota's Basis Conjecture over Every Field `K` (All Characteristics)**:
Even in characteristic `2` (where the Alon–Tarsi constant `AT(2) = 2` vanishes modulo `2`),
`RBC(K, 2)` holds unconditionally. -/
theorem rotaVectorSpaceConjecture_two (K : Type*) [Field K] :
    RotaVectorSpaceConjecture K 2 := by
  intro A hA
  set P := (A 1)⁻¹
  have hA1_unit : IsUnit (A 1).det := (isUnit_iff_ne_zero).mpr (hA 1)
  set B : Fin 2 → Matrix (Fin 2) (Fin 2) K := fun i => A i * P
  have hB1 : B 1 = 1 := Matrix.mul_nonsing_inv (A 1) hA1_unit
  have hdet_mul : (A 1).det * P.det = 1 := by
    rw [← Matrix.det_mul, show A 1 * P = B 1 from rfl, hB1, Matrix.det_one]
  have hP_det : P.det ≠ 0 := right_ne_zero_of_mul (hdet_mul ▸ one_ne_zero)
  have hP_unit : IsUnit P.det := (isUnit_iff_ne_zero).mpr hP_det
  have hB0_det : (B 0).det ≠ 0 := by
    dsimp [B]
    rw [Matrix.det_mul]
    exact mul_ne_zero (hA 0) hP_det
  rw [Matrix.det_fin_two] at hB0_det
  have hcase : (B 0 0 1 ≠ 0 ∧ B 0 1 0 ≠ 0) ∨ (B 0 0 0 ≠ 0 ∧ B 0 1 1 ≠ 0) := by
    by_cases h1 : B 0 0 0 * B 0 1 1 = 0
    · left
      have h2 : B 0 0 1 * B 0 1 0 ≠ 0 := by
        intro h0; rw [h1, h0, sub_zero] at hB0_det; exact hB0_det rfl
      exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
    · right
      exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
  have hB_sol : ∃ π : Fin 2 → Equiv.Perm (Fin 2), IsRotaTransversal B π := by
    rcases hcase with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · refine ⟨fun _ => Equiv.refl (Fin 2), fun j => (isUnit_iff_ne_zero).mpr ?_⟩
      fin_cases j <;> dsimp
      · rw [Matrix.det_fin_two]
        have r10 : transversalMatrix B (fun _ => Equiv.refl (Fin 2)) 0 1 0 = 1 := by
          change B 1 0 0 = 1; rw [hB1]; rfl
        have r11 : transversalMatrix B (fun _ => Equiv.refl (Fin 2)) 0 1 1 = 0 := by
          change B 1 0 1 = 0; rw [hB1]; rfl
        have r01 : transversalMatrix B (fun _ => Equiv.refl (Fin 2)) 0 0 1 = B 0 0 1 := rfl
        rw [r10, r11, r01, mul_zero, zero_sub, mul_one]
        exact neg_ne_zero.mpr h01
      · rw [Matrix.det_fin_two]
        have r10 : transversalMatrix B (fun _ => Equiv.refl (Fin 2)) 1 1 0 = 0 := by
          change B 1 1 0 = 0; rw [hB1]; rfl
        have r11 : transversalMatrix B (fun _ => Equiv.refl (Fin 2)) 1 1 1 = 1 := by
          change B 1 1 1 = 1; rw [hB1]; rfl
        have r00 : transversalMatrix B (fun _ => Equiv.refl (Fin 2)) 1 0 0 = B 0 1 0 := rfl
        rw [r10, r11, r00, mul_one, mul_zero, sub_zero]
        exact h10
    · let π : Fin 2 → Equiv.Perm (Fin 2) :=
        fun i => if i = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
      refine ⟨π, fun j => (isUnit_iff_ne_zero).mpr ?_⟩
      fin_cases j <;> dsimp
      · rw [Matrix.det_fin_two]
        have r10 : transversalMatrix B π 0 1 0 = 0 := by
          change B 1 1 0 = 0; rw [hB1]; rfl
        have r11 : transversalMatrix B π 0 1 1 = 1 := by
          change B 1 1 1 = 1; rw [hB1]; rfl
        have r00 : transversalMatrix B π 0 0 0 = B 0 0 0 := rfl
        rw [r10, r11, r00, mul_one, mul_zero, sub_zero]
        exact h00
      · rw [Matrix.det_fin_two]
        have r10 : transversalMatrix B π 1 1 0 = 1 := by
          change B 1 0 0 = 1; rw [hB1]; rfl
        have r11 : transversalMatrix B π 1 1 1 = 0 := by
          change B 1 0 1 = 0; rw [hB1]; rfl
        have r01 : transversalMatrix B π 1 0 1 = B 0 1 1 := rfl
        rw [r10, r11, r01, mul_zero, zero_sub, mul_one]
        exact neg_ne_zero.mpr h11
  rcases hB_sol with ⟨π, hπB⟩
  have hπA : IsRotaTransversal A π := (isRotaTransversal_mul_right_iff A hP_unit π).mp hπB
  exact ⟨π, fun j => (isUnit_iff_ne_zero).mp (hπA j)⟩

/-- **Unconditional Rank-2 Rota's Basis Conjecture for All Symmetric-Exchange Matroids**:
Brualdi's symmetric exchange on element `0` of `B_0` directly decomposes `(B_0, B_1)` into two
disjoint rainbow bases. -/
theorem rotaMatroidConjecture_two {α : Type*} (M : SymmetricExchangeMatroid 2 α) :
    RotaMatroidConjecture M := by
  intro B hB
  obtain ⟨j, hj1, hj2⟩ := M.symm_exchange (B 0) (B 1) 0 (hB 0) (hB 1)
  fin_cases j <;> dsimp at hj1 hj2
  · let π : Fin 2 → Equiv.Perm (Fin 2) :=
      fun i => if i = 0 then Equiv.swap 0 1 else Equiv.refl (Fin 2)
    refine ⟨π, fun k => ?_⟩
    fin_cases k <;> dsimp
    · have hswap := M.perm_closed _ (Equiv.swap 0 1) hj1
      convert hswap using 1
      ext i; fin_cases i <;> rfl
    · convert hj2 using 1
      ext i; fin_cases i <;> rfl
  · let π : Fin 2 → Equiv.Perm (Fin 2) := fun _ => Equiv.refl (Fin 2)
    refine ⟨π, fun k => ?_⟩
    fin_cases k <;> dsimp
    · have hswap := M.perm_closed _ (Equiv.swap 0 1) hj2
      convert hswap using 1
      ext i; fin_cases i <;> rfl
    · have hswap := M.perm_closed _ (Equiv.swap 0 1) hj1
      convert hswap using 1
      ext i; fin_cases i <;> rfl

/-- **Greedy Sequential / Online Rainbow-Basis Deadlock Barrier at Rank `n = 3`**
(cf. Heinig, *arXiv:1312.5953*, 2014):
Over **every** field `K`, there exist three bases `A_0, A_1, A_2` of `K^3` such that greedily
extracting two valid disjoint rainbow bases in columns `0` and `1` (`π_i(0) = 0`, `π_i(1) = 1`)
leaves a linearly dependent residual column `2` (`det = 0`), even though a global Rota
rearrangement exists (`π_2 = swap 0 2` makes all three columns invertible). -/
theorem exists_greedy_sequential_deadlock_rank_three (K : Type*) [Field K] :
    ∃ A : Fin 3 → Matrix (Fin 3) (Fin 3) K,
      (∀ i : Fin 3, (A i).det ≠ 0) ∧
      (transversalMatrix A (fun _ => Equiv.refl (Fin 3)) 0).det ≠ 0 ∧
      (transversalMatrix A (fun _ => Equiv.refl (Fin 3)) 1).det ≠ 0 ∧
      (transversalMatrix A (fun _ => Equiv.refl (Fin 3)) 2).det = 0 := by
  let A0 : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  let A1 : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  let A2 : Matrix (Fin 3) (Fin 3) K := !![0, 1, 1; 1, 0, 0; 1, 0, 1]
  let A : Fin 3 → Matrix (Fin 3) (Fin 3) K := ![A0, A1, A2]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [A, A0, A1, A2, Matrix.det_fin_three]
  · simp [A, A0, A1, A2, transversalMatrix, Matrix.det_fin_three]
  · simp [A, A0, A1, A2, transversalMatrix, Matrix.det_fin_three]
  · simp [A, A0, A1, A2, transversalMatrix, Matrix.det_fin_three]

end TruthMines.RotaBasisConjecture
