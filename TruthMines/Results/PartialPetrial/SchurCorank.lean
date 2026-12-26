module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Elimination of an invertible block preserves corank

Projection onto the remaining coordinates identifies the kernel of the block
matrix with the kernel of its Schur complement.
-/

@[expose] public section

namespace TruthMines.Results.PartialPetrial

open Matrix

theorem block_mulVec_eq_zero_iff
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) [Invertible A] (x : m ⊕ n → K) :
    fromBlocks A B C D *ᵥ x = 0 ↔
      x ∘ Sum.inl = -((⅟ A * B) *ᵥ (x ∘ Sum.inr)) ∧
        (D - C * ⅟ A * B) *ᵥ (x ∘ Sum.inr) = 0 := by
  rw [fromBlocks_mulVec]
  have split (f : m → K) (g : n → K) :
      Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
    constructor
    · intro h
      exact ⟨funext (fun i => congrFun h (.inl i)), funext (fun i => congrFun h (.inr i))⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      cases i <;> rfl
  rw [split]
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  change A *ᵥ u + B *ᵥ v = 0 ∧ C *ᵥ u + D *ᵥ v = 0 ↔
    u = -((⅟ A * B) *ᵥ v) ∧ (D - C * ⅟ A * B) *ᵥ v = 0
  have top : A *ᵥ u + B *ᵥ v = 0 ↔ u = -((⅟ A * B) *ᵥ v) := by
    constructor
    · intro h
      have hu := congrArg (fun z => ⅟ A *ᵥ z) (eq_neg_of_add_eq_zero_left h)
      simpa only [mulVec_neg, mulVec_mulVec, invOf_mul_self, one_mulVec] using hu
    · intro h
      rw [h, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul,
        neg_add_cancel]
  rw [top]
  apply and_congr_right
  intro h
  rw [h, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, sub_mulVec, sub_eq_add_neg, add_comm]

/-- Projection to the remaining coordinates is a linear equivalence on the kernels. -/
noncomputable def schurKernelEquiv
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) [Invertible A] :
    LinearMap.ker (fromBlocks A B C D).mulVecLin ≃ₗ[K]
      LinearMap.ker (D - C * ⅟ A * B).mulVecLin := by
  let source := LinearMap.ker (fromBlocks A B C D).mulVecLin
  let target := LinearMap.ker (D - C * ⅟ A * B).mulVecLin
  have membership (x : m ⊕ n → K) :
      x ∈ source ↔ x ∘ Sum.inl = -((⅟ A * B) *ᵥ (x ∘ Sum.inr)) ∧
        x ∘ Sum.inr ∈ target :=
    block_mulVec_eq_zero_iff A B C D x
  let project : source →ₗ[K] target :=
    { toFun := fun x => ⟨x.val ∘ Sum.inr, ((membership x.val).mp x.property).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective project
  constructor
  · intro x y h
    have hr : x.val ∘ Sum.inr = y.val ∘ Sum.inr := congrArg Subtype.val h
    have hl : x.val ∘ Sum.inl = y.val ∘ Sum.inl := by
      rw [((membership x.val).mp x.property).1, ((membership y.val).mp y.property).1, hr]
    exact Subtype.ext (funext fun
      | .inl i => congrFun hl i
      | .inr i => congrFun hr i)
  · intro y
    let x := Sum.elim (-((⅟ A * B) *ᵥ y.val)) y.val
    have hx : x ∈ source := (membership x).mpr ⟨rfl, y.property⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem corank_eq_finrank_ker {K ι : Type*} [Field K] [Fintype ι]
    (M : Matrix ι ι K) :
    Fintype.card ι - M.rank = Module.finrank K (LinearMap.ker M.mulVecLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  change M.rank + _ = Fintype.card ι at h
  omega

/-- The corank of a square block matrix equals that of its Schur complement. -/
theorem corank_fromBlocks_proof
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) [Invertible A] :
    Fintype.card (m ⊕ n) - (fromBlocks A B C D).rank =
      Fintype.card n - (D - C * ⅟ A * B).rank := by
  rw [corank_eq_finrank_ker, corank_eq_finrank_ker]
  exact (schurKernelEquiv A B C D).finrank_eq

/-- A subdivision vertex with diagonal one can be eliminated. Its two
neighbors get their diagonals toggled and an edge toggled between them. -/
theorem corank_subdivision_1_proof
    {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n (ZMod 2)) (u b : n) :
    let e (v : n) : n → ZMod 2 := Pi.single v 1
    let B : Matrix (Fin 1) n (ZMod 2) := Matrix.of ![e u + e b]
    Fintype.card (Fin 1 ⊕ n) - (fromBlocks 1 B Bᵀ D).rank =
      Fintype.card n - (D + Matrix.of (fun i j =>
        (e u i + e b i) * (e u j + e b j))).rank := by
  let e (v : n) : n → ZMod 2 := Pi.single v 1
  let B : Matrix (Fin 1) n (ZMod 2) := Matrix.of ![e u + e b]
  let : Invertible (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := ⟨1, mul_one _, one_mul _⟩
  change Fintype.card (Fin 1 ⊕ n) - (fromBlocks 1 B Bᵀ D).rank = _
  rw [corank_fromBlocks_proof (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) B Bᵀ D,
    invOf_one, Matrix.mul_one]
  congr 2
  ext i j
  simp [sub_eq_add_neg, Matrix.mul_apply, B, e]

/-- With diagonal zero at the first of two subdivision vertices, eliminating
both toggles the edge between the outer neighbors. The second removed
diagonal is added to the first outer neighbor's diagonal. -/
theorem corank_subdivision_2_proof
    {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n (ZMod 2))
    (u c : n) (d : ZMod 2) :
    let e (v : n) : n → ZMod 2 := Pi.single v 1
    let B : Matrix (Fin 2) n (ZMod 2) := Matrix.of ![e u, e c]
    Fintype.card (Fin 2 ⊕ n) - (fromBlocks !![0, 1; 1, d] B Bᵀ D).rank =
      Fintype.card n - (D + Matrix.of (fun i j =>
        d * e u i * e u j + e c i * e u j + e u i * e c j)).rank := by
  let e (v : n) : n → ZMod 2 := Pi.single v 1
  let B : Matrix (Fin 2) n (ZMod 2) := Matrix.of ![e u, e c]
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, d]
  let P : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![d, 1; 1, 0]
  have hd : d + d = 0 := by
    calc
      d + d = d + -d := by rw [ZMod.neg_eq_self_mod_two]
      _ = 0 := add_neg_cancel d
  have AP : A * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_two, hd]
  have PA : P * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_two, hd]
  let : Invertible A := ⟨P, PA, AP⟩
  change Fintype.card (Fin 2 ⊕ n) - (fromBlocks A B Bᵀ D).rank = _
  rw [corank_fromBlocks_proof A B Bᵀ D, invOf_eq_right_inv AP]
  congr 2
  ext i j
  simp [sub_eq_add_neg, Matrix.mul_apply, Fin.sum_univ_two, B, P]
  ring

end TruthMines.Results.PartialPetrial
