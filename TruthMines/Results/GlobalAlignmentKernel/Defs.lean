module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.GlobalAlignmentKernel.Statement

/-!
# Core Definitions for the Global Alignment Kernel

This module defines the true global alignment kernel on nonempty words over an arbitrary alphabet
`α` (with no proxy), directly from explicit alignment paths in the discrete grid with steps
`(1, 0)`, `(0, 1)`, and `(1, 1)` visiting each cell once:

* `NonemptyWord α`: a nonempty word of length `predLen + 1 ≥ 1` with letters `Fin (predLen + 1) → α`;
* `AlignmentPath m n`: an explicit list of grid cells in `Fin (m + 1) × Fin (n + 1)` starting at
  `(0, 0)`, ending at `(Fin.last m, Fin.last n)`, and advancing at each step by `(1, 0)`, `(0, 1)`,
  or `(1, 1)`;
* `globalAlignmentKernel k u v`: the exact path sum `∑ π : AlignmentPath m n, ∏ cell ∈ π, k(u_i, v_j)`;
* `IsLocalKernel k`, `geomTransform k x y := k x y / (1 + k x y)`, `IsKernelPSD`, `constWord`, and
  `pairWord`.

We also establish the exact `Fintype (AlignmentPath m n)` instance, symmetry of
`globalAlignmentKernel`, the dynamic-programming recurrence from the true path set, and the exact
3-path formula for length-2 words.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.GlobalAlignmentKernel

/-! ### Nonempty words, local kernels, and PSD predicates -/

lemma geomTransform_symm {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k) (x y : α) :
    geomTransform k x y = geomTransform k y x := by
  unfold geomTransform
  rw [hk.1 x y]

lemma geomTransform_nonneg {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k) (x y : α) :
    0 ≤ geomTransform k x y := by
  unfold geomTransform
  exact div_nonneg (hk.2 x y) (by linarith [hk.2 x y])

lemma geomTransform_lt_one {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k) (x y : α) :
    geomTransform k x y < 1 := by
  unfold geomTransform
  rw [div_lt_one (by linarith [hk.2 x y])]
  linarith

lemma geomTransform_div_one_sub {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k) (x y : α) :
    geomTransform k x y / (1 - geomTransform k x y) = k x y := by
  unfold geomTransform
  have hpos : (0 : ℝ) < 1 + k x y := by linarith [hk.2 x y]
  have hne : 1 + k x y ≠ 0 := ne_of_gt hpos
  have hsub_mul : (1 - k x y / (1 + k x y)) * (1 + k x y) = 1 := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hne]
    ring
  have hsub_ne : 1 - k x y / (1 + k x y) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hsub_mul
    exact zero_ne_one hsub_mul
  rw [div_eq_iff hsub_ne]
  have hinv : 1 - k x y / (1 + k x y) = 1 / (1 + k x y) := by
    rw [eq_div_iff hne]
    exact hsub_mul
  rw [hinv, mul_one_div]

/-- Transpose an alignment path across the diagonal `(i, j) ↦ (j, i)`. -/
def AlignmentPath.swap {m n : ℕ} (π : AlignmentPath m n) : AlignmentPath n m where
  cells := π.cells.map Prod.swap
  nonempty := by simp [π.nonempty]
  head_eq := by
    obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil π.nonempty
    have ha : a = (0, 0) := by have := π.head_eq; simp [h] at this; exact this
    simp [h, ha]
  last_eq := by
    rw [List.getLast_map, π.last_eq]
    rfl
  chain_step := by
    rw [List.isChain_map]
    exact π.chain_step.imp fun _ _ h ↦ by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨h2, h1⟩)

def alignmentPathSwapEquiv (m n : ℕ) : AlignmentPath m n ≃ AlignmentPath n m where
  toFun := AlignmentPath.swap
  invFun := AlignmentPath.swap
  left_inv π := by ext1; simp [AlignmentPath.swap, List.map_map]
  right_inv π := by ext1; simp [AlignmentPath.swap, List.map_map]

/-- Symmetry of the global alignment kernel whenever `k` is symmetric. -/
lemma globalAlignmentKernel_symm {α : Type*} {k : α → α → ℝ}
    (hsym : ∀ x y : α, k x y = k y x) (u v : NonemptyWord α) :
    globalAlignmentKernel k u v = globalAlignmentKernel k v u := by
  unfold globalAlignmentKernel
  rw [← Equiv.sum_comp (alignmentPathSwapEquiv u.predLen v.predLen)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  change pathWeight k u.letter v.letter π = pathWeight k v.letter u.letter π.swap
  simp only [pathWeight, AlignmentPath.swap, List.map_map]
  congr 1
  refine List.map_congr_left fun cell _ ↦ ?_
  exact hsym _ _

/-- Prefix of a word of length `m + 2` (dropping the last letter). -/
def initWord {α : Type*} {m : ℕ} (u : Fin (m + 2) → α) : NonemptyWord α :=
  ⟨m, fun i ↦ u i.castSucc⟩

lemma globalAlignmentKernel_zero_zero {α : Type*} (k : α → α → ℝ)
    (u v : Fin 1 → α) :
    globalAlignmentKernel k ⟨0, u⟩ ⟨0, v⟩ = k (u 0) (v 0) := by
  unfold globalAlignmentKernel
  rw [← Equiv.sum_comp alignmentPathZeroZeroEquiv.symm]
  simp [alignmentPathZeroZeroEquiv, AlignmentPath.singletonZero, pathWeight]

lemma globalAlignmentKernel_succ_zero {α : Type*} (k : α → α → ℝ) {m : ℕ}
    (u : Fin (m + 2) → α) (v : Fin 1 → α) :
    globalAlignmentKernel k ⟨m + 1, u⟩ ⟨0, v⟩ =
      k (u (Fin.last (m + 1))) (v 0) * globalAlignmentKernel k (initWord u) ⟨0, v⟩ := by
  unfold globalAlignmentKernel
  rw [← Equiv.sum_comp (alignmentPathSuccZeroEquiv m).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [alignmentPathSuccZeroEquiv, Equiv.coe_fn_symm_mk,
    pathWeight, extendLeft, liftCellsLeft, initWord, List.map_append, List.map_map,
    List.prod_append, List.map_singleton, List.prod_singleton]
  have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [h0, mul_comm]
  rfl

lemma globalAlignmentKernel_zero_succ {α : Type*} (k : α → α → ℝ) {n : ℕ}
    (u : Fin 1 → α) (v : Fin (n + 2) → α) :
    globalAlignmentKernel k ⟨0, u⟩ ⟨n + 1, v⟩ =
      k (u 0) (v (Fin.last (n + 1))) * globalAlignmentKernel k ⟨0, u⟩ (initWord v) := by
  unfold globalAlignmentKernel
  rw [← Equiv.sum_comp (alignmentPathZeroSuccEquiv n).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [alignmentPathZeroSuccEquiv, Equiv.coe_fn_symm_mk,
    pathWeight, extendRight, liftCellsRight, initWord, List.map_append, List.map_map,
    List.prod_append, List.map_singleton, List.prod_singleton]
  have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [h0, mul_comm]
  rfl

/-- Exact dynamic-programming recurrence of the global alignment kernel on `(m + 2) × (n + 2)`. -/
lemma globalAlignmentKernel_succ_succ {α : Type*} (k : α → α → ℝ) {m n : ℕ}
    (u : Fin (m + 2) → α) (v : Fin (n + 2) → α) :
    globalAlignmentKernel k ⟨m + 1, u⟩ ⟨n + 1, v⟩ =
      k (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
        (globalAlignmentKernel k (initWord u) ⟨n + 1, v⟩ +
         globalAlignmentKernel k ⟨m + 1, u⟩ (initWord v) +
         globalAlignmentKernel k (initWord u) (initWord v)) := by
  unfold globalAlignmentKernel
  rw [← Equiv.sum_comp (alignmentPathSuccSuccEquiv m n).symm, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hL : ∀ π : AlignmentPath m (n + 1),
      pathWeight k u v (extendLeft π) =
        k (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
          pathWeight k (initWord u).letter v π := by
    intro π
    simp only [pathWeight, extendLeft, liftCellsLeft, initWord, List.map_append, List.map_map,
      List.prod_append, List.map_singleton, List.prod_singleton]
    rw [mul_comm]; rfl
  have hR : ∀ π : AlignmentPath (m + 1) n,
      pathWeight k u v (extendRight π) =
        k (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
          pathWeight k u (initWord v).letter π := by
    intro π
    simp only [pathWeight, extendRight, liftCellsRight, initWord, List.map_append, List.map_map,
      List.prod_append, List.map_singleton, List.prod_singleton]
    rw [mul_comm]; rfl
  have hD : ∀ π : AlignmentPath m n,
      pathWeight k u v (extendDiag π) =
        k (u (Fin.last (m + 1))) (v (Fin.last (n + 1))) *
          pathWeight k (initWord u).letter (initWord v).letter π := by
    intro π
    simp only [pathWeight, extendDiag, liftCellsDiag, initWord, List.map_append, List.map_map,
      List.prod_append, List.map_singleton, List.prod_singleton]
    rw [mul_comm]; rfl
  simp only [alignmentPathSuccSuccEquiv, Equiv.coe_fn_symm_mk]
  dsimp only [initWord] at hL hR hD ⊢
  simp_rw [hL, hR, hD, ← Finset.mul_sum]
  rw [mul_add, mul_add, add_assoc]
  convert rfl <;> (ext x; exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ Finset.mem_univ x⟩)

/-- Exact 3-alignment formula on two words of length 2. -/
lemma globalAlignmentKernel_pairWord {α : Type*} (k : α → α → ℝ) (a₁ a₂ b₁ b₂ : α) :
    globalAlignmentKernel k (pairWord a₁ a₂) (pairWord b₁ b₂) =
      k a₁ b₁ * k a₂ b₂ * (1 + k a₁ b₂ + k a₂ b₁) := by
  unfold pairWord
  rw [globalAlignmentKernel_succ_succ]
  unfold initWord
  rw [globalAlignmentKernel_zero_succ, globalAlignmentKernel_succ_zero]
  unfold initWord
  rw [globalAlignmentKernel_zero_zero]
  simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, ↓reduceIte, Nat.add_eq_zero_iff,
    one_ne_zero, and_false]
  ring

end TruthMines.Results.GlobalAlignmentKernel
