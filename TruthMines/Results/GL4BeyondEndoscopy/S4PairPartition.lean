-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Monomial Pair-Partition Decomposition of the $S_4$ Augmentation Representation

For any quartic field $E = \mathbb{Q}[X]/(P(X))$ ($P$ irreducible of degree $4$) with Galois
closure $M / \mathbb{Q}$ and transitive Galois group $G = \operatorname{Gal}(M / \mathbb{Q})
\hookrightarrow S_4$, the $3$-dimensional augmentation representation
$V_3 = \operatorname{Ind}_{G_0}^G(\mathbf{1}) \ominus \mathbf{1}_G$ is spanned by the three signed
pair-partition vectors
* $v_0 = (1, 1, -1, -1)$,
* $v_1 = (1, -1, 1, -1)$,
* $v_2 = (1, -1, -1, 1)$.

Every $\sigma \in S_4$ permutes the three orthogonal lines $\{\mathbb{Z} v_0, \mathbb{Z} v_1,
\mathbb{Z} v_2\}$ monomially with signs in $\{\pm 1\}$. Moreover, for **every** transitive subgroup
$G \le S_4$ and every $j \in \{0, 1, 2\}$, the stabilizer sign character
$\chi_j : \operatorname{Stab}_G(j) \to \{\pm 1\}$ is **non-trivial** ($\exists h \in
\operatorname{Stab}_G(j),\, \chi_j(h) = -1$), decomposing $\zeta_E(s)/\zeta_{\mathbb{Q}}(s)$ into a
product of $1, 2,$ or $3$ non-trivial **quadratic** (`index = 2`) Hecke $L$-functions over
intermediate subfields of $M$ (Uchida / van der Waall, 1975).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open scoped BigOperators

/-- The three orthogonal signed pair-partition basis vectors of `{x ∈ ℤ^4 : ∑_i x_i = 0}`:
`v₀ = (1, 1, -1, -1)`, `v₁ = (1, -1, 1, -1)`, `v₂ = (1, -1, -1, 1)`. -/
def s4PairVec (j : Fin 3) (i : Fin 4) : ℤ :=
  match j, i with
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
  | 2, 0 => 1  | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

/-- Normalized inner-product matrix entry `M(σ)_{j, k} = (1/4) ∑_{i : Fin 4} v_j(i) v_k(σ⁻¹ i)`
representing the action of `σ ∈ S_4` on the basis `(v₀, v₁, v₂)`. -/
def s4PairMatrix (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun j k => (∑ i : Fin 4, s4PairVec j i * s4PairVec k (σ⁻¹ i)) / 4

/-- `s4PairMatrix` is a `3 × 3` integer matrix representation of `S_4`:
`s4PairMatrix 1 = 1` and `s4PairMatrix (σ * τ) = s4PairMatrix σ * s4PairMatrix τ`. -/
theorem s4PairMatrix_one : s4PairMatrix (1 : Equiv.Perm (Fin 4)) = 1 := by
  decide

theorem s4PairMatrix_mul (σ τ : Equiv.Perm (Fin 4)) :
    s4PairMatrix (σ * τ) = s4PairMatrix σ * s4PairMatrix τ := by
  revert σ τ
  decide

/-- Every `s4PairMatrix σ` is a signed monomial matrix: each column `k` has a unique line
`j` where `s4PairMatrix σ j k ∈ {1, -1}` and `0` elsewhere. -/
theorem s4PairMatrix_isSignedMonomial (σ : Equiv.Perm (Fin 4)) (k : Fin 3) :
    ∃ j : Fin 3, (s4PairMatrix σ j k = 1 ∨ s4PairMatrix σ j k = -1) ∧
      ∀ j' : Fin 3, j' ≠ j → s4PairMatrix σ j' k = 0 := by
  revert σ k
  decide

/-- Exact augmentation character identity on `S_4`: for every `σ ∈ S_4`,
`Tr(s4PairMatrix σ) = |{i ∈ Fin 4 : σ i = i}| - 1`. -/
theorem s4PairMatrix_trace_eq_fixedPoints_sub_one (σ : Equiv.Perm (Fin 4)) :
    Matrix.trace (s4PairMatrix σ) =
      ((Finset.univ.filter (fun i : Fin 4 => σ i = i)).card : ℤ) - 1 := by
  revert σ
  decide

/-- The action of `σ ∈ S_4` on the `k`-th pair-partition vector equals
`∑_j M(σ)_{j, k} v_j` pointwise on `Fin 4`. -/
theorem s4PairVec_perm_decomp (σ : Equiv.Perm (Fin 4)) (k : Fin 3) (i : Fin 4) :
    s4PairVec k (σ⁻¹ i) = ∑ j : Fin 3, s4PairMatrix σ j k * s4PairVec j i := by
  revert σ k i
  decide

private lemma s4PairVec_perm_sum_zero (g : Equiv.Perm (Fin 4)) (k : Fin 3) :
    (∑ i : Fin 4, s4PairVec k (g⁻¹ i)) = 0 := by
  revert g k
  decide

private lemma s4PairVec_diag_inner (g : Equiv.Perm (Fin 4)) (k : Fin 3) :
    (∑ i : Fin 4, s4PairVec k i * s4PairVec k (g⁻¹ i)) = 4 * s4PairMatrix g k k := by
  revert g k
  decide

private lemma s4PairMatrix_diag_cases (g : Equiv.Perm (Fin 4)) (k : Fin 3) :
    (s4PairMatrix g k k = 0) ∨
    ((∀ j : Fin 3, j ≠ k → s4PairMatrix g j k = 0) ∧
      (s4PairMatrix g k k = 1 ∨ s4PairMatrix g k k = -1)) := by
  revert g k
  decide

/-- **Non-triviality of every stabilizer quadratic character for every transitive `G ≤ S_4`**:
For any subgroup `G ≤ S_4` acting transitively on `Fin 4` (including `C_4, V_4, D_4, A_4, S_4`,
covering non-normal quartic extensions such as `ℚ(⁴√2)` with `G = D_4`) and every pair-partition
line `k ∈ {0, 1, 2}`, there exists an element `h ∈ G` stabilizing line `k` with eigenvalue `-1`
(`s4PairMatrix h k k = -1`), ensuring every induced 1D factor in `ζ_E(s) / ζ_ℚ(s)` is a non-trivial
index-2 quadratic Hecke `L`-function (holomorphic at `s = 1` as well as on `ℂ \ {1}`). -/
theorem exists_neg_one_in_lineStabilizer_of_transitive
    (G : Subgroup (Equiv.Perm (Fin 4)))
    (hTrans : ∀ i : Fin 4, ∃ g ∈ G, g 0 = i)
    (k : Fin 3) :
    ∃ h ∈ G, (∀ j : Fin 3, j ≠ k → s4PairMatrix h j k = 0) ∧ s4PairMatrix h k k = -1 := by
  classical
  by_contra hNoNeg
  push Not at hNoNeg
  let S (i : Fin 4) : ℤ :=
    ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ∈ G), s4PairVec k (g⁻¹ i)
  have hS_const (i : Fin 4) : S i = S 0 := by
    obtain ⟨g₀, hg₀, rfl⟩ := hTrans i
    dsimp only [S]
    refine Finset.sum_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, G.mul_mem (G.inv_mem hg₀) hg.2⟩
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel heq
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨g₀ * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mul_mem hg₀ hg.2⟩, ?_⟩
      simp
    · intro g _
      have hperm : (g₀⁻¹ * g)⁻¹ 0 = g⁻¹ (g₀ 0) := by
        change (g⁻¹ * g₀) 0 = g⁻¹ (g₀ 0); rfl
      rw [hperm]
  have hS_sum_zero : (∑ i : Fin 4, S i) = 0 := by
    dsimp only [S]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun g _ => s4PairVec_perm_sum_zero g k
  have hS0 : S 0 = 0 := by
    have h4 : (∑ i : Fin 4, S i) = 4 * S 0 := by
      simp_rw [hS_const]
      simp
    omega
  have hS_all_zero (i : Fin 4) : S i = 0 := by rw [hS_const i, hS0]
  have hinner_zero : (∑ i : Fin 4, s4PairVec k i * S i) = 0 := by
    simp [hS_all_zero]
  have hinner_eq :
      (∑ i : Fin 4, s4PairVec k i * S i) =
        4 * ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ∈ G),
          s4PairMatrix g k k := by
    dsimp only [S]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => s4PairVec_diag_inner g k
  have hnonneg : ∀ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ∈ G),
      0 ≤ s4PairMatrix g k k := by
    intro g hg
    rw [Finset.mem_filter] at hg
    rcases s4PairMatrix_diag_cases g k with h0 | ⟨hstab, h1 | hm1⟩
    · omega
    · omega
    · exfalso; exact hNoNeg g hg.2 hstab hm1
  have h1_mem : (1 : Equiv.Perm (Fin 4)) ∈
      Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ∈ G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.one_mem⟩
  have h1_val : s4PairMatrix (1 : Equiv.Perm (Fin 4)) k k = 1 := by
    rw [s4PairMatrix_one]; simp
  have hsum_pos :
      0 < ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ∈ G),
        s4PairMatrix g k k := by
    have hle := Finset.single_le_sum hnonneg h1_mem
    omega
  omega

end TruthMines.Results.GL4BeyondEndoscopy
