import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.ConeSeparation
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection
import TruthMines.QuquartPPTSchmidtNumber.DirectAndMapReductions
import TruthMines.QuquartPPTSchmidtNumber.ChoiPeelOff
import TruthMines.QuquartPPTSchmidtNumber.RankBoundedPeelOff

/-!
# Simultaneous `2 × 2` Schur-Complement Criteria, Canonical Rank-`{3, 4}` Normalizations, and Non-Block-Diagonal Hook-Compression Obstructions

Advances both the **operator-algebraic dual positive-map route** and the **primal deficient-span
subspace / matrix-net route** for **Open Quantum Problems E35**
(`https://openquantumproblems.com/p/E35`, `M_PPT(4, 4)`) and **Yang–Leung–Tang Question 3.9**
(`arXiv:1603.03534`, `M_PPT(3, 4)`):

## Main results
1. **Two-Way Domain/Codomain `GL_m(ℂ) × GL_n(ℂ)` Invariance and Canonical Rank-`{3, 4}`
   Normalization** (`codomainCongruenceMap`, `exists_invertible_conj_eq_canonicalProj`,
   `exists_normalized_twoPositive_indecomposable_fin_succ_fin4`):
   invertible domain and codomain congruences `X ↦ G Φ(H X Hᴴ) Gᴴ` preserve `IsKPositive k`,
   `IsCompletelyPositive`, `IsDecomposableMap`, and pure-image operator rank in both directions.
   Combining this with the uniform pure-image rank-`≥ 3` reduction (`RankBoundedPeelOff.lean`)
   proves that every `2`-positive indecomposable map `M_{d+1}(ℂ) → M_4(ℂ)` with uniform pure-image
   rank `> 2` normalizes to **either**:
   * **Rank-`4` interior anchor**: `Φ'(E_{last, last}) = 1` (`I_4`), or
   * **Constant rank-`3` projective bundle**: `Φ'(E_{last, last}) = rankThreeProj4`
     (`diag(1, 1, 1, 0)`) with *every* nonzero pure state `pureProj v` mapped to exact rank `3`.
2. **Closed-Form Simultaneous `2 × 2` Schur-Complement `2`-Positivity Equivalences**
   (`choiRankLift`, `isTwoPositive_choiRankLift_iff_forall_schur`,
   `isTwoPositive_choiProjectionLift_iff_normSq`,
   `isTwoPositive_choiIdentityLift_iff_orthonormal`,
   `choiRankThreeLift_kernel_pair_schur_nonneg`):
   derives the exact quadratic-form factorization of `choiRankLift A D`, proves `psdPseudoInv P = P`
   for every Hermitian idempotent `P`, and eliminates the auxiliary Schur scalars `(z₁, z₂) ∈ ℂ²`
   in closed form to characterize `2`-positivity of `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D`
   via the residual Euclidean norm outside every `2`-dimensional orthonormal subspace
   `span(e₁, e₂) ⊆ ℂ^{r+2}`.
3. **In-Range Kernel-Orthogonal Witnesses and Non-Block-Diagonal Hook-Compression Union Theorem**
   (`not_inSchmidtCone_of_ker_orthog_witness`, `not_inSchmidtCone_of_hermitian_null_on_ker_orthog`,
   `inSchmidtCone_of_isPPT_hook_compression_union`,
   `inSchmidtCone_of_isPPT_general_hook_compression_union`):
   proves that every bipartite `IsPPT` operator supported on an arbitrary (orthogonal or oblique
   `GL_m(ℂ) × GL_n(ℂ)`) non-block-diagonal hook-compression union `S_{row(P)} + S_{col(Q)}`
   (`localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0` with `rank(P) ≤ k₁`, `rank(Q) ≤ k₂`)
   has vanishing cross-coherence under partial-transpose positivity, splits via a chordal
   Moore–Penrose Schur complement into `ρ = ρ₁ + ρ₂` supported on `P ⊗ I` and `I ⊗ Q`, and lies
   unconditionally in `InSchmidtCone (max k₁ k₂)`—ruling out the entire `(2, 0) + (0, 2)`
   hook-compression class of deficient-Hermitian-span subspaces in `3 ⊗ 4` and `4 ⊗ 4`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Codomain congruences and two-way `GL_m(ℂ) × GL_n(ℂ)` invariance -/

/-- Codomain congruence `X ↦ G * Φ X * Gᴴ` of a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_{n₁}(ℂ)` by an
operator `G : Matrix n₂ n₁ ℂ`. -/
def codomainCongruenceMap {m n₁ n₂ : Type*} [Fintype n₁]
    (G : Matrix n₂ n₁ ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ where
  toFun X := G * Φ X * Gᴴ
  map_add' X Y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp]
theorem codomainCongruenceMap_apply {m n₁ n₂ : Type*} [Fintype n₁]
    (G : Matrix n₂ n₁ ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) (X : Matrix m m ℂ) :
    codomainCongruenceMap G Φ X = G * Φ X * Gᴴ := rfl

theorem codomainCongruenceMap_comp {m n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    (G₂ : Matrix n₃ n₂ ℂ) (G₁ : Matrix n₂ n₁ ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :
    codomainCongruenceMap G₂ (codomainCongruenceMap G₁ Φ) =
      codomainCongruenceMap (G₂ * G₁) Φ := by
  ext X j₁ j₂
  change (G₂ * (G₁ * Φ X * G₁ᴴ) * G₂ᴴ) j₁ j₂ = ((G₂ * G₁) * Φ X * (G₂ * G₁)ᴴ) j₁ j₂
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

@[simp]
theorem codomainCongruenceMap_one {m n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    codomainCongruenceMap (1 : Matrix n n ℂ) Φ = Φ := by
  ext X : 1
  change (1 : Matrix n n ℂ) * Φ X * (1 : Matrix n n ℂ)ᴴ = Φ X
  simp

theorem congruenceMap_comp {m₁ m₂ m₃ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype m₃]
    (V₁ : Matrix m₁ m₂ ℂ) (V₂ : Matrix m₂ m₃ ℂ)
    (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    congruenceMap V₂ (congruenceMap V₁ Φ) = congruenceMap (V₁ * V₂) Φ := by
  ext X : 1
  change Φ (V₁ * (V₂ * X * V₂ᴴ) * V₁ᴴ) = Φ ((V₁ * V₂) * X * (V₁ * V₂)ᴴ)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

@[simp]
theorem congruenceMap_one {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    congruenceMap (1 : Matrix m m ℂ) Φ = Φ := by
  ext X : 1
  change Φ ((1 : Matrix m m ℂ) * X * (1 : Matrix m m ℂ)ᴴ) = Φ X
  simp

theorem codomainCongruenceMap_congruenceMap_comm {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁]
    (V : Matrix m₁ m₂ ℂ) (G : Matrix n₂ n₁ ℂ)
    (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :
    codomainCongruenceMap G (congruenceMap V Φ) =
      congruenceMap V (codomainCongruenceMap G Φ) := rfl

theorem choiMatrix_codomainCongruenceMap {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [DecidableEq m]
    (G : Matrix n₂ n₁ ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :
    choiMatrix (codomainCongruenceMap G Φ) =
      localCongruence (1 : Matrix m m ℂ) G (choiMatrix Φ) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [choiMatrix_apply, codomainCongruenceMap_apply]
  unfold localCongruence
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single i₂]
  · simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    congr 1
    rw [Finset.sum_eq_single i₁]
    · simp [choiMatrix]
    · intro a₁ _ ha₁; simp [ha₁.symm]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  · intro a₂ _ ha₂
    refine Finset.sum_eq_zero fun b₂ _ => ?_
    simp [ha₂.symm]
  · intro h; exact absurd (Finset.mem_univ i₂) h

theorem isCompletelyPositive_codomainCongruenceMap {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂] [DecidableEq m]
    (G : Matrix n₂ n₁ ℂ) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ}
    (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (codomainCongruenceMap G Φ) := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef] at hΦ ⊢
  rw [choiMatrix_codomainCongruenceMap]
  exact localCongruence_posSemidef (1 : Matrix m m ℂ) G hΦ

theorem isKPositive_codomainCongruenceMap {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq m] [DecidableEq n₁] [DecidableEq n₂]
    {k : ℕ} (G : Matrix n₂ n₁ ℂ) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ}
    (hΦ : IsKPositive k Φ) :
    IsKPositive k (codomainCongruenceMap G Φ) := by
  rw [isKPositive_iff_forall_compressMap_isCompletelyPositive] at hΦ ⊢
  intro V
  have hcomm : compressMap V (codomainCongruenceMap G Φ) =
      codomainCongruenceMap G (compressMap V Φ) := rfl
  rw [hcomm]
  exact isCompletelyPositive_codomainCongruenceMap G (hΦ V)

theorem isDecomposableMap_codomainCongruenceMap {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂] [DecidableEq m]
    (G : Matrix n₂ n₁ ℂ) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ}
    (hΦ : IsDecomposableMap Φ) :
    IsDecomposableMap (codomainCongruenceMap G Φ) := by
  rcases hΦ with ⟨Φ₁, Φ₂, hCP₁, hCP₂, rfl⟩
  refine ⟨codomainCongruenceMap G Φ₁, codomainCongruenceMap G Φ₂,
    isCompletelyPositive_codomainCongruenceMap G hCP₁,
    isCompletelyPositive_codomainCongruenceMap G hCP₂, ?_⟩
  ext X j₁ j₂
  change (G * (Φ₁ X + Φ₂ Xᵀ) * Gᴴ) j₁ j₂ =
    (G * Φ₁ X * Gᴴ + G * Φ₂ Xᵀ * Gᴴ) j₁ j₂
  rw [Matrix.mul_add, Matrix.add_mul]

theorem isKPositive_congruenceMap_iff_of_mul_eq_one {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n] {k : ℕ}
    {V : Matrix m₁ m₂ ℂ} {V_inv : Matrix m₂ m₁ ℂ} (hV : V * V_inv = 1)
    (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositive k (congruenceMap V Φ) ↔ IsKPositive k Φ := by
  refine ⟨fun h => ?_, isKPositive_congruenceMap V⟩
  have h1 := isKPositive_congruenceMap V_inv h
  rwa [congruenceMap_comp, hV, congruenceMap_one] at h1

theorem isDecomposableMap_congruenceMap_iff_of_mul_eq_one {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]
    {V : Matrix m₁ m₂ ℂ} {V_inv : Matrix m₂ m₁ ℂ} (hV : V * V_inv = 1)
    (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsDecomposableMap (congruenceMap V Φ) ↔ IsDecomposableMap Φ := by
  refine ⟨fun h => ?_, isDecomposableMap_congruenceMap V⟩
  have h1 := isDecomposableMap_congruenceMap V_inv h
  rwa [congruenceMap_comp, hV, congruenceMap_one] at h1

theorem isKPositive_codomainCongruenceMap_iff_of_mul_eq_one {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq m] [DecidableEq n₁] [DecidableEq n₂] {k : ℕ}
    {G : Matrix n₂ n₁ ℂ} {G_inv : Matrix n₁ n₂ ℂ} (hG : G_inv * G = 1)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :
    IsKPositive k (codomainCongruenceMap G Φ) ↔ IsKPositive k Φ := by
  refine ⟨fun h => ?_, isKPositive_codomainCongruenceMap G⟩
  have h1 := isKPositive_codomainCongruenceMap G_inv h
  rwa [codomainCongruenceMap_comp, hG, codomainCongruenceMap_one] at h1

theorem isDecomposableMap_codomainCongruenceMap_iff_of_mul_eq_one {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq m] [DecidableEq n₁]
    {G : Matrix n₂ n₁ ℂ} {G_inv : Matrix n₁ n₂ ℂ} (hG : G_inv * G = 1)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :
    IsDecomposableMap (codomainCongruenceMap G Φ) ↔ IsDecomposableMap Φ := by
  refine ⟨fun h => ?_, isDecomposableMap_codomainCongruenceMap G⟩
  have h1 := isDecomposableMap_codomainCongruenceMap G_inv h
  rwa [codomainCongruenceMap_comp, hG, codomainCongruenceMap_one] at h1

theorem hasOperatorRankAtMost_conj {n₁ n₂ : Type*} [Fintype n₁] {d : ℕ}
    (G : Matrix n₂ n₁ ℂ) {Q : Matrix n₁ n₁ ℂ} (hQ : HasOperatorRankAtMost d Q) :
    HasOperatorRankAtMost d (G * Q * Gᴴ) := by
  rcases hQ with ⟨u, v, hEq⟩
  refine ⟨fun a => G.mulVec (u a), fun a => G.mulVec (v a), fun i j => ?_⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul']
  calc
    (∑ y : n₁, (∑ x : n₁, G i x * Q x y) * star (G j y))
        = ∑ y : n₁, ∑ x : n₁, ∑ a : Fin d,
            G i x * (u a x * star (v a y)) * star (G j y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hEq x y, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : Fin d, (∑ x : n₁, G i x * u a x) * ∑ y : n₁, star (G j y) * star (v a y) := by
          calc
            (∑ y : n₁, ∑ x : n₁, ∑ a : Fin d, _)
                = ∑ y : n₁, ∑ a : Fin d, ∑ x : n₁,
                    G i x * (u a x * star (v a y)) * star (G j y) :=
                  Finset.sum_congr rfl fun y _ => Finset.sum_comm
            _ = ∑ a : Fin d, ∑ x : n₁, ∑ y : n₁,
                  G i x * (u a x * star (v a y)) * star (G j y) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ a : Fin d, (∑ x : n₁, G i x * u a x) *
                  ∑ y : n₁, star (G j y) * star (v a y) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y _ => by ring

theorem hasOperatorRankAtMost_conj_iff_of_mul_eq_one {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] {d : ℕ}
    {G : Matrix n₂ n₁ ℂ} {G_inv : Matrix n₁ n₂ ℂ} (hG : G_inv * G = 1)
    (Q : Matrix n₁ n₁ ℂ) :
    HasOperatorRankAtMost d (G * Q * Gᴴ) ↔ HasOperatorRankAtMost d Q := by
  refine ⟨fun h => ?_, hasOperatorRankAtMost_conj G⟩
  have h1 := hasOperatorRankAtMost_conj G_inv h
  have hEq : G_inv * (G * Q * Gᴴ) * G_invᴴ = Q := by
    calc
      G_inv * (G * Q * Gᴴ) * G_invᴴ = (G_inv * G) * Q * (G_inv * G)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 * Q * 1ᴴ := by rw [hG]
      _ = Q := by simp
  rwa [hEq] at h1

/-! ### Section 2: Canonical rank-`r` codomain normalization and the rank-`4` vs. constant-rank-`3` dichotomy -/

/-- The canonical rank-`min(n, r)` diagonal orthogonal projection `diag(1, …, 1, 0, …, 0)` on `ℂⁿ`. -/
def canonicalProj (n r : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => if i.1 < r then (1 : ℂ) else 0)

/-- The canonical rank-`3` diagonal projection `diag(1, 1, 1, 0)` on `ℂ⁴`. -/
def rankThreeProj4 : Matrix (Fin 4) (Fin 4) ℂ :=
  canonicalProj 4 3

theorem canonicalProj_isHermitian (n r : ℕ) :
    (canonicalProj n r).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    unfold canonicalProj
    by_cases hlt : i.1 < r <;> simp [hlt]
  · unfold canonicalProj
    simp [hij, Ne.symm hij]

theorem canonicalProj_mul_self (n r : ℕ) :
    canonicalProj n r * canonicalProj n r = canonicalProj n r := by
  unfold canonicalProj
  rw [Matrix.diagonal_mul_diagonal]
  refine congr_arg Matrix.diagonal (funext fun i => ?_)
  by_cases hlt : i.1 < r <;> simp [hlt]

theorem canonicalProj_posSemidef (n r : ℕ) :
    (canonicalProj n r).PosSemidef := by
  have h1 : canonicalProj n r = canonicalProj n r * (canonicalProj n r)ᴴ := by
    rw [(canonicalProj_isHermitian n r).eq, canonicalProj_mul_self]
  rw [h1]
  exact Matrix.posSemidef_self_mul_conjTranspose (canonicalProj n r)

@[simp]
theorem canonicalProj_self_eq_one (n : ℕ) :
    canonicalProj n n = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [canonicalProj]
  · simp [canonicalProj, hij]

/-- Every positive semidefinite matrix `A : Matrix (Fin n) (Fin n) ℂ` with `r` nonzero eigenvalues
is congruent via an explicit invertible matrix `G` (`G * G_inv = 1` and `G_inv * G = 1`) to
`canonicalProj n r`. -/
theorem exists_invertible_conj_eq_canonicalProj {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ∃ G G_inv : Matrix (Fin n) (Fin n) ℂ,
      G * G_inv = 1 ∧ G_inv * G = 1 ∧
        G * A * Gᴴ =
          canonicalProj n (Finset.univ.filter (fun b : Fin n => hA.1.eigenvalues b ≠ 0)).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun b : Fin n => hA.1.eigenvalues b ≠ 0)
  have hcard : S.card + Sᶜ.card = n := by
    have h1 := Finset.card_add_card_compl S
    rwa [Fintype.card_fin] at h1
  let eS : Fin S.card ≃ {b : Fin n // b ∈ S} :=
    (Equiv.cast (congr_arg Fin (Fintype.card_coe S).symm)).trans
      (Fintype.equivFin {b : Fin n // b ∈ S}).symm
  let eSc : Fin Sᶜ.card ≃ {b : Fin n // b ∈ Sᶜ} :=
    (Equiv.cast (congr_arg Fin (Fintype.card_coe Sᶜ).symm)).trans
      (Fintype.equivFin {b : Fin n // b ∈ Sᶜ}).symm
  let σFun : Fin n → Fin n := fun i =>
    if hlt : i.1 < S.card then (eS ⟨i.1, hlt⟩).1
    else (eSc ⟨i.1 - S.card, by omega⟩).1
  have hσ_mem : ∀ i : Fin n, σFun i ∈ S ↔ i.1 < S.card := by
    intro i
    by_cases hlt : i.1 < S.card
    · simp [σFun, hlt, (eS ⟨i.1, hlt⟩).2]
    · have hmemc : (eSc ⟨i.1 - S.card, by omega⟩).1 ∈ Sᶜ := (eSc ⟨i.1 - S.card, by omega⟩).2
      have hnotS : (eSc ⟨i.1 - S.card, by omega⟩).1 ∉ S := Finset.mem_compl.mp hmemc
      simp [σFun, hlt, hnotS]
  have hσ_inj : Function.Injective σFun := by
    intro i₁ i₂ heq
    by_cases h₁ : i₁.1 < S.card <;> by_cases h₂ : i₂.1 < S.card
    · simp only [σFun, h₁, h₂, ↓reduceDIte] at heq
      have hsub := eS.injective (Subtype.ext heq)
      have hval : i₁.1 = i₂.1 := congr_arg (fun z : Fin S.card => z.1) hsub
      exact Fin.ext hval
    · have hm₁ : σFun i₁ ∈ S := (hσ_mem i₁).mpr h₁
      rw [heq] at hm₁
      exact absurd ((hσ_mem i₂).mp hm₁) h₂
    · have hm₂ : σFun i₂ ∈ S := (hσ_mem i₂).mpr h₂
      rw [← heq] at hm₂
      exact absurd ((hσ_mem i₁).mp hm₂) h₁
    · simp only [σFun, h₁, h₂, ↓reduceDIte] at heq
      have hsub := congr_arg Fin.val (eSc.injective (Subtype.ext heq))
      dsimp at hsub
      exact Fin.ext (by omega)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_apply : ∀ i : Fin n, σ i = σFun i := fun _ => rfl
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.2
  have hAeq : A = U * Matrix.diagonal (fun b : Fin n => (hA.1.eigenvalues b : ℂ)) * Uᴴ := by
    have hspec := hA.1.spectral_theorem
    exact hspec
  let Pσ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i b => if σ i = b then 1 else 0
  have hPσ_R : Pσ * Pσᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pσ, Matrix.of_apply, Matrix.one_apply,
      apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ j ≠ σ i := fun h => hij (σ.injective h.symm)
        simp [hij, hne]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ (σ i)) h
  have hPσ_L : Pσᴴ * Pσ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pσ, Matrix.of_apply, Matrix.one_apply,
      apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (σ.symm a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro i _ hi
      have hne : σ i ≠ a := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (σ.symm a)) h
  let dScale : Fin n → ℂ := fun i =>
    if i.1 < S.card then (((Real.sqrt (hA.1.eigenvalues (σ i)))⁻¹ : ℝ) : ℂ) else 1
  let dUnscale : Fin n → ℂ := fun i =>
    if i.1 < S.card then ((Real.sqrt (hA.1.eigenvalues (σ i)) : ℝ) : ℂ) else 1
  have hev_pos : ∀ i : Fin n, i.1 < S.card → 0 < hA.1.eigenvalues (σ i) := by
    intro i hlt
    have hmem : σ i ∈ S := by rw [hσ_apply]; exact (hσ_mem i).mpr hlt
    have hne : hA.1.eigenvalues (σ i) ≠ 0 := (Finset.mem_filter.mp hmem).2
    exact lt_of_le_of_ne (hA.eigenvalues_nonneg (σ i)) hne.symm
  have hd_mul : Matrix.diagonal dScale * Matrix.diagonal dUnscale = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, dScale, dUnscale]
      by_cases hlt : i.1 < S.card
      · simp only [hlt, ↓reduceIte]
        have hsq : Real.sqrt (hA.1.eigenvalues (σ i)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (hev_pos i hlt))
        exact_mod_cast inv_mul_cancel₀ hsq
      · simp [hlt]
    · simp [hij]
  have hd_mul' : Matrix.diagonal dUnscale * Matrix.diagonal dScale = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, dScale, dUnscale]
      by_cases hlt : i.1 < S.card
      · simp only [hlt, ↓reduceIte]
        have hsq : Real.sqrt (hA.1.eigenvalues (σ i)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (hev_pos i hlt))
        exact_mod_cast mul_inv_cancel₀ hsq
      · simp [hlt]
    · simp [hij]
  let G : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal dScale * Pσ * Uᴴ
  let G_inv : Matrix (Fin n) (Fin n) ℂ := U * Pσᴴ * Matrix.diagonal dUnscale
  refine ⟨G, G_inv, ?_, ?_, ?_⟩
  · calc
      G * G_inv = Matrix.diagonal dScale * Pσ * (Uᴴ * U) * Pσᴴ * Matrix.diagonal dUnscale := by
        dsimp [G, G_inv]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal dScale * (Pσ * Pσᴴ) * Matrix.diagonal dUnscale := by
        rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal dScale * Matrix.diagonal dUnscale := by rw [hPσ_R, Matrix.mul_one]
      _ = 1 := hd_mul
  · calc
      G_inv * G = U * Pσᴴ * (Matrix.diagonal dUnscale * Matrix.diagonal dScale) * Pσ * Uᴴ := by
        dsimp [G, G_inv]; simp only [Matrix.mul_assoc]
      _ = U * (Pσᴴ * Pσ) * Uᴴ := by
        rw [hd_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hPσ_L, Matrix.mul_one]
      _ = 1 := hUUh
  · have hD_herm : (Matrix.diagonal dScale)ᴴ = Matrix.diagonal dScale := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, dScale]
        by_cases hlt : i.1 < S.card <;> simp [hlt]
      · simp [hij, Ne.symm hij]
    have hGh : Gᴴ = U * Pσᴴ * Matrix.diagonal dScale := by
      dsimp [G]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hD_herm]
      simp only [Matrix.mul_assoc]
    have hPdiag : Pσ * Matrix.diagonal (fun b : Fin n => (hA.1.eigenvalues b : ℂ)) * Pσᴴ =
        Matrix.diagonal (fun i : Fin n => (hA.1.eigenvalues (σ i) : ℂ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Pσ,
        Matrix.of_apply, apply_ite star, star_one, star_zero]
      rw [Finset.sum_eq_single (σ j)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (σ i)]
        · by_cases hij : i = j
          · subst hij; simp
          · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
            simp [hij, hne]
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ (σ i)) h
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ (σ j)) h
    calc
      G * A * Gᴴ
          = Matrix.diagonal dScale * Pσ * (Uᴴ * U) *
              Matrix.diagonal (fun b : Fin n => (hA.1.eigenvalues b : ℂ)) *
              (Uᴴ * U) * Pσᴴ * Matrix.diagonal dScale := by
            rw [hGh]
            conv_lhs => rw [hAeq]
            dsimp [G, U]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal dScale *
            (Pσ * Matrix.diagonal (fun b : Fin n => (hA.1.eigenvalues b : ℂ)) * Pσᴴ) *
            Matrix.diagonal dScale := by
            rw [hUhU, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal dScale *
            Matrix.diagonal (fun i : Fin n => (hA.1.eigenvalues (σ i) : ℂ)) *
            Matrix.diagonal dScale := by rw [hPdiag]
      _ = canonicalProj n S.card := by
            unfold canonicalProj
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            refine congr_arg Matrix.diagonal (funext fun i => ?_)
            by_cases hlt : i.1 < S.card
            · simp only [dScale, hlt, ↓reduceIte]
              have hsq : Real.sqrt (hA.1.eigenvalues (σ i)) ≠ 0 :=
                ne_of_gt (Real.sqrt_pos.mpr (hev_pos i hlt))
              have hmul : (Real.sqrt (hA.1.eigenvalues (σ i)))⁻¹ *
                  hA.1.eigenvalues (σ i) *
                  (Real.sqrt (hA.1.eigenvalues (σ i)))⁻¹ = 1 := by
                have hself := Real.mul_self_sqrt (le_of_lt (hev_pos i hlt))
                field_simp [hsq]
                nlinarith
              exact_mod_cast hmul
            · have hnotS : σ i ∉ S := by
                rw [hσ_apply]
                exact fun hm => hlt ((hσ_mem i).mp hm)
              have hev0 : hA.1.eigenvalues (σ i) = 0 := by
                by_contra hne
                exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [dScale, hlt, hev0]

/-- Every positive semidefinite `4 × 4` matrix `A` of operator rank strictly greater than `2`
(`¬ HasOperatorRankAtMost 2 A`) is congruent via an invertible `G ∈ GL_4(ℂ)` to either `1` (`I_4`,
when `¬ HasOperatorRankAtMost 3 A`) or `rankThreeProj4` (`diag(1, 1, 1, 0)`, when
`HasOperatorRankAtMost 3 A`). -/
theorem exists_invertible_conj_fin4_one_or_rankThreeProj4
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef)
    (hrank : ¬ HasOperatorRankAtMost 2 A) :
    ∃ G G_inv : Matrix (Fin 4) (Fin 4) ℂ,
      G * G_inv = 1 ∧ G_inv * G = 1 ∧
        ((¬ HasOperatorRankAtMost 3 A ∧ G * A * Gᴴ = 1) ∨
          (HasOperatorRankAtMost 3 A ∧ G * A * Gᴴ = rankThreeProj4)) := by
  classical
  obtain ⟨G, G_inv, hR, hL, hGA⟩ := exists_invertible_conj_eq_canonicalProj hA
  let r := (Finset.univ.filter (fun b : Fin 4 => hA.1.eigenvalues b ≠ 0)).card
  have hr_gt2 : ¬ r ≤ 2 := fun hle =>
    hrank (hasOperatorRankAtMost_of_posSemidef_card_pos_eigenvalues_le hA hle)
  have hr_le4 : r ≤ 4 := by
    simpa [Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter (fun b : Fin 4 => hA.1.eigenvalues b ≠ 0)))
  have hr34 : r = 3 ∨ r = 4 := by omega
  refine ⟨G, G_inv, hR, hL, ?_⟩
  rcases hr34 with hr3 | hr4
  · right
    refine ⟨hasOperatorRankAtMost_of_posSemidef_card_pos_eigenvalues_le hA (by omega), ?_⟩
    simpa [r, hr3, rankThreeProj4] using hGA
  · left
    refine ⟨fun hle3 => ?_, ?_⟩
    · have hle := card_pos_eigenvalues_le_of_hasOperatorRankAtMost hA hle3
      change r ≤ 3 at hle
      omega
    · simpa [r, hr4] using hGA
/-- For any nonzero vector `v : Fin (d + 1) → ℂ`, there exists an invertible `(d + 1) × (d + 1)`
matrix `H` (`H * H_inv = 1` and `H_inv * H = 1`) such that
`H * Matrix.single (Fin.last d) (Fin.last d) 1 * Hᴴ = pureProj v`. -/
theorem exists_invertible_conj_single_last_eq_pureProj {d : ℕ}
    {v : Fin (d + 1) → ℂ} (hv : v ≠ 0) :
    ∃ H H_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      H * H_inv = 1 ∧ H_inv * H = 1 ∧
        H * Matrix.single (Fin.last d) (Fin.last d) (1 : ℂ) * Hᴴ = pureProj v := by
  let s : ℝ := ∑ i : Fin (d + 1), Complex.normSq (v i)
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) ?_
    intro h0
    apply hv
    ext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h0.symm i
        (Finset.mem_univ i))
  let nv : ℝ := Real.sqrt s
  have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hs_pos
  have hnv_ne : nv ≠ 0 := ne_of_gt hnv_pos
  have hnv_sq : nv ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  let e₀ : Fin (d + 1) → ℂ := Pi.single (Fin.last d) (1 : ℂ)
  let cInv : ℂ := ((nv⁻¹ : ℝ) : ℂ)
  let u₀ : Fin (d + 1) → ℂ := cInv • v
  have he₀_norm : star e₀ ⬝ᵥ e₀ = 1 := by
    simp [dotProduct, e₀, Pi.single_apply]
  have hu₀_norm : star u₀ ⬝ᵥ u₀ = 1 := by
    have hv_dot : star v ⬝ᵥ v = (s : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, s]
      norm_cast
    change star (cInv • v) ⬝ᵥ (cInv • v) = 1
    rw [star_smul, smul_dotProduct, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul]
    have hc : star cInv = ((nv⁻¹ : ℝ) : ℂ) := by dsimp [cInv]; simp
    rw [hc]; dsimp [cInv]
    have h1 : nv⁻¹ * (nv⁻¹ * s) = 1 := by rw [← hnv_sq]; field_simp [hnv_ne]
    exact_mod_cast h1
  have hsingle_pure : Matrix.single (Fin.last d) (Fin.last d) (1 : ℂ) = pureProj e₀ := by
    ext i j
    simp only [Matrix.single_apply, pureProj_apply, e₀, Pi.single_apply, apply_ite star,
      star_one, star_zero]
    by_cases hi : i = Fin.last d <;> by_cases hj : j = Fin.last d <;> simp [hi, hj, eq_comm]
  have hU_ex : ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ U.mulVec e₀ = u₀ := by
    by_cases heu : e₀ = u₀
    · exact ⟨1, by simp, by simp, by simpa using heu⟩
    · let w : Fin (d + 1) → ℂ := e₀ - u₀
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr heu
      have hw_norm_ne : star w ⬝ᵥ w ≠ 0 := by
        intro h0
        have hsum : (∑ i : Fin (d + 1), Complex.normSq (w i)) = 0 := by
          have h1 : star w ⬝ᵥ w = ∑ i : Fin (d + 1), ((Complex.normSq (w i) : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
          rw [h0] at h1
          exact_mod_cast h1.symm
        apply hw_ne; ext i
        exact Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hsum i
            (Finset.mem_univ i))
      let β : ℂ := star w ⬝ᵥ e₀
      have hβ_add : β + star β = star w ⬝ᵥ w := by
        have hconj : star β = star e₀ ⬝ᵥ w := by dsimp [β]; simp [dotProduct, mul_comm]
        rw [hconj]; dsimp [β, w]
        simp only [star_sub, sub_dotProduct, dotProduct_sub, he₀_norm, hu₀_norm]
        ring
      have hβ_ne : β ≠ 0 := fun h0 => hw_norm_ne (by rw [← hβ_add, h0, star_zero, add_zero])
      let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 1 - β⁻¹ • pureProj w
      have hp_herm : (pureProj w)ᴴ = pureProj w := (pureProj_isHermitian w).eq
      have hp_sq : pureProj w * pureProj w = (β + star β) • pureProj w := by
        rw [hβ_add]; ext i j
        simp only [Matrix.mul_apply, pureProj_apply, Matrix.smul_apply, dotProduct, Pi.star_apply,
          smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hUUh : U * Uᴴ = 1 := by
        have hcoef : β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β)) = 0 := by
          have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
          field_simp [hβ_ne, hβs]; ring
        have hexp : U * Uᴴ =
            1 - (β⁻¹ + (star β)⁻¹ - β⁻¹ * ((star β)⁻¹ * (β + star β))) • pureProj w := by
          dsimp [U]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
          module
        rw [hexp, hcoef, zero_smul, sub_zero]
      have hUhU : Uᴴ * U = 1 := by
        have hcoef : (star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β)) = 0 := by
          have hβs : star β ≠ 0 := star_ne_zero.mpr hβ_ne
          field_simp [hβ_ne, hβs]; ring
        have hexp : Uᴴ * U =
            1 - ((star β)⁻¹ + β⁻¹ - (star β)⁻¹ * (β⁻¹ * (β + star β))) • pureProj w := by
          dsimp [U]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hp_herm]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp_sq, star_inv₀, Complex.star_def]
          module
        rw [hexp, hcoef, zero_smul, sub_zero]
      have hUe₀ : U.mulVec e₀ = u₀ := by
        dsimp [U]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pureProj_mulVec]
        change e₀ - β⁻¹ • (β • w) = u₀
        rw [smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]
        dsimp [w]; abel
      exact ⟨U, hUUh, hUhU, hUe₀⟩
  obtain ⟨U, hUUh, hUhU, hUe₀⟩ := hU_ex
  let cNv : ℂ := (nv : ℂ)
  let H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := cNv • U
  let H_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := cInv • Uᴴ
  have hcc : cNv * cInv = 1 := by dsimp [cNv, cInv]; exact_mod_cast mul_inv_cancel₀ hnv_ne
  have hcc' : cInv * cNv = 1 := by dsimp [cNv, cInv]; exact_mod_cast inv_mul_cancel₀ hnv_ne
  refine ⟨H, H_inv, ?_, ?_, ?_⟩
  · dsimp [H, H_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, one_smul, hUUh]
  · dsimp [H, H_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc', one_smul, hUhU]
  · rw [hsingle_pure, mul_pureProj_mul_conjTranspose]
    have hHe₀ : H.mulVec e₀ = v := by
      dsimp [H]
      rw [Matrix.smul_mulVec, hUe₀]
      dsimp [u₀]
      rw [smul_smul, hcc, one_smul]
    rw [hHe₀]

/-- **Canonical Rank-`4` vs. Constant-Rank-`3` Normalization Theorem**:
if there exists an indecomposable `2`-positive linear map
`Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` whose pure-state outputs
`Φ (pureProj v)` all have operator rank strictly greater than `2`, then via an invertible
`GL_{d+1}(ℂ) × GL_4(ℂ)` congruence there exists an indecomposable `2`-positive linear map
`Φ' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` with all pure-state
outputs of rank `> 2` satisfying **either**:
1. **Rank-`4` anchor**: `Φ' (E_{last, last}) = 1` (`I_4`), or
2. **Uniform constant rank-`3` bundle**: `Φ' (E_{last, last}) = rankThreeProj4` (`diag(1, 1, 1, 0)`)
   and *every* nonzero vector `v : Fin (d + 1) → ℂ` satisfies `HasOperatorRankAtMost 3 (Φ' (pureProj v))`
   (so `rank(Φ'(pureProj v)) = 3` holds identically across all `v ≠ 0`). -/
theorem exists_normalized_twoPositive_indecomposable_fin_succ_fin4 {d : ℕ}
    {Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : IsKPositive 2 Φ) (hnotDec : ¬ IsDecomposableMap Φ)
    (hrank_gt2 : ∀ v : Fin (d + 1) → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) :
    ∃ Φ' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ' ∧ ¬ IsDecomposableMap Φ' ∧
      (∀ v : Fin (d + 1) → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ' (pureProj v))) ∧
      (Φ' (Matrix.single (Fin.last d) (Fin.last d) 1) = 1 ∨
        (Φ' (Matrix.single (Fin.last d) (Fin.last d) 1) = rankThreeProj4 ∧
          ∀ v : Fin (d + 1) → ℂ, v ≠ 0 → HasOperatorRankAtMost 3 (Φ' (pureProj v)))) := by
  classical
  have h1pos : IsKPositive 1 Φ := isKPositive_anti (by decide : 1 ≤ 2) hΦ
  have hpure_psd : ∀ v : Fin (d + 1) → ℂ, (Φ (pureProj v)).PosSemidef := fun v => by
    have h := h1pos (fun p q => pureProj v p.2 q.2) (by
      let η : Fin 1 × Fin (d + 1) → ℂ := fun p => v p.2
      have hEq : (fun p q : Fin 1 × Fin (d + 1) => pureProj v p.2 q.2) = pureProj η := rfl
      rw [hEq]
      exact pureProj_posSemidef η)
    refine posSemidef_of_dotProduct_mulVec_nonneg fun w => ?_
    let ξ : Fin 1 × Fin 4 → ℂ := fun q => w q.2
    have hnn := h.dotProduct_mulVec_nonneg ξ
    have hEq : star ξ ⬝ᵥ (amplifiedMap 1 Φ (fun p q => pureProj v p.2 q.2)).mulVec ξ =
        star w ⬝ᵥ (Φ (pureProj v)).mulVec w := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one, ξ]
      rfl
    rwa [hEq] at hnn
  have hnorm_at : ∀ (v₀ : Fin (d + 1) → ℂ), v₀ ≠ 0 →
      ∃ (H H_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
        (G G_inv : Matrix (Fin 4) (Fin 4) ℂ),
        H * H_inv = 1 ∧ H_inv * H = 1 ∧ G * G_inv = 1 ∧ G_inv * G = 1 ∧
        let Φ' := codomainCongruenceMap G (congruenceMap H Φ)
        IsKPositive 2 Φ' ∧ ¬ IsDecomposableMap Φ' ∧
        (∀ v : Fin (d + 1) → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ' (pureProj v))) ∧
        ((¬ HasOperatorRankAtMost 3 (Φ (pureProj v₀)) ∧
            Φ' (Matrix.single (Fin.last d) (Fin.last d) 1) = 1) ∨
          (HasOperatorRankAtMost 3 (Φ (pureProj v₀)) ∧
            Φ' (Matrix.single (Fin.last d) (Fin.last d) 1) = rankThreeProj4)) := by
    intro v₀ hv₀
    obtain ⟨H, H_inv, hHR, hHL, hHsingle⟩ := exists_invertible_conj_single_last_eq_pureProj hv₀
    obtain ⟨G, G_inv, hGR, hGL, hGcases⟩ :=
      exists_invertible_conj_fin4_one_or_rankThreeProj4 (hpure_psd v₀) (hrank_gt2 v₀ hv₀)
    refine ⟨H, H_inv, G, G_inv, hHR, hHL, hGR, hGL, ?_⟩
    intro Φ'
    have hΦ'_2 : IsKPositive 2 Φ' :=
      isKPositive_codomainCongruenceMap G (isKPositive_congruenceMap H hΦ)
    have hΦ'_notDec : ¬ IsDecomposableMap Φ' := by
      rw [isDecomposableMap_codomainCongruenceMap_iff_of_mul_eq_one hGL,
        isDecomposableMap_congruenceMap_iff_of_mul_eq_one hHR]
      exact hnotDec
    have hΦ'_gt2 : ∀ v : Fin (d + 1) → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ' (pureProj v)) := by
      intro v hv hle2
      have hHv_ne : H.mulVec v ≠ 0 := by
        intro h0
        apply hv
        have h1 : H_inv.mulVec (H.mulVec v) = 0 := by rw [h0, Matrix.mulVec_zero]
        rwa [Matrix.mulVec_mulVec, hHL, Matrix.one_mulVec] at h1
      have hpure : Φ' (pureProj v) = G * Φ (pureProj (H.mulVec v)) * Gᴴ := by
        change G * Φ (H * pureProj v * Hᴴ) * Gᴴ = _
        rw [mul_pureProj_mul_conjTranspose]
      rw [hpure, hasOperatorRankAtMost_conj_iff_of_mul_eq_one hGL] at hle2
      exact hrank_gt2 (H.mulVec v) hHv_ne hle2
    have hEval : Φ' (Matrix.single (Fin.last d) (Fin.last d) 1) = G * Φ (pureProj v₀) * Gᴴ := by
      change G * Φ (H * Matrix.single (Fin.last d) (Fin.last d) 1 * Hᴴ) * Gᴴ = _
      rw [hHsingle]
    refine ⟨hΦ'_2, hΦ'_notDec, hΦ'_gt2, ?_⟩
    rcases hGcases with ⟨hnot3, h1⟩ | ⟨hle3, hP3⟩
    · exact Or.inl ⟨hnot3, hEval.trans h1⟩
    · exact Or.inr ⟨hle3, hEval.trans hP3⟩
  by_cases hex4 : ∃ v₀ : Fin (d + 1) → ℂ, v₀ ≠ 0 ∧ ¬ HasOperatorRankAtMost 3 (Φ (pureProj v₀))
  · rcases hex4 with ⟨v₀, hv₀, hnot3⟩
    obtain ⟨H, H_inv, G, G_inv, _, _, _, _, h2, hnd, hgt2, hcases⟩ := hnorm_at v₀ hv₀
    refine ⟨codomainCongruenceMap G (congruenceMap H Φ), h2, hnd, hgt2, Or.inl ?_⟩
    rcases hcases with ⟨_, h1⟩ | ⟨hle3, _⟩
    · exact h1
    · exact absurd hle3 hnot3
  · push Not at hex4
    let eLast : Fin (d + 1) → ℂ := Pi.single (Fin.last d) (1 : ℂ)
    have heLast_ne : eLast ≠ 0 := fun h => by
      have h1 : eLast (Fin.last d) = 0 := congrFun h (Fin.last d)
      simp [eLast] at h1
    obtain ⟨H, H_inv, G, G_inv, _, hHL, _, hGL, h2, hnd, hgt2, hcases⟩ :=
      hnorm_at eLast heLast_ne
    refine ⟨codomainCongruenceMap G (congruenceMap H Φ), h2, hnd, hgt2, Or.inr ⟨?_, fun v hv => ?_⟩⟩
    · rcases hcases with ⟨hnot3, _⟩ | ⟨_, hP3⟩
      · exact absurd (hex4 eLast heLast_ne) hnot3
      · exact hP3
    · have hHv_ne : H.mulVec v ≠ 0 := by
        intro h0
        apply hv
        have h1 : H_inv.mulVec (H.mulVec v) = 0 := by rw [h0, Matrix.mulVec_zero]
        rwa [Matrix.mulVec_mulVec, hHL, Matrix.one_mulVec] at h1
      change HasOperatorRankAtMost 3 (G * Φ (H * pureProj v * Hᴴ) * Gᴴ)
      rw [mul_pureProj_mul_conjTranspose, hasOperatorRankAtMost_conj_iff_of_mul_eq_one hGL]
      exact hex4 (H.mulVec v) hHv_ne

/-! ### Section 3: Simultaneous `2 × 2` Schur-complement `2`-positivity equivalences -/

/-- Every Hermitian idempotent matrix (`P * P = P` and `P.IsHermitian`) equals its own spectral
Moore–Penrose pseudoinverse `psdPseudoInv P`. -/
theorem psdPseudoInv_eq_self_of_isHermitian_idempotent {α : Type*}
    [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    psdPseudoInv P = P := by
  let U : Matrix α α ℂ := (hHerm.eigenvectorUnitary : Matrix α α ℂ)
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  have hPeq : P = U * Matrix.diagonal (fun a : α => (hHerm.eigenvalues a : ℂ)) * Uᴴ :=
    hHerm.spectral_theorem
  have hev_idem : ∀ a : α, hHerm.eigenvalues a = 0 ∨ hHerm.eigenvalues a = 1 := by
    intro a
    have hD1 : Uᴴ * P * U = Matrix.diagonal (fun b : α => (hHerm.eigenvalues b : ℂ)) := by
      conv_lhs => rw [hPeq]
      dsimp [U]
      calc
        Uᴴ * (U * Matrix.diagonal (fun b : α => (hHerm.eigenvalues b : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * Matrix.diagonal (fun b : α => (hHerm.eigenvalues b : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun b : α => (hHerm.eigenvalues b : ℂ)) := by
              rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    have hD2 : Uᴴ * (P * P) * U =
        Matrix.diagonal (fun b : α => (hHerm.eigenvalues b : ℂ)) *
          Matrix.diagonal (fun b : α => (hHerm.eigenvalues b : ℂ)) := by
      calc
        Uᴴ * (P * P) * U = Uᴴ * P * (U * Uᴴ) * P * U := by
          have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
          rw [hUUh, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = (Uᴴ * P * U) * (Uᴴ * P * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hD1]
    rw [hIdem, hD1, Matrix.diagonal_mul_diagonal] at hD2
    have ha := congrFun (congrFun hD2 a) a
    simp only [Matrix.diagonal_apply_eq] at ha
    have hreal : hHerm.eigenvalues a = hHerm.eigenvalues a * hHerm.eigenvalues a := by
      exact_mod_cast ha
    have hfac : hHerm.eigenvalues a * (hHerm.eigenvalues a - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hdef : psdPseudoInv P =
      U * Matrix.diagonal (fun a : α =>
        ((if hHerm.eigenvalues a = 0 then (0 : ℝ) else (hHerm.eigenvalues a)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    unfold psdPseudoInv
    simp [hHerm, U]
  rw [hdef]
  conv_rhs => rw [hPeq]
  congr 2
  refine congr_arg Matrix.diagonal (funext fun a => ?_)
  rcases hev_idem a with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Completely positive boundary lift on `M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` generated by corner block
`A : Matrix n n ℂ` at `Fin.last d` and off-diagonal blocks `D : Fin d → Matrix n n ℂ`, with Choi
blocks `(i.castSucc, j.castSucc) ↦ D_i A⁺ D_jᴴ`, `(i.castSucc, last) ↦ D_i`,
`(last, j.castSucc) ↦ D_jᴴ`, and `(last, last) ↦ A`. -/
noncomputable def choiRankLift {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (D : Fin d → Matrix n n ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ :=
  mapOfChoi (Matrix.of fun q₁ q₂ : Fin (d + 1) × n =>
    Fin.lastCases
      (Fin.lastCases (A q₁.2 q₂.2) (fun j => (D j)ᴴ q₁.2 q₂.2) q₂.1)
      (fun i => Fin.lastCases (D i q₁.2 q₂.2)
        (fun j => (D i * psdPseudoInv A * (D j)ᴴ) q₁.2 q₂.2) q₂.1)
      q₁.1)

/-- Linear coupling vector `d(ψ) = ∑_{i=0}^{d-1} D_iᴴ ψ_i ∈ ℂⁿ` associated to off-diagonal blocks
`D : Fin d → Matrix n n ℂ` and an interior bipartite vector `ψ : Fin d × n → ℂ`. -/
def choiCouplingVec {d : ℕ} {n : Type*} [Fintype n]
    (D : Fin d → Matrix n n ℂ) (ψ : Fin d × n → ℂ) : n → ℂ :=
  ∑ i : Fin d, (D i)ᴴ.mulVec (fun b => ψ (i, b))

/-- Exact quadratic-form factorization of `choiMatrix (choiRankLift A D)`: when `A ≥ 0` and every
coupling block `D i` satisfies `D i * A⁺ * A = D i`,
`⟨ξ, C_{choiRankLift A D} ξ⟩ = ⟨d(ξ_rest) + A ξ_last, A⁺ (d(ξ_rest) + A ξ_last)⟩`. -/
theorem choiMatrix_choiRankLift_dotProduct {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {D : Fin d → Matrix n n ℂ} (hD : ∀ i : Fin d, D i * psdPseudoInv A * A = D i)
    (ξ : Fin (d + 1) × n → ℂ) :
    let ψ : Fin d × n → ℂ := fun q => ξ (q.1.castSucc, q.2)
    let xLast : n → ℂ := fun b => ξ (Fin.last d, b)
    let y : n → ℂ := choiCouplingVec D ψ + A.mulVec xLast
    star ξ ⬝ᵥ (choiMatrix (choiRankLift A D)).mulVec ξ =
      star y ⬝ᵥ (psdPseudoInv A).mulVec y := by
  intro ψ xLast y
  let Pin : Matrix n n ℂ := psdPseudoInv A
  have hPinH : Pinᴴ = Pin := (psdPseudoInv_isHermitian A).eq
  have hAH : Aᴴ = A := hA.1.eq
  have hDh : ∀ j : Fin d, A * Pin * (D j)ᴴ = (D j)ᴴ := by
    intro j
    have h1 : (D j * Pin * A)ᴴ = (D j)ᴴ := by rw [hD j]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAH, hPinH] at h1
    simpa only [Matrix.mul_assoc] using h1
  have hAPA : A * Pin * A = A := self_mul_psdPseudoInv_mul_self hA.1
  let L : Fin (d + 1) → Matrix n n ℂ := Fin.lastCases A D
  have hEntry : ∀ (u₁ u₂ : Fin (d + 1)) (b₁ b₂ : n),
      choiMatrix (choiRankLift A D) (u₁, b₁) (u₂, b₂) =
        (L u₁ * Pin * (L u₂)ᴴ) b₁ b₂ := by
    intro u₁ u₂ b₁ b₂
    rw [choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun i => ?_) u₁
    · refine Fin.lastCases ?_ (fun j => ?_) u₂
      · simp only [L, Fin.lastCases_last, hAH, hAPA]
      · simp only [L, Fin.lastCases_last, Fin.lastCases_castSucc, hDh j]
    · refine Fin.lastCases ?_ (fun j => ?_) u₂
      · dsimp only [L, Pin]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hAH, hD i]
      · dsimp only [L, Pin]
        simp only [Fin.lastCases_castSucc]
  have hy_eq : y = ∑ u : Fin (d + 1), (L u)ᴴ.mulVec (fun b => ξ (u, b)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [L, Fin.lastCases_castSucc, Fin.lastCases_last, hAH]
    rfl
  have hL_quad : star ξ ⬝ᵥ (choiMatrix (choiRankLift A D)).mulVec ξ =
      ∑ u₁ : Fin (d + 1), ∑ b₁ : n, ∑ u₂ : Fin (d + 1), ∑ b₂ : n, ∑ c₂ : n, ∑ c₁ : n,
        star (ξ (u₁, b₁)) * (L u₁ b₁ c₁ * Pin c₁ c₂ * star (L u₂ b₂ c₂) * ξ (u₂, b₂)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, hEntry, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  have hR_quad : star y ⬝ᵥ Pin.mulVec y =
      ∑ c₁ : n, ∑ u₁ : Fin (d + 1), ∑ b₁ : n, ∑ c₂ : n, ∑ u₂ : Fin (d + 1), ∑ b₂ : n,
        L u₁ b₁ c₁ * star (ξ (u₁, b₁)) *
          (Pin c₁ c₂ * (star (L u₂ b₂ c₂) * ξ (u₂, b₂))) := by
    rw [hy_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.sum_apply,
      Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hL_quad, hR_quad]
  calc
    (∑ u₁ : Fin (d + 1), ∑ b₁ : n, ∑ u₂ : Fin (d + 1), ∑ b₂ : n, ∑ c₂ : n, ∑ c₁ : n,
      star (ξ (u₁, b₁)) * (L u₁ b₁ c₁ * Pin c₁ c₂ * star (L u₂ b₂ c₂) * ξ (u₂, b₂)))
        = ∑ u₁ : Fin (d + 1), ∑ b₁ : n, ∑ c₁ : n, ∑ c₂ : n, ∑ u₂ : Fin (d + 1), ∑ b₂ : n,
            L u₁ b₁ c₁ * star (ξ (u₁, b₁)) *
              (Pin c₁ c₂ * (star (L u₂ b₂ c₂) * ξ (u₂, b₂))) := by
          refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
          calc
            (∑ u₂ : Fin (d + 1), ∑ b₂ : n, ∑ c₂ : n, ∑ c₁ : n, _)
                = ∑ u₂ : Fin (d + 1), ∑ c₂ : n, ∑ c₁ : n, ∑ b₂ : n,
                    L u₁ b₁ c₁ * star (ξ (u₁, b₁)) *
                      (Pin c₁ c₂ * (star (L u₂ b₂ c₂) * ξ (u₂, b₂))) := by
                  refine Finset.sum_congr rfl fun u₂ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun c₂ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun c₁ _ =>
                    Finset.sum_congr rfl fun b₂ _ => by ring
            _ = ∑ c₂ : n, ∑ c₁ : n, ∑ u₂ : Fin (d + 1), ∑ b₂ : n, _ := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_comm
            _ = ∑ c₁ : n, ∑ c₂ : n, ∑ u₂ : Fin (d + 1), ∑ b₂ : n, _ := Finset.sum_comm
    _ = ∑ c₁ : n, ∑ u₁ : Fin (d + 1), ∑ b₁ : n, ∑ c₂ : n, ∑ u₂ : Fin (d + 1), ∑ b₂ : n, _ := by
          calc
            (∑ u₁ : Fin (d + 1), ∑ b₁ : n, ∑ c₁ : n, _)
                = ∑ u₁ : Fin (d + 1), ∑ c₁ : n, ∑ b₁ : n, _ :=
                  Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
            _ = ∑ c₁ : n, ∑ u₁ : Fin (d + 1), ∑ b₁ : n, _ := Finset.sum_comm

theorem isCompletelyPositive_choiRankLift {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {D : Fin d → Matrix n n ℂ} (hD : ∀ i : Fin d, D i * psdPseudoInv A * A = D i) :
    IsCompletelyPositive (choiRankLift A D) := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
  have hPin := psdPseudoInv_posSemidef hA
  refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
  rw [choiMatrix_choiRankLift_dotProduct hA hD ξ]
  exact hPin.dotProduct_mulVec_nonneg _

/-- Every `2`-positive linear map `Φ : M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` satisfies the range-inclusion
condition `D_i A⁺ A = D_i` at `Fin.last d`, and its Choi peel-off component `choiPeelMap Φ (Fin.last d)`
coincides with `choiRankLift A D`. -/
theorem choiPeelMap_last_eq_choiRankLift_of_isTwoPositive {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive 2 Φ) :
    let A : Matrix n n ℂ := Φ (Matrix.single (Fin.last d) (Fin.last d) 1)
    let D : Fin d → Matrix n n ℂ := fun i => Φ (Matrix.single i.castSucc (Fin.last d) 1)
    (∀ i : Fin d, D i * psdPseudoInv A * A = D i) ∧
      choiPeelMap Φ (Fin.last d) = choiRankLift A D := by
  intro A D
  have hk1 : 1 ≤ 2 := by decide
  have hA : A.PosSemidef := apply_single_self_posSemidef_of_isKPositive hk1 hΦ (Fin.last d)
  have hAH : Aᴴ = A := hA.1.eq
  have hPinH : (psdPseudoInv A)ᴴ = psdPseudoInv A := (psdPseudoInv_isHermitian A).eq
  have hDh_eq : ∀ j : Fin d, (D j)ᴴ = Φ (Matrix.single (Fin.last d) j.castSucc 1) :=
    fun j => apply_single_conjTranspose_of_isKPositive hk1 hΦ j.castSucc (Fin.last d)
  have hRange : ∀ i : Fin d, D i * psdPseudoInv A * A = D i := by
    intro i
    let V : Matrix (Fin (d + 1)) (Fin 2) ℂ := Matrix.of fun a r =>
      if r = 0 then (if a = Fin.last d then 1 else 0)
      else (if a = i.castSucc then 1 else 0)
    have hCPV : IsCompletelyPositive (compressMap V Φ) :=
      (isKPositive_iff_forall_compressMap_isCompletelyPositive 2 Φ).mp hΦ V
    have hMV : (choiMatrix (compressMap V Φ)).PosSemidef :=
      (isCompletelyPositive_iff_choiMatrix_posSemidef _).mp hCPV
    let e : n ⊕ n → Fin 2 × n
      | Sum.inl b => (0, b)
      | Sum.inr b => (1, b)
    have hSub : ((choiMatrix (compressMap V Φ)).submatrix e e).PosSemidef := hMV.submatrix e
    have hVentry : ∀ (r₁ r₂ : Fin 2) (b₁ b₂ : n),
        choiMatrix (compressMap V Φ) (r₁, b₁) (r₂, b₂) =
          ∑ a₁ : Fin (d + 1), ∑ a₂ : Fin (d + 1),
            V a₁ r₁ * star (V a₂ r₂) * Φ (Matrix.single a₁ a₂ 1) b₁ b₂ := by
      intro r₁ r₂ b₁ b₂
      rw [choiMatrix_compressMap]
      unfold localCongruence
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
        Matrix.transpose_apply, Matrix.one_apply, star_mul', Fintype.sum_prod_type]
      calc
        (∑ a₂ : Fin (d + 1), ∑ c₂ : n,
          (∑ a₁ : Fin (d + 1), ∑ c₁ : n,
            (V a₁ r₁ * if b₁ = c₁ then (1 : ℂ) else 0) * choiMatrix Φ (a₁, c₁) (a₂, c₂)) *
          (star (V a₂ r₂) * star (if b₂ = c₂ then (1 : ℂ) else 0)))
            = ∑ a₂ : Fin (d + 1),
                (∑ a₁ : Fin (d + 1), V a₁ r₁ * choiMatrix Φ (a₁, b₁) (a₂, b₂)) *
                  star (V a₂ r₂) := by
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              rw [Finset.sum_eq_single b₂]
              · simp only [↓reduceIte, star_one, mul_one]
                congr 1
                refine Finset.sum_congr rfl fun a₁ _ => ?_
                rw [Finset.sum_eq_single b₁]
                · simp
                · intro c₁ _ hc₁; simp [hc₁.symm]
                · intro h; exact absurd (Finset.mem_univ b₁) h
              · intro c₂ _ hc₂; simp [hc₂.symm]
              · intro h; exact absurd (Finset.mem_univ b₂) h
        _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₂ _ => by rw [choiMatrix_apply]; ring
    have hBlocks : (choiMatrix (compressMap V Φ)).submatrix e e =
        Matrix.fromBlocks A (D i)ᴴ ((D i)ᴴ)ᴴ (Φ (Matrix.single i.castSucc i.castSucc 1)) := by
      ext (b₁ | b₁) (b₂ | b₂)
      · change choiMatrix (compressMap V Φ) (0, b₁) (0, b₂) = A b₁ b₂
        rw [hVentry, Finset.sum_eq_single (Fin.last d)]
        · rw [Finset.sum_eq_single (Fin.last d)]
          · simp [V, A]
          · intro a₂ _ ha₂; simp [V, ha₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun a₂ _ => ?_
          simp [V, ha₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change choiMatrix (compressMap V Φ) (0, b₁) (1, b₂) = (D i)ᴴ b₁ b₂
        rw [hDh_eq i, hVentry, Finset.sum_eq_single (Fin.last d)]
        · rw [Finset.sum_eq_single i.castSucc]
          · simp [V]
          · intro a₂ _ ha₂; simp [V, ha₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun a₂ _ => ?_
          simp [V, ha₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change choiMatrix (compressMap V Φ) (1, b₁) (0, b₂) = ((D i)ᴴ)ᴴ b₁ b₂
        rw [Matrix.conjTranspose_conjTranspose, hVentry, Finset.sum_eq_single i.castSucc]
        · rw [Finset.sum_eq_single (Fin.last d)]
          · simp [V, D]
          · intro a₂ _ ha₂; simp [V, ha₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun a₂ _ => ?_
          simp [V, ha₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · change choiMatrix (compressMap V Φ) (1, b₁) (1, b₂) =
          Φ (Matrix.single i.castSucc i.castSucc 1) b₁ b₂
        rw [hVentry, Finset.sum_eq_single i.castSucc]
        · rw [Finset.sum_eq_single i.castSucc]
          · simp [V]
          · intro a₂ _ ha₂; simp [V, ha₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun a₂ _ => ?_
          simp [V, ha₁]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hBlocks] at hSub
    have hB := ((posSemidef_fromBlocks_iff_schur A (D i)ᴴ
      (Φ (Matrix.single i.castSucc i.castSucc 1))).mp hSub).2.1
    have hConj : (A * psdPseudoInv A * (D i)ᴴ)ᴴ = D i := by
      rw [hB, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hPinH, hAH] at hConj
    simpa only [Matrix.mul_assoc] using hConj
  refine ⟨hRange, ?_⟩
  apply_fun choiMatrix using fun Ψ₁ Ψ₂ h => by
    rw [← mapOfChoi_choiMatrix Ψ₁, ← mapOfChoi_choiMatrix Ψ₂, h]
  ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
  rw [choiPeelMap, choiRankLift, choiMatrix_mapOfChoi, choiMatrix_mapOfChoi, Matrix.of_apply,
    Matrix.of_apply]
  refine Fin.lastCases ?_ (fun i => ?_) u₁
  · refine Fin.lastCases ?_ (fun j => ?_) u₂
    · simp only [Fin.lastCases_last]
      change (A * psdPseudoInv A * A) b₁ b₂ = A b₁ b₂
      rw [self_mul_psdPseudoInv_mul_self hA.1]
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      change (A * psdPseudoInv A * Φ (Matrix.single (Fin.last d) j.castSucc 1)) b₁ b₂ =
        (D j)ᴴ b₁ b₂
      rw [← hDh_eq j]
      have h1 : (D j * psdPseudoInv A * A)ᴴ = (D j)ᴴ := by rw [hRange j]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAH, hPinH] at h1
      have h2 : A * psdPseudoInv A * (D j)ᴴ = (D j)ᴴ := by simpa only [Matrix.mul_assoc] using h1
      rw [h2]
  · refine Fin.lastCases ?_ (fun j => ?_) u₂
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      change (D i * psdPseudoInv A * A) b₁ b₂ = D i b₁ b₂
      rw [hRange i]
    · simp only [Fin.lastCases_castSucc]
      change (D i * psdPseudoInv A * Φ (Matrix.single (Fin.last d) j.castSucc 1)) b₁ b₂ =
        (D i * psdPseudoInv A * (D j)ᴴ) b₁ b₂
      rw [hDh_eq j]

private theorem choiMatrix_trivialLift_castSucc_dotProduct {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ξ : Fin (d + 1) × n → ℂ) :
    let ψ : Fin d × n → ℂ := fun q => ξ (q.1.castSucc, q.2)
    star ξ ⬝ᵥ (choiMatrix (trivialLift Fin.castSuccEmb κ)).mulVec ξ =
      star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ := by
  intro ψ
  have hEntry : ∀ (u₁ u₂ : Fin (d + 1)) (b₁ b₂ : n),
      choiMatrix (trivialLift Fin.castSuccEmb κ) (u₁, b₁) (u₂, b₂) =
        Fin.lastCases 0
          (fun i => Fin.lastCases 0 (fun j => choiMatrix κ (i, b₁) (j, b₂)) u₂) u₁ := by
    intro u₁ u₂ b₁ b₂
    rw [choiMatrix_apply, trivialLift, congruenceMap_apply, Matrix.conjTranspose_conjTranspose]
    have hsingle : ∀ (v₁ v₂ : Fin (d + 1)) (a₁ a₂ : Fin d),
        ((embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
          Matrix.single v₁ v₂ (1 : ℂ) *
          embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))) a₁ a₂ =
        (if a₁.castSucc = v₁ then (1 : ℂ) else 0) *
          (if a₂.castSucc = v₂ then (1 : ℂ) else 0) := by
      intro v₁ v₂ a₁ a₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedMatrix, Matrix.single_apply]
      rw [Finset.sum_eq_single v₂]
      · rw [Finset.sum_eq_single v₁]
        · simp only [Fin.castSuccEmb_apply]
          by_cases h1 : a₁.castSucc = v₁ <;> by_cases h2 : a₂.castSucc = v₂ <;> simp [h1, h2]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ v₁) h
      · intro y _ hy
        have h0 : (∑ x : Fin (d + 1),
            star (if (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) a₁ = x then (1 : ℂ) else 0) *
              if v₁ = x ∧ v₂ = y then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hy.symm]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ v₂) h
    refine Fin.lastCases ?_ (fun i => ?_) u₁
    · simp only [Fin.lastCases_last]
      have h0 : (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
          Matrix.single (Fin.last d) u₂ (1 : ℂ) *
          embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) = 0 := by
        ext a₁ a₂
        rw [hsingle]
        simp [Fin.castSucc_ne_last a₁]
      rw [h0, map_zero, Matrix.zero_apply]
    · refine Fin.lastCases ?_ (fun j => ?_) u₂
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have h0 : (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
            Matrix.single i.castSucc (Fin.last d) (1 : ℂ) *
            embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) = 0 := by
          ext a₁ a₂
          rw [hsingle]
          simp [Fin.castSucc_ne_last a₂]
        rw [h0, map_zero, Matrix.zero_apply]
      · simp only [Fin.lastCases_castSucc]
        have h1 : (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))ᴴ *
            Matrix.single i.castSucc j.castSucc (1 : ℂ) *
            embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) =
            Matrix.single i j (1 : ℂ) := by
          ext a₁ a₂
          rw [hsingle, Matrix.single_apply]
          by_cases h1 : a₁ = i <;> by_cases h2 : a₂ = j
          · subst h1; subst h2; simp
          · subst h1
            have hne : a₂.castSucc ≠ j.castSucc := fun h => h2 (Fin.castSucc_inj.mp h)
            simp [Ne.symm h2, hne]
          · have hne : a₁.castSucc ≠ i.castSucc := fun h => h1 (Fin.castSucc_inj.mp h)
            simp [Ne.symm h1, hne]
          · have hne : a₁.castSucc ≠ i.castSucc := fun h => h1 (Fin.castSucc_inj.mp h)
            simp [Ne.symm h1, hne]
        rw [h1, choiMatrix_apply]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, hEntry, Pi.star_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b₁ _ => ?_
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- **Simultaneous `2 × 2` Schur-Complement Characterization of `2`-Positivity**:
for any linear map `κ : M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`, positive semidefinite corner block `A : M_n(ℂ)`,
and off-diagonal blocks `D : Fin d → M_n(ℂ)` satisfying `D_i A⁺ A = D_i`, the lifted map
`trivialLift Fin.castSuccEmb κ + choiRankLift A D : M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` is `2`-positive if
and only if for all `u₁, u₂ : Fin d → ℂ`, `w₁, w₂ : n → ℂ`, and `z₁, z₂ : ℂ`
(with `ψ = vecTensor u₁ w₁ + vecTensor u₂ w₂` and
`y = choiCouplingVec D ψ + A.mulVec (z₁ • w₁ + z₂ • w₂)`),
`0 ≤ star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ + star y ⬝ᵥ (psdPseudoInv A).mulVec y`. -/
theorem isTwoPositive_choiRankLift_iff_forall_schur {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {D : Fin d → Matrix n n ℂ} (hD : ∀ i : Fin d, D i * psdPseudoInv A * A = D i) :
    IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift A D) ↔
      ∀ (u₁ u₂ : Fin d → ℂ) (w₁ w₂ : n → ℂ) (z₁ z₂ : ℂ),
        let ψ : Fin d × n → ℂ := vecTensor u₁ w₁ + vecTensor u₂ w₂
        let y : n → ℂ := choiCouplingVec D ψ + A.mulVec (z₁ • w₁ + z₂ • w₂)
        0 ≤ star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ + star y ⬝ᵥ (psdPseudoInv A).mulVec y := by
  rw [isKPositive_iff_choiMatrix_dotProduct_nonneg]
  constructor
  · intro h2 u₁ u₂ w₁ w₂ z₁ z₂
    let U : Fin 2 → Fin (d + 1) → ℂ := fun r =>
      if r = 0 then Fin.lastCases z₁ u₁ else Fin.lastCases z₂ u₂
    let W : Fin 2 → n → ℂ := fun r => if r = 0 then w₁ else w₂
    let Ξ : Fin (d + 1) × n → ℂ := ∑ r : Fin 2, vecTensor (U r) (W r)
    have hSR : HasSchmidtRankAtMost 2 Ξ := ⟨U, W, rfl⟩
    have hnn := h2 Ξ hSR
    rw [choiMatrix_add, Matrix.add_mulVec, dotProduct_add,
      choiMatrix_trivialLift_castSucc_dotProduct,
      choiMatrix_choiRankLift_dotProduct hA hD Ξ] at hnn
    have hψ_eq : (fun q : Fin d × n => Ξ (q.1.castSucc, q.2)) =
        vecTensor u₁ w₁ + vecTensor u₂ w₂ := by
      ext ⟨i, b⟩
      simp [Ξ, Fin.sum_univ_two, U, W, vecTensor]
    have hx_eq : (fun b : n => Ξ (Fin.last d, b)) = z₁ • w₁ + z₂ • w₂ := by
      ext b
      simp [Ξ, Fin.sum_univ_two, U, W, vecTensor]
    simpa only [hψ_eq, hx_eq] using hnn
  · intro hall Ξ hSR
    rcases hSR with ⟨U, W, rfl⟩
    let u₁ : Fin d → ℂ := fun i => U 0 i.castSucc
    let u₂ : Fin d → ℂ := fun i => U 1 i.castSucc
    let w₁ : n → ℂ := W 0
    let w₂ : n → ℂ := W 1
    let z₁ : ℂ := U 0 (Fin.last d)
    let z₂ : ℂ := U 1 (Fin.last d)
    let Ξ₀ : Fin (d + 1) × n → ℂ := ∑ r : Fin 2, vecTensor (U r) (W r)
    change 0 ≤ star Ξ₀ ⬝ᵥ (choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift A D)).mulVec Ξ₀
    rw [choiMatrix_add, Matrix.add_mulVec, dotProduct_add,
      choiMatrix_trivialLift_castSucc_dotProduct,
      choiMatrix_choiRankLift_dotProduct hA hD Ξ₀]
    have hψ_eq : (fun q : Fin d × n => Ξ₀ (q.1.castSucc, q.2)) =
        vecTensor u₁ w₁ + vecTensor u₂ w₂ := by
      ext ⟨i, b⟩
      simp [Ξ₀, Fin.sum_univ_two, u₁, u₂, w₁, w₂, vecTensor]
    have hx_eq : (fun b : n => Ξ₀ (Fin.last d, b)) = z₁ • w₁ + z₂ • w₂ := by
      ext b
      simp [Ξ₀, Fin.sum_univ_two, z₁, z₂, w₁, w₂, vecTensor]
    rw [hψ_eq, hx_eq]
    exact hall u₁ u₂ w₁ w₂ z₁ z₂

private theorem dotProduct_mulVec_im_eq_zero_of_isHermitian {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (x : α → ℂ) :
    (star x ⬝ᵥ M.mulVec x).im = 0 := by
  have hconj : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
    calc
      star (star x ⬝ᵥ M.mulVec x) = star (M.mulVec x) ⬝ᵥ x := by
        simp [dotProduct, mul_comm]
      _ = star x ⬝ᵥ M.mulVec x := star_mulVec_dotProduct_of_isHermitian hM x x
  have him : (star (star x ⬝ᵥ M.mulVec x)).im = -(star x ⬝ᵥ M.mulVec x).im := Complex.conj_im _
  rw [hconj] at him
  linarith

/-- **Unified Orthogonal-Projection Simultaneous `2 × 2` Schur-Complement Equivalence**:
for any `1`-positive map `κ : M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`, Hermitian idempotent projection `P : M_n(ℂ)`
(`P * P = P` and `P.IsHermitian`, covering both `P = 1` and `P = rankThreeProj4`), and coupling
blocks `D : Fin d → M_n(ℂ)` satisfying `D_i P = D_i`,
`IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift P D)` holds if and only if for all
`u₁, u₂ : Fin d → ℂ`, `w₁, w₂ : n → ℂ`, and `z₁, z₂ : ℂ` (`ψ = vecTensor u₁ w₁ + vecTensor u₂ w₂`),
`0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re + ∑ b : n, Complex.normSq (choiCouplingVec D ψ b + z₁ * P.mulVec w₁ b + z₂ * P.mulVec w₂ b)`. -/
theorem isTwoPositive_choiProjectionLift_iff_normSq {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ} (hκ : IsKPositive 1 κ)
    {P : Matrix n n ℂ} (hPHerm : P.IsHermitian) (hPIdem : P * P = P)
    {D : Fin d → Matrix n n ℂ} (hDP : ∀ i : Fin d, D i * P = D i) :
    IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift P D) ↔
      ∀ (u₁ u₂ : Fin d → ℂ) (w₁ w₂ : n → ℂ) (z₁ z₂ : ℂ),
        let ψ : Fin d × n → ℂ := vecTensor u₁ w₁ + vecTensor u₂ w₂
        0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re +
          ∑ b : n, Complex.normSq
            (choiCouplingVec D ψ b + z₁ * P.mulVec w₁ b + z₂ * P.mulVec w₂ b) := by
  have hPin : psdPseudoInv P = P := psdPseudoInv_eq_self_of_isHermitian_idempotent hPHerm hPIdem
  have hP_psd : P.PosSemidef := by
    have h1 : P = P * Pᴴ := by rw [hPHerm.eq, hPIdem]
    rw [h1]; exact Matrix.posSemidef_self_mul_conjTranspose P
  have hD_range : ∀ i : Fin d, D i * psdPseudoInv P * P = D i := by
    intro i; rw [hPin, hDP i, hDP i]
  have hCHerm : (choiMatrix κ).IsHermitian :=
    isHermitian_choiMatrix_of_isKPositive (le_refl 1) hκ
  rw [isTwoPositive_choiRankLift_iff_forall_schur κ hP_psd hD_range]
  have hP_dVec : ∀ ψ : Fin d × n → ℂ, P.mulVec (choiCouplingVec D ψ) = choiCouplingVec D ψ := by
    intro ψ
    unfold choiCouplingVec
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_mulVec]
    have hPDh : P * (D i)ᴴ = (D i)ᴴ := by
      have h1 : (D i * P)ᴴ = (D i)ᴴ := by rw [hDP i]
      rwa [Matrix.conjTranspose_mul, hPHerm.eq] at h1
    rw [hPDh]
  have hQuadEq : ∀ (u₁ u₂ : Fin d → ℂ) (w₁ w₂ : n → ℂ) (z₁ z₂ : ℂ),
      let ψ : Fin d × n → ℂ := vecTensor u₁ w₁ + vecTensor u₂ w₂
      let y : n → ℂ := choiCouplingVec D ψ + P.mulVec (z₁ • w₁ + z₂ • w₂)
      star y ⬝ᵥ (psdPseudoInv P).mulVec y =
        ((∑ b : n, Complex.normSq
          (choiCouplingVec D ψ b + z₁ * P.mulVec w₁ b + z₂ * P.mulVec w₂ b) : ℝ) : ℂ) := by
    intro u₁ u₂ w₁ w₂ z₁ z₂ ψ y
    have hyP : P.mulVec y = y := by
      dsimp [y]
      rw [Matrix.mulVec_add, hP_dVec ψ, Matrix.mulVec_mulVec, hPIdem]
    have hy_entry : ∀ b : n,
        y b = choiCouplingVec D ψ b + z₁ * P.mulVec w₁ b + z₂ * P.mulVec w₂ b := by
      intro b
      dsimp [y]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp [add_assoc]
    rw [hPin, hyP]
    simp only [dotProduct, Pi.star_apply, hy_entry, Complex.star_def, mul_comm, Complex.mul_conj]
    norm_cast
  constructor
  · intro hall u₁ u₂ w₁ w₂ z₁ z₂
    have h := hall u₁ u₂ w₁ w₂ z₁ z₂
    dsimp only at h ⊢
    rw [hQuadEq u₁ u₂ w₁ w₂ z₁ z₂] at h
    simpa [Complex.add_re] using (Complex.nonneg_iff.mp h).1
  · intro hall u₁ u₂ w₁ w₂ z₁ z₂
    dsimp only
    rw [hQuadEq u₁ u₂ w₁ w₂ z₁ z₂]
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simpa [Complex.add_re] using hall u₁ u₂ w₁ w₂ z₁ z₂
    · rw [Complex.add_im,
        dotProduct_mulVec_im_eq_zero_of_isHermitian hCHerm (vecTensor u₁ w₁ + vecTensor u₂ w₂)]
      simp

/-- Gram–Schmidt orthonormalization of any two-term right codomain span on `Fin (r + 2)`. -/
private theorem exists_orthonormal_pair_span_fin_add_two {d r : ℕ}
    (u₁ u₂ : Fin d → ℂ) (w₁ w₂ : Fin (r + 2) → ℂ) :
    ∃ (e₁ e₂ : Fin (r + 2) → ℂ) (u₁' u₂' : Fin d → ℂ) (c₁₁ c₁₂ c₂₁ c₂₂ : ℂ),
      star e₁ ⬝ᵥ e₁ = 1 ∧ star e₂ ⬝ᵥ e₂ = 1 ∧ star e₁ ⬝ᵥ e₂ = 0 ∧
      w₁ = c₁₁ • e₁ + c₁₂ • e₂ ∧ w₂ = c₂₁ • e₁ + c₂₂ • e₂ ∧
      vecTensor u₁ w₁ + vecTensor u₂ w₂ = vecTensor u₁' e₁ + vecTensor u₂' e₂ := by
  have hex_perp : ∀ e₁ : Fin (r + 2) → ℂ, star e₁ ⬝ᵥ e₁ = 1 →
      ∃ e₂ : Fin (r + 2) → ℂ, star e₂ ⬝ᵥ e₂ = 1 ∧ star e₁ ⬝ᵥ e₂ = 0 := by
    intro e₁ _
    let i₀ : Fin (r + 2) := ⟨0, by omega⟩
    let i₁ : Fin (r + 2) := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by intro h; injection h with h'; omega
    by_cases h01 : e₁ i₀ = 0 ∧ e₁ i₁ = 0
    · refine ⟨Pi.single i₀ 1, ?_, ?_⟩
      · simp [dotProduct, Pi.single_apply]
      · simp [dotProduct, Pi.single_apply, h01.1]
    · let v : Fin (r + 2) → ℂ :=
        star (e₁ i₁) • Pi.single i₀ (1 : ℂ) - star (e₁ i₀) • Pi.single i₁ (1 : ℂ)
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply h01
        have h_at0 : star (e₁ i₁) = 0 := by
          have h := congrFun hv0 i₀
          simpa [v, Pi.single_apply, hi₀₁, Ne.symm hi₀₁] using h
        have h_at1 : -star (e₁ i₀) = 0 := by
          have h := congrFun hv0 i₁
          simpa [v, Pi.single_apply, hi₀₁, Ne.symm hi₀₁] using h
        exact ⟨star_eq_zero.mp (neg_eq_zero.mp h_at1), star_eq_zero.mp h_at0⟩
      let sv : ℝ := ∑ b : Fin (r + 2), Complex.normSq (v b)
      have hsv_pos : 0 < sv := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) ?_
        intro h0
        apply hv_ne; ext b
        exact Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h0.symm b
            (Finset.mem_univ b))
      let nv : ℝ := Real.sqrt sv
      have hnv_ne : nv ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsv_pos)
      have hnv_sq : nv ^ 2 = sv := Real.sq_sqrt (le_of_lt hsv_pos)
      let e₂ : Fin (r + 2) → ℂ := (((nv⁻¹ : ℝ) : ℂ)) • v
      refine ⟨e₂, ?_, ?_⟩
      · have hv_dot : star v ⬝ᵥ v = (sv : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, sv]
          norm_cast
        change star ((((nv⁻¹ : ℝ) : ℂ)) • v) ⬝ᵥ ((((nv⁻¹ : ℝ) : ℂ)) • v) = 1
        rw [star_smul, smul_dotProduct, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul]
        have h1 : nv⁻¹ * (nv⁻¹ * sv) = 1 := by rw [← hnv_sq]; field_simp [hnv_ne]
        simpa using congr_arg (fun t : ℝ => (t : ℂ)) h1
      · have hev : star e₁ ⬝ᵥ v = 0 := by
          dsimp [v]
          rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
          simp [dotProduct, Pi.single_apply, smul_eq_mul, mul_comm]
        dsimp [e₂]
        rw [dotProduct_smul, hev, smul_zero]
  have hnorm_vec : ∀ w : Fin (r + 2) → ℂ, w ≠ 0 →
      ∃ (e : Fin (r + 2) → ℂ) (c : ℂ), star e ⬝ᵥ e = 1 ∧ w = c • e := by
    intro w hw
    let sw : ℝ := ∑ b : Fin (r + 2), Complex.normSq (w b)
    have hsw_pos : 0 < sw := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) ?_
      intro h0
      apply hw; ext b
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h0.symm b
          (Finset.mem_univ b))
    let nw : ℝ := Real.sqrt sw
    have hnw_ne : nw ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsw_pos)
    have hnw_sq : nw ^ 2 = sw := Real.sq_sqrt (le_of_lt hsw_pos)
    let cNwInv : ℂ := ((nw⁻¹ : ℝ) : ℂ)
    let e : Fin (r + 2) → ℂ := cNwInv • w
    let cNw : ℂ := (nw : ℂ)
    refine ⟨e, cNw, ?_, ?_⟩
    · have hw_dot : star w ⬝ᵥ w = (sw : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, sw]
        norm_cast
      change star (cNwInv • w) ⬝ᵥ (cNwInv • w) = 1
      rw [star_smul, smul_dotProduct, dotProduct_smul, hw_dot, smul_eq_mul, smul_eq_mul]
      have hc : star cNwInv = ((nw⁻¹ : ℝ) : ℂ) := by dsimp [cNwInv]; simp
      rw [hc]; dsimp [cNwInv]
      have h1 : nw⁻¹ * (nw⁻¹ * sw) = 1 := by rw [← hnw_sq]; field_simp [hnw_ne]
      exact_mod_cast h1
    · dsimp [e]
      rw [smul_smul]
      have h1 : cNw * cNwInv = 1 := by
        dsimp [cNw, cNwInv]; exact_mod_cast mul_inv_cancel₀ hnw_ne
      rw [h1, one_smul]
  by_cases hw₁ : w₁ = 0
  · subst hw₁
    by_cases hw₂ : w₂ = 0
    · subst hw₂
      let i₀ : Fin (r + 2) := ⟨0, by omega⟩
      let i₁ : Fin (r + 2) := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by intro h; injection h with h'; omega
      refine ⟨Pi.single i₀ 1, Pi.single i₁ 1, 0, 0, 0, 0, 0, 0, ?_, ?_, ?_, by simp, by simp, ?_⟩
      · simp [dotProduct, Pi.single_apply]
      · simp [dotProduct, Pi.single_apply]
      · simp [dotProduct, Pi.single_apply, Ne.symm hi₀₁]
      · simp
    · obtain ⟨e₁, c₂, he₁, hw₂_eq⟩ := hnorm_vec w₂ hw₂
      obtain ⟨e₂, he₂, horth⟩ := hex_perp e₁ he₁
      refine ⟨e₁, e₂, c₂ • u₂, 0, 0, 0, c₂, 0, he₁, he₂, horth, by simp, by simpa using hw₂_eq, ?_⟩
      rw [vecTensor_zero_right, zero_add, vecTensor_zero_left, add_zero, hw₂_eq,
        vecTensor_smul_right, vecTensor_smul_left]
  · obtain ⟨e₁, c₁, he₁, hw₁_eq⟩ := hnorm_vec w₁ hw₁
    let α : ℂ := star e₁ ⬝ᵥ w₂
    let w₂p : Fin (r + 2) → ℂ := w₂ - α • e₁
    have hw₂p_orth : star e₁ ⬝ᵥ w₂p = 0 := by
      dsimp [w₂p, α]
      rw [dotProduct_sub, dotProduct_smul, he₁, smul_eq_mul, mul_one, sub_self]
    by_cases hw₂p : w₂p = 0
    · have hw₂_eq : w₂ = α • e₁ := sub_eq_zero.mp hw₂p
      obtain ⟨e₂, he₂, horth⟩ := hex_perp e₁ he₁
      refine ⟨e₁, e₂, c₁ • u₁ + α • u₂, 0, c₁, 0, α, 0, he₁, he₂, horth,
        by simpa using hw₁_eq, by simpa using hw₂_eq, ?_⟩
      rw [hw₁_eq, hw₂_eq, vecTensor_smul_right, vecTensor_smul_right, vecTensor_add_left,
        vecTensor_smul_left, vecTensor_smul_left, vecTensor_zero_left, add_zero]
    · obtain ⟨e₂, c₂, he₂, hw₂p_eq⟩ := hnorm_vec w₂p hw₂p
      have hw₂_eq : w₂ = α • e₁ + c₂ • e₂ := by
        have h : w₂ = α • e₁ + w₂p := by dsimp [w₂p]; abel
        rw [h, hw₂p_eq]
      have horth : star e₁ ⬝ᵥ e₂ = 0 := by
        have hc₂_ne : c₂ ≠ 0 := by
          intro h0; apply hw₂p; rw [hw₂p_eq, h0, zero_smul]
        have h0 : c₂ * (star e₁ ⬝ᵥ e₂) = 0 := by
          have h1 := hw₂p_orth
          rw [hw₂p_eq, dotProduct_smul, smul_eq_mul] at h1
          exact h1
        exact (mul_eq_zero.mp h0).resolve_left hc₂_ne
      refine ⟨e₁, e₂, c₁ • u₁ + α • u₂, c₂ • u₂, c₁, 0, α, c₂, he₁, he₂, horth,
        by simpa using hw₁_eq, hw₂_eq, ?_⟩
      rw [hw₁_eq, hw₂_eq, vecTensor_add_right, vecTensor_smul_right, vecTensor_smul_right,
        vecTensor_smul_right, vecTensor_add_left, vecTensor_smul_left, vecTensor_smul_left,
        vecTensor_smul_left, add_assoc]

private theorem normSq_orthonormal_pair_pythagoras {α : Type*} [Fintype α]
    {e₁ e₂ : α → ℂ} (he₁ : star e₁ ⬝ᵥ e₁ = 1) (he₂ : star e₂ ⬝ᵥ e₂ = 1)
    (h12 : star e₁ ⬝ᵥ e₂ = 0) (y : α → ℂ) (z₁ z₂ : ℂ) :
    (∑ b : α, Complex.normSq (y b + z₁ * e₁ b + z₂ * e₂ b)) =
      (∑ b : α, Complex.normSq ((y - (star e₁ ⬝ᵥ y) • e₁ - (star e₂ ⬝ᵥ y) • e₂) b)) +
        Complex.normSq (z₁ + star e₁ ⬝ᵥ y) +
        Complex.normSq (z₂ + star e₂ ⬝ᵥ y) := by
  let rVec : α → ℂ := y - (star e₁ ⬝ᵥ y) • e₁ - (star e₂ ⬝ᵥ y) • e₂
  let ζ₁ : ℂ := z₁ + star e₁ ⬝ᵥ y
  let ζ₂ : ℂ := z₂ + star e₂ ⬝ᵥ y
  have h21 : star e₂ ⬝ᵥ e₁ = 0 := by
    have h : star (star e₁ ⬝ᵥ e₂) = star e₂ ⬝ᵥ e₁ := by simp [dotProduct, mul_comm]
    rw [← h, h12, star_zero]
  have hr1 : star e₁ ⬝ᵥ rVec = 0 := by
    dsimp [rVec]
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, he₁, h12]
    simp [smul_eq_mul]
  have hr2 : star e₂ ⬝ᵥ rVec = 0 := by
    dsimp [rVec]
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, h21, he₂]
    simp [smul_eq_mul]
  have h1r : star rVec ⬝ᵥ e₁ = 0 := by
    have h : star (star e₁ ⬝ᵥ rVec) = star rVec ⬝ᵥ e₁ := by simp [dotProduct, mul_comm]
    rw [← h, hr1, star_zero]
  have h2r : star rVec ⬝ᵥ e₂ = 0 := by
    have h : star (star e₂ ⬝ᵥ rVec) = star rVec ⬝ᵥ e₂ := by simp [dotProduct, mul_comm]
    rw [← h, hr2, star_zero]
  let lhsVec : α → ℂ := rVec + ζ₁ • e₁ + ζ₂ • e₂
  have hlhs_eq : ∀ b : α, y b + z₁ * e₁ b + z₂ * e₂ b = lhsVec b := by
    intro b
    dsimp [lhsVec, rVec, ζ₁, ζ₂]
    ring
  have hdot_normSq : ∀ v : α → ℂ,
      ((∑ b : α, Complex.normSq (v b) : ℝ) : ℂ) = star v ⬝ᵥ v := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    norm_cast
  have hC : (((∑ b : α, Complex.normSq (lhsVec b) : ℝ) : ℂ)) =
      (((∑ b : α, Complex.normSq (rVec b) : ℝ) : ℂ)) +
        ((Complex.normSq ζ₁ : ℝ) : ℂ) + ((Complex.normSq ζ₂ : ℝ) : ℂ) := by
    rw [hdot_normSq lhsVec, hdot_normSq rVec]
    have hns1 : ((Complex.normSq ζ₁ : ℝ) : ℂ) = star ζ₁ * ζ₁ := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hns2 : ((Complex.normSq ζ₂ : ℝ) : ℂ) = star ζ₂ * ζ₂ := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hns1, hns2]
    dsimp [lhsVec]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hr1, hr2, h1r, h2r, he₁, he₂, h12, h21,
      mul_zero, mul_one, add_zero, zero_add]
    simp only [Complex.star_def]
    ring
  simp_rw [hlhs_eq]
  dsimp [rVec, ζ₁, ζ₂] at hC
  exact_mod_cast hC

/-- **Closed-Form Orthonormal Simultaneous `2 × 2` Schur-Complement Equivalence (`A = I_{r+2}`)**:
for any `1`-positive map `κ : M_d(ℂ) →ₗ[ℂ] M_{r+2}(ℂ)` and coupling blocks
`D : Fin d → M_{r+2}(ℂ)`, the identity-anchored lift
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D : M_{d+1}(ℂ) →ₗ[ℂ] M_{r+2}(ℂ)` is `2`-positive
if and only if for every orthonormal pair `e₁, e₂ : Fin (r + 2) → ℂ`
(`star e₁ ⬝ᵥ e₁ = 1`, `star e₂ ⬝ᵥ e₂ = 1`, `star e₁ ⬝ᵥ e₂ = 0`) and every `u₁, u₂ : Fin d → ℂ`
(`ψ = vecTensor u₁ e₁ + vecTensor u₂ e₂`, `y = choiCouplingVec D ψ`),
`0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re + ∑ b, Complex.normSq ((y - (star e₁ ⬝ᵥ y) • e₁ - (star e₂ ⬝ᵥ y) • e₂) b)`. -/
theorem isTwoPositive_choiIdentityLift_iff_orthonormal {d r : ℕ}
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ}
    (hκ : IsKPositive 1 κ)
    (D : Fin d → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) :
    IsKPositive 2
      (trivialLift Fin.castSuccEmb κ +
        choiRankLift (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) D) ↔
      ∀ (e₁ e₂ : Fin (r + 2) → ℂ),
        star e₁ ⬝ᵥ e₁ = 1 → star e₂ ⬝ᵥ e₂ = 1 → star e₁ ⬝ᵥ e₂ = 0 →
        ∀ (u₁ u₂ : Fin d → ℂ),
          let ψ : Fin d × Fin (r + 2) → ℂ := vecTensor u₁ e₁ + vecTensor u₂ e₂
          let y : Fin (r + 2) → ℂ := choiCouplingVec D ψ
          0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re +
            ∑ b : Fin (r + 2),
              Complex.normSq ((y - (star e₁ ⬝ᵥ y) • e₁ - (star e₂ ⬝ᵥ y) • e₂) b) := by
  have h1Herm : (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ).IsHermitian := Matrix.isHermitian_one
  have h1Idem : (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) * 1 = 1 := Matrix.mul_one 1
  have hD1 : ∀ i : Fin d, D i * 1 = D i := fun i => Matrix.mul_one (D i)
  rw [isTwoPositive_choiProjectionLift_iff_normSq hκ h1Herm h1Idem hD1]
  constructor
  · intro hall e₁ e₂ he₁ he₂ h12 u₁ u₂ ψ y
    have h := hall u₁ u₂ e₁ e₂ (-(star e₁ ⬝ᵥ y)) (-(star e₂ ⬝ᵥ y))
    dsimp only at h
    simp only [Matrix.one_mulVec] at h
    rw [normSq_orthonormal_pair_pythagoras he₁ he₂ h12 y (-(star e₁ ⬝ᵥ y)) (-(star e₂ ⬝ᵥ y))] at h
    simpa [ψ, y] using h
  · intro horth u₁ u₂ w₁ w₂ z₁ z₂
    dsimp only
    simp only [Matrix.one_mulVec]
    obtain ⟨e₁, e₂, u₁', u₂', c₁₁, c₁₂, c₂₁, c₂₂, he₁, he₂, h12, hw₁, hw₂, hψ_eq⟩ :=
      exists_orthonormal_pair_span_fin_add_two u₁ u₂ w₁ w₂
    let ψ : Fin d × Fin (r + 2) → ℂ := vecTensor u₁' e₁ + vecTensor u₂' e₂
    let y : Fin (r + 2) → ℂ := choiCouplingVec D ψ
    let z₁' : ℂ := z₁ * c₁₁ + z₂ * c₂₁
    let z₂' : ℂ := z₁ * c₁₂ + z₂ * c₂₂
    have hvec : ∀ b : Fin (r + 2),
        choiCouplingVec D (vecTensor u₁ w₁ + vecTensor u₂ w₂) b + z₁ * w₁ b + z₂ * w₂ b =
          y b + z₁' * e₁ b + z₂' * e₂ b := by
      intro b
      rw [hψ_eq, hw₁, hw₂]
      dsimp [ψ, y, z₁', z₂']
      ring
    simp_rw [hvec, hψ_eq]
    rw [normSq_orthonormal_pair_pythagoras he₁ he₂ h12 y z₁' z₂']
    have hbase := horth e₁ e₂ he₁ he₂ h12 u₁' u₂'
    dsimp only at hbase
    have hnn1 : 0 ≤ Complex.normSq (z₁' + star e₁ ⬝ᵥ y) := Complex.normSq_nonneg _
    have hnn2 : 0 ≤ Complex.normSq (z₂' + star e₂ ⬝ᵥ y) := Complex.normSq_nonneg _
    linarith

/-- **Rank-`3` Kernel-Paired Schur Inequality (`P = rankThreeProj4`)**:
when `trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D` is `2`-positive (`κ`
`1`-positive, `D_i * rankThreeProj4 = D_i`), pairing any vector `e₁ ∈ Range(rankThreeProj4)`
(`rankThreeProj4.mulVec e₁ = e₁`) with the kernel basis vector
`e₄ = Pi.single 3 1` eliminates at most the single direction `e₁`, forcing
`0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re + ∑ b, Complex.normSq ((y - (star e₁ ⬝ᵥ y) • e₁) b)`
for `ψ = vecTensor u₁ e₁ + vecTensor u₂ (Pi.single 3 1)` and `y = choiCouplingVec D ψ`. -/
theorem choiRankThreeLift_kernel_pair_schur_nonneg {d : ℕ}
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hκ : IsKPositive 1 κ)
    {D : Fin d → Matrix (Fin 4) (Fin 4) ℂ}
    (hDP : ∀ i : Fin d, D i * rankThreeProj4 = D i)
    (h2 : IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D))
    {e₁ : Fin 4 → ℂ} (he₁_range : rankThreeProj4.mulVec e₁ = e₁)
    (u₁ u₂ : Fin d → ℂ) :
    let e₄ : Fin 4 → ℂ := Pi.single (3 : Fin 4) (1 : ℂ)
    let ψ : Fin d × Fin 4 → ℂ := vecTensor u₁ e₁ + vecTensor u₂ e₄
    let y : Fin 4 → ℂ := choiCouplingVec D ψ
    0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re +
      ∑ b : Fin 4, Complex.normSq ((y - (star e₁ ⬝ᵥ y) • e₁) b) := by
  intro e₄ ψ y
  have hP3H : rankThreeProj4.IsHermitian := canonicalProj_isHermitian 4 3
  have hP3I : rankThreeProj4 * rankThreeProj4 = rankThreeProj4 := canonicalProj_mul_self 4 3
  have hall := (isTwoPositive_choiProjectionLift_iff_normSq hκ hP3H hP3I hDP).mp h2
  have h := hall u₁ u₂ e₁ e₄ (-(star e₁ ⬝ᵥ y)) 0
  dsimp only at h
  have hP3_e₄ : rankThreeProj4.mulVec e₄ = 0 := by
    ext b
    change ∑ j : Fin 4, rankThreeProj4 b j * e₄ j = 0
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · by_cases hb : b = 3
      · subst hb; simp [rankThreeProj4, canonicalProj, e₄]
      · simp [rankThreeProj4, canonicalProj, hb]
    · intro j _ hj; simp [e₄, hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [he₁_range, hP3_e₄] at h
  have hEq : ∀ b : Fin 4,
      choiCouplingVec D (vecTensor u₁ e₁ + vecTensor u₂ e₄) b +
        -(star e₁ ⬝ᵥ y) * e₁ b + 0 * (0 : Fin 4 → ℂ) b =
        (y - (star e₁ ⬝ᵥ y) • e₁) b := by
    intro b
    dsimp [y, ψ]
    ring
  simp_rw [hEq] at h
  exact h

/-- **Canonical `I_4` vs. Constant-Rank-`3` Schur-Lift Equivalence**:
an indecomposable `2`-positive linear map
`Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` with uniform pure-image
operator rank `> 2` exists if and only if there exist an **indecomposable `1`-positive** linear map
`κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` and coupling blocks
`D : Fin d → Matrix (Fin 4) (Fin 4) ℂ` satisfying **either**:
1. **Rank-`4` identity-anchored Schur lift**:
   `Φ' = trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is `2`-positive (characterized in closed
   orthonormal form by `isTwoPositive_choiIdentityLift_iff_orthonormal`), indecomposable, and maps
   every nonzero pure state to rank `> 2`, **or**
2. **Uniform constant-rank-`3` projective-bundle lift**:
   `∀ i, D i * rankThreeProj4 = D i`, and
   `Φ' = trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D` is `2`-positive,
   indecomposable, and maps *every* nonzero pure state `pureProj v` to **exact operator rank `3`**. -/
theorem exists_twoPositive_indecomposable_all_pure_rank_gt_two_iff_canonical_schurLift {d : ℕ} :
    (∃ Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
        ∀ v : Fin (d + 1) → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) ↔
      ∃ (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin d → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          ((let Φ := trivialLift Fin.castSuccEmb κ +
              choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D
            IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
              ∀ v : Fin (d + 1) → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Φ (pureProj v))) ∨
           ((∀ i : Fin d, D i * rankThreeProj4 = D i) ∧
            let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
            IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
              ∀ v : Fin (d + 1) → ℂ, v ≠ 0 →
                HasOperatorRankAtMost 3 (Φ (pureProj v)) ∧
                  ¬ HasOperatorRankAtMost 2 (Φ (pureProj v)))) := by
  constructor
  · rintro ⟨Φ₀, h2₀, hnd₀, hgt2₀⟩
    obtain ⟨Φ, h2, hnd, hgt2, hcases⟩ :=
      exists_normalized_twoPositive_indecomposable_fin_succ_fin4 h2₀ hnd₀ hgt2₀
    have hcover : ∀ i : Fin (d + 1), i ≠ Fin.last d →
        i ∈ Set.range (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) := by
      intro i hi
      refine ⟨⟨i.1, ?_⟩, Fin.ext rfl⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h => hi (Fin.ext h)
    obtain ⟨hCP, _, hκ1, hEq⟩ :=
      choi_peelOff_kPositive (le_refl 1) h2 (Fin.last d) Fin.castSuccEmb hcover
    let κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
      congruenceMap (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))
        (Φ - choiPeelMap Φ (Fin.last d))
    let A : Matrix (Fin 4) (Fin 4) ℂ := Φ (Matrix.single (Fin.last d) (Fin.last d) 1)
    let D : Fin d → Matrix (Fin 4) (Fin 4) ℂ :=
      fun i => Φ (Matrix.single i.castSucc (Fin.last d) 1)
    obtain ⟨hDrange, hPeelEq⟩ := choiPeelMap_last_eq_choiRankLift_of_isTwoPositive h2
    have hΦ_sum : trivialLift Fin.castSuccEmb κ + choiRankLift A D = Φ := by
      calc
        trivialLift Fin.castSuccEmb κ + choiRankLift A D
            = choiRankLift A D + trivialLift Fin.castSuccEmb κ :=
              add_comm (trivialLift Fin.castSuccEmb κ) (choiRankLift A D)
        _ = choiPeelMap Φ (Fin.last d) + trivialLift Fin.castSuccEmb κ := by rw [← hPeelEq]
        _ = Φ := hEq.symm
    have hκ_nd : ¬ IsDecomposableMap κ := fun hκDec =>
      hnd (by
        rw [hEq]
        exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hCP)
          ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb κ).mpr hκDec))
    refine ⟨κ, D, hκ1, hκ_nd, ?_⟩
    rcases hcases with hA1 | ⟨hAP3, hle3⟩
    · left
      have hA_eq : A = 1 := hA1
      have hsum1 : trivialLift Fin.castSuccEmb κ +
          choiRankLift (1 : Matrix (Fin 4) (Fin 4) ℂ) D = Φ := by
        simpa only [hA_eq] using hΦ_sum
      dsimp only
      rw [hsum1]
      exact ⟨h2, hnd, hgt2⟩
    · right
      have hA_eq : A = rankThreeProj4 := hAP3
      have hP3_sq : rankThreeProj4 * rankThreeProj4 = rankThreeProj4 := canonicalProj_mul_self 4 3
      have hPinP3 : psdPseudoInv rankThreeProj4 = rankThreeProj4 :=
        psdPseudoInv_eq_self_of_isHermitian_idempotent
          (canonicalProj_isHermitian 4 3) hP3_sq
      have hDP3 : ∀ i : Fin d, D i * rankThreeProj4 = D i := by
        intro i
        have hi := hDrange i
        change D i * psdPseudoInv A * A = D i at hi
        rw [hA_eq, hPinP3, Matrix.mul_assoc, hP3_sq] at hi
        exact hi
      have hsum3 : trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D = Φ := by
        simpa only [hA_eq] using hΦ_sum
      refine ⟨hDP3, ?_⟩
      dsimp only
      rw [hsum3]
      exact ⟨h2, hnd, fun v hv => ⟨hle3 v hv, hgt2 v hv⟩⟩
  · rintro ⟨κ, D, _, _, (⟨h2, hnd, hgt2⟩ | ⟨_, h2, hnd, h3⟩)⟩
    · exact ⟨_, h2, hnd, hgt2⟩
    · exact ⟨_, h2, hnd, fun v hv => (h3 v hv).2⟩

/-! ### Section 4: In-range kernel-orthogonal witnesses and non-block-diagonal hook-compression unions -/

/-- **In-Range Kernel-Orthogonal Separating Witness Criterion**:
if `(W * ρ).trace.re < 0` while `0 ≤ (star ψ ⬝ᵥ W.mulVec ψ).re` holds for every vector
`ψ ∈ (ker ρ)ᗮ` of Schmidt rank at most `k` (requiring no global `k`-positivity outside `(ker ρ)ᗮ`),
then `ρ ∉ InSchmidtCone k`. -/
theorem not_inSchmidtCone_of_ker_orthog_witness {m n : Type*}
    [Fintype m] [Fintype n] {k : ℕ}
    (ρ W : Matrix (m × n) (m × n) ℂ)
    (htrace_neg : (W * ρ).trace.re < 0)
    (hnonneg : ∀ ψ : m × n → ℂ,
      (∀ z : m × n → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ ψ = 0) →
      HasSchmidtRankAtMost k ψ → 0 ≤ (star ψ ⬝ᵥ W.mulVec ψ).re) :
    ¬ InSchmidtCone k ρ := by
  intro hS
  obtain ⟨t, ψ, hSR, hker, hρ⟩ := (inSchmidtCone_iff_exists_ker_orthog k ρ).mp hS
  have htr : (W * ρ).trace = ∑ a : Fin t, star (ψ a) ⬝ᵥ W.mulVec (ψ a) := by
    rw [hρ, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => trace_mul_pureProj W (ψ a)
  have hre : 0 ≤ (W * ρ).trace.re := by
    rw [htr, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ => hnonneg (ψ a) (hker a) (hSR a)
  exact not_le_of_gt htrace_neg hre

/-- **Deficient Hermitian-Span Obstruction Criterion**:
if `W` annihilates the quadratic form `star ψ ⬝ᵥ W.mulVec ψ = 0` on every vector `ψ ∈ (ker ρ)ᗮ` of
Schmidt rank at most `k` (i.e., `W` lies in the orthogonal complement of
`span_ℂ {|ψ⟩⟨ψ| : ψ ∈ Range(ρ) ∩ Σ_k}`), while `(W * ρ).trace ≠ 0`, then `ρ ∉ InSchmidtCone k`. -/
theorem not_inSchmidtCone_of_hermitian_null_on_ker_orthog {m n : Type*}
    [Fintype m] [Fintype n] {k : ℕ}
    (ρ W : Matrix (m × n) (m × n) ℂ)
    (htrace_ne : (W * ρ).trace ≠ 0)
    (hnull : ∀ ψ : m × n → ℂ,
      (∀ z : m × n → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ ψ = 0) →
      HasSchmidtRankAtMost k ψ → star ψ ⬝ᵥ W.mulVec ψ = 0) :
    ¬ InSchmidtCone k ρ := by
  intro hS
  obtain ⟨t, ψ, hSR, hker, hρ⟩ := (inSchmidtCone_iff_exists_ker_orthog k ρ).mp hS
  apply htrace_ne
  rw [hρ, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [trace_mul_pureProj]
  exact hnull (ψ a) (hker a) (hSR a)

private theorem mul_posSemidef_eq_zero_of_mul_conjTranspose_eq_zero {α β : Type*}
    [Fintype α] [Fintype β]
    {M : Matrix α α ℂ} (hM : M.PosSemidef)
    {X : Matrix β α ℂ} (h0 : X * M * Xᴴ = 0) :
    X * M = 0 ∧ M * Xᴴ = 0 := by
  have hR : M * Xᴴ = 0 := by
    ext a b
    let e : α → ℂ := fun i => Xᴴ i b
    have hquad : star e ⬝ᵥ M.mulVec e = (X * M * Xᴴ) b b := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, e,
        Pi.star_apply, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => by ring
    rw [h0, Matrix.zero_apply] at hquad
    have hMe : M.mulVec e = 0 := (posSemidef_dotProduct_mulVec_eq_zero_iff hM e).mp hquad
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, e] using congrFun hMe a
  refine ⟨?_, hR⟩
  have hL : (M * Xᴴ)ᴴ = 0 := by rw [hR, Matrix.conjTranspose_zero]
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.1.eq] at hL

theorem hasSchmidtRankAtMost_kroneckerMap_right_of_operatorRank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] {d : ℕ}
    {Q : Matrix n n ℂ} (hQ : HasOperatorRankAtMost d Q) (ψ : m × n → ℂ) :
    HasSchmidtRankAtMost d ((kroneckerMap (1 : Matrix m m ℂ) Q).mulVec ψ) := by
  rcases hQ with ⟨u, v, hQeq⟩
  refine ⟨fun a i => ∑ j : n, star (v a j) * ψ (i, j), u, ?_⟩
  ext ⟨i₀, j₀⟩
  simp only [Matrix.mulVec, dotProduct, kroneckerMap, Matrix.one_apply, Finset.sum_apply,
    vecTensor_apply]
  rw [Fintype.sum_prod_type]
  have hcollapse :
      (∑ i : m, ∑ j : n, (if i₀ = i then (1 : ℂ) else 0) * Q j₀ j * ψ (i, j)) =
      ∑ j : n, Q j₀ j * ψ (i₀, j) := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hcollapse]
  calc
    (∑ j : n, Q j₀ j * ψ (i₀, j))
        = ∑ j : n, (∑ a : Fin d, u a j₀ * star (v a j)) * ψ (i₀, j) :=
          Finset.sum_congr rfl fun j _ => by rw [hQeq j₀ j]
    _ = ∑ j : n, ∑ a : Fin d, (star (v a j) * ψ (i₀, j)) * u a j₀ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin d, (∑ j : n, star (v a j) * ψ (i₀, j)) * u a j₀ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm

/-- Local filtering on subsystem `A` by any operator `P` of operator rank at most `k` maps every
positive semidefinite bipartite operator into `InSchmidtCone k`. -/
theorem inSchmidtCone_localCongruence_left_of_operatorRank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ}
    {P : Matrix m m ℂ} (hP : HasOperatorRankAtMost k P)
    {σ : Matrix (m × n) (m × n) ℂ} (hσ : σ.PosSemidef) :
    InSchmidtCone k (localCongruence P (1 : Matrix n n ℂ) σ) := by
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj σ).mp hσ
  refine ⟨t, fun i => (kroneckerMap P (1 : Matrix n n ℂ)).mulVec (ψ i),
    fun i => hasSchmidtRankAtMost_kroneckerMap_left_of_operatorRank hP (ψ i), ?_⟩
  unfold localCongruence
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => mul_pureProj_mul_conjTranspose _ _

/-- Local filtering on subsystem `B` by any operator `Q` of operator rank at most `k` maps every
positive semidefinite bipartite operator into `InSchmidtCone k`. -/
theorem inSchmidtCone_localCongruence_right_of_operatorRank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] {k : ℕ}
    {Q : Matrix n n ℂ} (hQ : HasOperatorRankAtMost k Q)
    {σ : Matrix (m × n) (m × n) ℂ} (hσ : σ.PosSemidef) :
    InSchmidtCone k (localCongruence (1 : Matrix m m ℂ) Q σ) := by
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj σ).mp hσ
  refine ⟨t, fun i => (kroneckerMap (1 : Matrix m m ℂ) Q).mulVec (ψ i),
    fun i => hasSchmidtRankAtMost_kroneckerMap_right_of_operatorRank hQ (ψ i), ?_⟩
  unfold localCongruence
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => mul_pureProj_mul_conjTranspose _ _

/-- **Non-Block-Diagonal Hook-Compression Union Theorem**:
let `P : M_m(ℂ)` (`P * P = P`, `P.IsHermitian`, `HasOperatorRankAtMost k₁ P`) and
`Q : M_n(ℂ)` (`Q * Q = Q`, `Q.IsHermitian`, `HasOperatorRankAtMost k₂ Q`) be local orthogonal
projections. Every bipartite `IsPPT` operator `ρ : M_{m×n}(ℂ)` vanishing on the complementary
corner `(1 - P) ⊗ (1 - Q)` (`localCongruence (1 - P) (1 - Q) ρ = 0`, i.e., supported on the
non-block-diagonal hook-compression union `S_{row(P)} + S_{col(Q)}`) decomposes as `ρ = ρ₁ + ρ₂`
into positive semidefinite operators `ρ₁` (supported on `P ⊗ I`) and `ρ₂` (supported on `I ⊗ Q`),
and therefore lies unconditionally in `InSchmidtCone (max k₁ k₂)`. -/
theorem inSchmidtCone_of_isPPT_hook_compression_union {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k₁ k₂ : ℕ}
    {P : Matrix m m ℂ} (hPHerm : P.IsHermitian) (hPIdem : P * P = P)
    (hPRank : HasOperatorRankAtMost k₁ P)
    {Q : Matrix n n ℂ} (hQHerm : Q.IsHermitian) (hQIdem : Q * Q = Q)
    (hQRank : HasOperatorRankAtMost k₂ Q)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    (hcorner : localCongruence (1 - P) (1 - Q) ρ = 0) :
    (∃ ρ₁ ρ₂ : Matrix (m × n) (m × n) ℂ,
      ρ₁.PosSemidef ∧ ρ₂.PosSemidef ∧
      localCongruence P (1 : Matrix n n ℂ) ρ₁ = ρ₁ ∧
      localCongruence (1 : Matrix m m ℂ) Q ρ₂ = ρ₂ ∧
      ρ = ρ₁ + ρ₂) ∧
    InSchmidtCone (max k₁ k₂) ρ := by
  let P' : Matrix m m ℂ := 1 - P
  let Q' : Matrix n n ℂ := 1 - Q
  have hP'H : P'ᴴ = P' := by
    dsimp [P']; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPHerm.eq]
  have hQ'H : Q'ᴴ = Q' := by
    dsimp [Q']; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQHerm.eq]
  have hP'I : P' * P' = P' := by
    dsimp [P']
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hPIdem]
    abel
  have hQ'I : Q' * Q' = Q' := by
    dsimp [Q']
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hQIdem]
    abel
  let Pr₁₁ : Matrix (m × n) (m × n) ℂ := kroneckerMap P' Q'
  let Pr₀₁ : Matrix (m × n) (m × n) ℂ := kroneckerMap P Q'
  let Pr₀₀ : Matrix (m × n) (m × n) ℂ := kroneckerMap P Q
  let Pr₁₀ : Matrix (m × n) (m × n) ℂ := kroneckerMap P' Q
  let PrP : Matrix (m × n) (m × n) ℂ := kroneckerMap P (1 : Matrix n n ℂ)
  let PrQ : Matrix (m × n) (m × n) ℂ := kroneckerMap (1 : Matrix m m ℂ) Q
  have hPr₁₁H : Pr₁₁ᴴ = Pr₁₁ := by
    dsimp [Pr₁₁]; rw [kroneckerMap_conjTranspose, hP'H, hQ'H]
  have hPr₀₁H : Pr₀₁ᴴ = Pr₀₁ := by
    dsimp [Pr₀₁]; rw [kroneckerMap_conjTranspose, hPHerm.eq, hQ'H]
  have hPr₀₀H : Pr₀₀ᴴ = Pr₀₀ := by
    dsimp [Pr₀₀]; rw [kroneckerMap_conjTranspose, hPHerm.eq, hQHerm.eq]
  have hPrQH : PrQᴴ = PrQ := by
    dsimp [PrQ]; rw [kroneckerMap_conjTranspose, Matrix.conjTranspose_one, hQHerm.eq]
  have hPr₀₁I : Pr₀₁ * Pr₀₁ = Pr₀₁ := by
    dsimp [Pr₀₁]; rw [kroneckerMap_mul, hPIdem, hQ'I]
  have hPrQI : PrQ * PrQ = PrQ := by
    dsimp [PrQ]; rw [kroneckerMap_mul, Matrix.mul_one, hQIdem]
  have hPr₁₁_zero : Pr₁₁ * ρ = 0 ∧ ρ * Pr₁₁ = 0 := by
    have hc : Pr₁₁ * ρ * Pr₁₁ᴴ = 0 := hcorner
    obtain ⟨hL, hR⟩ := mul_posSemidef_eq_zero_of_mul_conjTranspose_eq_zero hρ.1 hc
    rw [hPr₁₁H] at hR
    exact ⟨hL, hR⟩
  have hsum_proj : Pr₀₁ + PrQ = 1 - Pr₁₁ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Pr₀₁, PrQ, Pr₁₁, P', Q', kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj] <;> ring
  have hρ_sum_proj : (Pr₀₁ + PrQ) * ρ * (Pr₀₁ + PrQ) = ρ := by
    rw [hsum_proj, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, hPr₁₁_zero.1, hPr₁₁_zero.2, Matrix.zero_mul, sub_zero,
      sub_zero, sub_zero]
  have hPrQ_split : PrQ = Pr₀₀ + Pr₁₀ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [PrQ, Pr₀₀, Pr₁₀, P', kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply]
    by_cases hi : i₁ = i₂
    · simp [Matrix.one_apply, hi]; ring
    · simp [hi]
  -- Partial-transpose annihilation kills the cross-coherence `Pr₀₁ * ρ * Pr₁₀`:
  have hcross_zero : Pr₀₁ * ρ * Pr₁₀ = 0 := by
    have hPT_loc : localCongruence P' (Q'ᴴ)ᵀ (partialTransposeB ρ) = 0 := by
      rw [← partialTransposeB_localCongruence]
      change partialTransposeB (localCongruence (1 - P) (1 - Q) ρ) = 0
      rw [hcorner, partialTransposeB_zero]
    have hPT_R := (mul_posSemidef_eq_zero_of_mul_conjTranspose_eq_zero hρ.2 hPT_loc).2
    have hK_H : (kroneckerMap P' (Q'ᴴ)ᵀ)ᴴ = kroneckerMap P' Q'ᵀ := by
      rw [kroneckerMap_conjTranspose, hP'H, hQ'H]
      ext p q
      have hq_entry : star (Q' p.2 q.2) = Q' q.2 p.2 := congrFun (congrFun hQ'H q.2) p.2
      simp only [kroneckerMap_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, hq_entry]
    rw [hK_H] at hPT_R
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.zero_apply]
    have hentry : (Pr₀₁ * ρ * Pr₁₀) (i₁, j₁) (i₂, j₂) =
        ∑ a₁ : m, ∑ b₂ : n,
          P i₁ a₁ * Q b₂ j₂ *
            (partialTransposeB ρ * kroneckerMap P' Q'ᵀ) (a₁, b₂) (i₂, j₁) := by
      simp only [Matrix.mul_apply, Pr₀₁, Pr₁₀, kroneckerMap_apply, partialTransposeB,
        Matrix.transpose_apply, Fintype.sum_prod_type]
      calc
        (∑ a₂ : m, ∑ b₂ : n,
          (∑ a₁ : m, ∑ b₁ : n, P i₁ a₁ * Q' j₁ b₁ * ρ (a₁, b₁) (a₂, b₂)) *
            (P' a₂ i₂ * Q b₂ j₂))
            = ∑ a₂ : m, ∑ b₂ : n, ∑ a₁ : m, ∑ b₁ : n,
                P i₁ a₁ * Q b₂ j₂ * (ρ (a₁, b₁) (a₂, b₂) * (P' a₂ i₂ * Q' j₁ b₁)) := by
              refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b₁ _ => by ring
        _ = ∑ a₁ : m, ∑ b₂ : n, ∑ a₂ : m, ∑ b₁ : n,
              P i₁ a₁ * Q b₂ j₂ * (ρ (a₁, b₁) (a₂, b₂) * (P' a₂ i₂ * Q' j₁ b₁)) := by
              calc
                (∑ a₂ : m, ∑ b₂ : n, ∑ a₁ : m, ∑ b₁ : n, _)
                    = ∑ a₂ : m, ∑ a₁ : m, ∑ b₂ : n, ∑ b₁ : n, _ :=
                      Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
                _ = ∑ a₁ : m, ∑ a₂ : m, ∑ b₂ : n, ∑ b₁ : n, _ := Finset.sum_comm
                _ = ∑ a₁ : m, ∑ b₂ : n, ∑ a₂ : m, ∑ b₁ : n, _ :=
                      Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hentry, hPT_R]
    simp
  -- Chordal `2 × 2` block-PSD Schur complement splitting:
  let G₁₁ : Matrix (m × n) (m × n) ℂ := Pr₀₁ * ρ * Pr₀₁
  let B₁ : Matrix (m × n) (m × n) ℂ := Pr₀₁ * ρ * PrQ
  let C_Q : Matrix (m × n) (m × n) ℂ := PrQ * ρ * PrQ
  have hB₁_eq : B₁ = Pr₀₁ * ρ * Pr₀₀ := by
    dsimp [B₁]
    rw [hPrQ_split, Matrix.mul_add, hcross_zero, add_zero]
  have hB₁H : B₁ᴴ = PrQ * ρ * Pr₀₁ := by
    dsimp [B₁]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPrQH, hρ.1.1.eq, hPr₀₁H]
    simp only [Matrix.mul_assoc]
  have hB₁H_eq : B₁ᴴ = Pr₀₀ * ρ * Pr₀₁ := by
    rw [show B₁ᴴ = (Pr₀₁ * ρ * Pr₀₀)ᴴ by rw [hB₁_eq], Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hPr₀₀H, hρ.1.1.eq, hPr₀₁H]
    simp only [Matrix.mul_assoc]
  have hBlockPSD : (Matrix.fromBlocks G₁₁ B₁ B₁ᴴ C_Q).PosSemidef := by
    let W_blk : Matrix ((m × n) ⊕ (m × n)) (m × n) ℂ := Matrix.of fun s q =>
      Sum.casesOn s (fun p => Pr₀₁ p q) (fun p => PrQ p q)
    have hEq : Matrix.fromBlocks G₁₁ B₁ B₁ᴴ C_Q = W_blk * ρ * W_blkᴴ := by
      rw [hB₁H]
      conv_lhs =>
        rw [show G₁₁ = Pr₀₁ * ρ * Pr₀₁ᴴ by dsimp [G₁₁]; rw [hPr₀₁H],
            show B₁ = Pr₀₁ * ρ * PrQᴴ by dsimp [B₁]; rw [hPrQH],
            show PrQ * ρ * Pr₀₁ = PrQ * ρ * Pr₀₁ᴴ by rw [hPr₀₁H],
            show C_Q = PrQ * ρ * PrQᴴ by dsimp [C_Q]; rw [hPrQH]]
      ext (p₁ | p₁) (p₂ | p₂) <;>
        simp [W_blk, Matrix.fromBlocks, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEq]
    exact hρ.1.mul_mul_conjTranspose_same W_blk
  obtain ⟨hG₁₁_psd, hRange, hρ₂_psd⟩ :=
    (posSemidef_fromBlocks_iff_schur G₁₁ B₁ C_Q).mp hBlockPSD
  let Pin : Matrix (m × n) (m × n) ℂ := psdPseudoInv G₁₁
  have hPinH : Pinᴴ = Pin := (psdPseudoInv_isHermitian G₁₁).eq
  let K : Matrix (m × n) (m × n) ℂ := Pr₀₁ + B₁ᴴ * Pin
  let ρ₁ : Matrix (m × n) (m × n) ℂ := K * G₁₁ * Kᴴ
  let ρ₂ : Matrix (m × n) (m × n) ℂ := C_Q - B₁ᴴ * Pin * B₁
  have hρ₁_psd : ρ₁.PosSemidef := hG₁₁_psd.mul_mul_conjTranspose_same K
  have hB₁H_G₁₁ : B₁ᴴ * Pin * G₁₁ = B₁ᴴ := by
    have h1 : B₁ᴴ * (G₁₁ * Pin)ᴴ = B₁ᴴ := by
      rw [← Matrix.conjTranspose_mul]
      exact congr_arg Matrix.conjTranspose hRange
    have hGP : (G₁₁ * Pin)ᴴ = Pin * G₁₁ := by
      rw [Matrix.conjTranspose_mul, hPinH, hG₁₁_psd.1.eq]
    rw [hGP, ← Matrix.mul_assoc] at h1
    exact h1
  have hPr₀₁_G₁₁ : Pr₀₁ * G₁₁ = G₁₁ := by
    dsimp [G₁₁]
    calc
      Pr₀₁ * (Pr₀₁ * ρ * Pr₀₁) = (Pr₀₁ * Pr₀₁) * ρ * Pr₀₁ := by simp only [Matrix.mul_assoc]
      _ = Pr₀₁ * ρ * Pr₀₁ := by rw [hPr₀₁I]
  have hG₁₁_Pr₀₁ : G₁₁ * Pr₀₁ = G₁₁ := by
    dsimp [G₁₁]
    rw [Matrix.mul_assoc, hPr₀₁I]
  have hB₁H_Pr₀₁ : B₁ᴴ * Pr₀₁ = B₁ᴴ := by
    rw [hB₁H_eq, Matrix.mul_assoc, hPr₀₁I]
  have hρ₁_expand : ρ₁ = G₁₁ + B₁ + B₁ᴴ + B₁ᴴ * Pin * B₁ := by
    have hKH : Kᴴ = Pr₀₁ + Pin * B₁ := by
      dsimp [K]
      rw [Matrix.conjTranspose_add, hPr₀₁H, Matrix.conjTranspose_mul, hPinH,
        Matrix.conjTranspose_conjTranspose]
    dsimp [ρ₁]
    rw [hKH]
    dsimp [K]
    have hL : (Pr₀₁ + B₁ᴴ * Pin) * G₁₁ = G₁₁ + B₁ᴴ := by
      rw [Matrix.add_mul, hPr₀₁_G₁₁, hB₁H_G₁₁]
    rw [hL, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hG₁₁_Pr₀₁, hB₁H_Pr₀₁]
    have h2 : G₁₁ * (Pin * B₁) = B₁ := by
      rw [← Matrix.mul_assoc]; exact hRange
    have h4 : B₁ᴴ * (Pin * B₁) = B₁ᴴ * Pin * B₁ := by
      have hPin3 : Pin * G₁₁ * Pin = Pin := psdPseudoInv_mul_self_mul_psdPseudoInv G₁₁
      conv_lhs => rw [← hB₁H_G₁₁]
      calc
        (B₁ᴴ * Pin * G₁₁) * (Pin * B₁) = B₁ᴴ * (Pin * G₁₁ * Pin) * B₁ := by
          simp only [Matrix.mul_assoc]
        _ = B₁ᴴ * Pin * B₁ := by rw [hPin3]
    rw [h2, h4]
    abel
  have hsum_eq : ρ = ρ₁ + ρ₂ := by
    have hexp : (Pr₀₁ + PrQ) * ρ * (Pr₀₁ + PrQ) = G₁₁ + B₁ + B₁ᴴ + C_Q := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      dsimp [G₁₁, B₁, C_Q]
      rw [hB₁H]
      abel
    rw [← hρ_sum_proj, hexp, hρ₁_expand]
    dsimp [ρ₂]
    abel
  have hPrP_Pr₀₁ : PrP * Pr₀₁ = Pr₀₁ := by
    dsimp [PrP, Pr₀₁]
    rw [kroneckerMap_mul, hPIdem, Matrix.one_mul]
  have hPrP_Pr₀₀ : PrP * Pr₀₀ = Pr₀₀ := by
    dsimp [PrP, Pr₀₀]
    rw [kroneckerMap_mul, hPIdem, Matrix.one_mul]
  have hPrP_K : PrP * K = K := by
    dsimp [K]
    rw [Matrix.mul_add, hPrP_Pr₀₁, hB₁H_eq]
    have h1 : PrP * (Pr₀₀ * ρ * Pr₀₁ * Pin) = Pr₀₀ * ρ * Pr₀₁ * Pin := by
      calc
        PrP * (Pr₀₀ * ρ * Pr₀₁ * Pin) = (PrP * Pr₀₀) * ρ * Pr₀₁ * Pin := by
          simp only [Matrix.mul_assoc]
        _ = Pr₀₀ * ρ * Pr₀₁ * Pin := by rw [hPrP_Pr₀₀]
    rw [h1]
  have hρ₁_supp : localCongruence P (1 : Matrix n n ℂ) ρ₁ = ρ₁ := by
    unfold localCongruence
    change PrP * (K * G₁₁ * Kᴴ) * PrPᴴ = K * G₁₁ * Kᴴ
    have hR : Kᴴ * PrPᴴ = Kᴴ := by
      rw [← Matrix.conjTranspose_mul, hPrP_K]
    calc
      PrP * (K * G₁₁ * Kᴴ) * PrPᴴ = (PrP * K) * G₁₁ * (Kᴴ * PrPᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = K * G₁₁ * Kᴴ := by rw [hPrP_K, hR]
  have hPrQ_B₁H : PrQ * B₁ᴴ = B₁ᴴ := by
    rw [hB₁H]
    calc
      PrQ * (PrQ * ρ * Pr₀₁) = (PrQ * PrQ) * ρ * Pr₀₁ := by simp only [Matrix.mul_assoc]
      _ = PrQ * ρ * Pr₀₁ := by rw [hPrQI]
  have hB₁_PrQ : B₁ * PrQ = B₁ := by
    dsimp [B₁]
    rw [Matrix.mul_assoc, hPrQI]
  have hρ₂_supp : localCongruence (1 : Matrix m m ℂ) Q ρ₂ = ρ₂ := by
    unfold localCongruence
    change PrQ * (C_Q - B₁ᴴ * Pin * B₁) * PrQᴴ = C_Q - B₁ᴴ * Pin * B₁
    rw [hPrQH, Matrix.mul_sub, Matrix.sub_mul]
    have hC : PrQ * C_Q * PrQ = C_Q := by
      dsimp [C_Q]
      calc
        PrQ * (PrQ * ρ * PrQ) * PrQ = (PrQ * PrQ) * ρ * (PrQ * PrQ) := by
          simp only [Matrix.mul_assoc]
        _ = PrQ * ρ * PrQ := by rw [hPrQI]
    have hB : PrQ * (B₁ᴴ * Pin * B₁) * PrQ = B₁ᴴ * Pin * B₁ := by
      calc
        PrQ * (B₁ᴴ * Pin * B₁) * PrQ = (PrQ * B₁ᴴ) * Pin * (B₁ * PrQ) := by
          simp only [Matrix.mul_assoc]
        _ = B₁ᴴ * Pin * B₁ := by rw [hPrQ_B₁H, hB₁_PrQ]
    rw [hC, hB]
  refine ⟨⟨ρ₁, ρ₂, hρ₁_psd, hρ₂_psd, hρ₁_supp, hρ₂_supp, hsum_eq⟩, ?_⟩
  have hS₁ : InSchmidtCone k₁ ρ₁ := by
    rw [← hρ₁_supp]
    exact inSchmidtCone_localCongruence_left_of_operatorRank hPRank hρ₁_psd
  have hS₂ : InSchmidtCone k₂ ρ₂ := by
    rw [← hρ₂_supp]
    exact inSchmidtCone_localCongruence_right_of_operatorRank hQRank hρ₂_psd
  rw [hsum_eq]
  exact inSchmidtCone_add
    (inSchmidtCone_mono (Nat.le_max_left k₁ k₂) hS₁)
    (inSchmidtCone_mono (Nat.le_max_right k₁ k₂) hS₂)

/-- **Oblique `GL_m(ℂ) × GL_n(ℂ)` Hook-Compression Union Theorem**:
every bipartite `IsPPT` operator `ρ` supported on an arbitrary non-orthogonal hook-compression
union (`localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0` for invertible local operators
`A` with `A_inv * A = 1` and `B` with `B_inv * B = 1`, and orthogonal projections `P, Q` of
operator ranks at most `k₁, k₂`) lies unconditionally in `InSchmidtCone (max k₁ k₂)`. -/
theorem inSchmidtCone_of_isPPT_general_hook_compression_union {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k₁ k₂ : ℕ}
    {A A_inv : Matrix m m ℂ} (hA : A_inv * A = 1)
    {B B_inv : Matrix n n ℂ} (hB : B_inv * B = 1)
    {P : Matrix m m ℂ} (hPHerm : P.IsHermitian) (hPIdem : P * P = P)
    (hPRank : HasOperatorRankAtMost k₁ P)
    {Q : Matrix n n ℂ} (hQHerm : Q.IsHermitian) (hQIdem : Q * Q = Q)
    (hQRank : HasOperatorRankAtMost k₂ Q)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    (hcorner : localCongruence ((1 - P) * A) ((1 - Q) * B) ρ = 0) :
    InSchmidtCone (max k₁ k₂) ρ := by
  let σ : Matrix (m × n) (m × n) ℂ := localCongruence A B ρ
  have hσ_ppt : IsPPT σ := isPPT_localCongruence A B hρ
  have hσ_corner : localCongruence (1 - P) (1 - Q) σ = 0 := by
    have hcomp : localCongruence (1 - P) (1 - Q) σ =
        localCongruence ((1 - P) * A) ((1 - Q) * B) ρ := by
      unfold localCongruence
      dsimp [σ]
      unfold localCongruence
      rw [← kroneckerMap_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hcomp, hcorner]
  have hσ_S : InSchmidtCone (max k₁ k₂) σ :=
    (inSchmidtCone_of_isPPT_hook_compression_union hPHerm hPIdem hPRank
      hQHerm hQIdem hQRank hσ_ppt hσ_corner).2
  have hrec : localCongruence A_inv B_inv σ = ρ := by
    unfold localCongruence
    dsimp [σ]
    unfold localCongruence
    have hK : kroneckerMap A_inv B_inv * kroneckerMap A B = 1 := by
      rw [kroneckerMap_mul, hA, hB, kroneckerMap_one]
    have hKH : (kroneckerMap A B)ᴴ * (kroneckerMap A_inv B_inv)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hK, Matrix.conjTranspose_one]
    calc
      kroneckerMap A_inv B_inv * (kroneckerMap A B * ρ * (kroneckerMap A B)ᴴ) *
          (kroneckerMap A_inv B_inv)ᴴ
          = (kroneckerMap A_inv B_inv * kroneckerMap A B) * ρ *
              ((kroneckerMap A B)ᴴ * (kroneckerMap A_inv B_inv)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * ρ * 1 := by rw [hK, hKH]
      _ = ρ := by simp
  rw [← hrec]
  exact inSchmidtCone_localCongruence A_inv B_inv hσ_S

end TruthMines.QuquartPPTSchmidtNumber

