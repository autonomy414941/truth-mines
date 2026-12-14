import TruthMines.QuquartPPTSchmidtNumber.WoronowiczAndQutritDecomposability

/-!
# Hodge-Dual Frame Decomposability, Constructive Anisotropic Factor Splits, Single-Product-Kernel Reductions, and Choi-Swapped `I_3` Equivalence

Combines the unconditional Woronowicz (`2 ⊗ 3`, `3 ⊗ 2`) and Yang–Leung–Tang (`3 ⊗ 3`) theorems
from `WoronowiczAndQutritDecomposability` with `Gr(2, 4)` Hodge-dual Schur positivity
(`grassmannDualPair_posSemidef`) and the pseudoinverse-free anisotropic factor-split equation
`C * Cᴴ + T * Tᴴ = 1`, `N_i * Cᴴ + T * M_iᴴ = D_i` for **Open Quantum Problems E35**
(`https://openquantumproblems.com/p/E35`, `M_PPT(4, 4)`) and **Yang–Leung–Tang Question 3.9**
(`arXiv:1603.03534`, `M_PPT(3, 4)`):

## Main results
1. **Unconditional `2`-Frame Hodge-Dual and `3`-Frame Hyperplane Compression Decomposability**
   (`hodgeDual_twoFrame_compressions_decomposable_and_schurCP_fin2`,
   `hodgeDual_twoFrame_compressions_decomposable_and_schurCP_fin3`,
   `codomainCongruenceMap_fin3_isDecomposable_of_isTwoPositive_fin3`,
   `bicongruenceMap_fin3_isDecomposable_of_isTwoPositive_fin4`):
   * For every `1`-positive map `κ : M_d(ℂ) →ₗ[ℂ] M_4(ℂ)` (`d ∈ {2, 3}`) and every unitary
     `2 + 2` splitting `[V | W] ∈ U(4)`, both diagonal `2`-frame codomain compressions
     `codomainCongruenceMap Vᴴ κ` and `codomainCongruenceMap Wᴴ κ : M_d(ℂ) →ₗ[ℂ] M_2(ℂ)` are
     unconditionally decomposable, and when `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is
     `2`-positive, both `2d × 2d` Hodge-dual cross-coupled Schur maps are completely positive.
   * Every `3`-dimensional codomain compression `M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` of any `2`-positive map
     `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` and every `3 × 3` Alice–Bob bi-compression `M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` of
     any `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` is unconditionally decomposable.
2. **Constructive Projection-Complement and Two-Angle `[V | W]` Hodge-Dual Block Solutions of
   `C * Cᴴ + T * Tᴴ = 1`, `N_i * Cᴴ + T * M_iᴴ = D_i`**
   (`projectionAnisotropicSplit_identity`, `projectionAnisotropicSplit_coupling`,
   `isDecomposableMap_choiIdentityLift_of_projectionAnisotropicSplit`,
   `hodgeDualBlockSplit_identity`, `hodgeDualBlockSplit_coupling`,
   `hodgeDualSingularSplit_coupling_and_cp_of_crossBlock_zero`):
   explicit pseudoinverse-free constructive solutions covering rank-`1` hyperplane splits
   `P = pureProj u`, rank-`2` Grassmannian splits `P = W * Wᴴ`, two-angle `[V | W]` splits, and
   the singular boundary split `C = V * Vᴴ`, `T = W * Wᴴ` when `Vᴴ * D_i * W = 0`.
3. **Unconditional Single-Product-Kernel Separability (`2 ⊗ 4`) and `InSchmidtCone 2` (`3 ⊗ 4` &
   `4 ⊗ 3`) Plus `4 ⊗ 4` Hyperplane Slice Transfer**
   (`isSeparable_twoByFour_of_product_kernel`,
   `inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel`,
   `fin4_alice_slice_of_separable_inSchmidtCone_two`):
   every `2 ⊗ 4` PPT operator with even one nonzero product vector in `ker ρ ∪ ker ρ^{T_B}` is
   separable, and every `3 ⊗ 4` PPT operator with even one nonzero product vector in
   `ker ρ ∪ ker ρ^{T_B}` (including all orthogonal and non-orthogonal `3 ⊗ 4` UPB states) lies
   unconditionally in `InSchmidtCone 2`.
4. **Choi-Swapped `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` (`I_3` Rank-`1` `St(2, 3)` Perturbation) Equivalence for
   Yang–Leung–Tang Question 3.9 and Quantitative Negative-Expectation Schur Obstructions**
   (`isDecomposableMap_of_isTwoPositive_fin4_fin3_of_exists_rankAtMost_two`,
   `isDecomposableMap_of_isTwoPositive_fin3_fin4_of_exists_swap_rankAtMost_two`,
   `exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift`,
   `grassmannSchur_complement_normSq_ge_neg_choi_re`,
   `choiMatrix_nonneg_on_coupling_adj_ker_fin2`).
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Unconditional `2`-frame Hodge-dual and `3`-frame hyperplane compression decomposability -/

/-- Every `2`-dimensional codomain congruence `G * κ(·) * Gᴴ : M_2(ℂ) →ₗ[ℂ] M_2(ℂ)` of any
`1`-positive map `κ : M_2(ℂ) →ₗ[ℂ] M_n(ℂ)` is unconditionally decomposable. -/
theorem codomainCongruenceMap_fin2_isDecomposable_of_isPositive_fin2
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix (Fin 2) n ℂ)
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix n n ℂ} (hκ : IsKPositive 1 κ) :
    IsDecomposableMap (codomainCongruenceMap G κ) :=
  isDecomposableMap_of_isPositive_fin2_fin2 (isKPositive_codomainCongruenceMap G hκ)

/-- Every `2`-dimensional codomain congruence `G * κ(·) * Gᴴ : M_3(ℂ) →ₗ[ℂ] M_2(ℂ)` of any
`1`-positive map `κ : M_3(ℂ) →ₗ[ℂ] M_n(ℂ)` is unconditionally decomposable. -/
theorem codomainCongruenceMap_fin2_isDecomposable_of_isPositive_fin3
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix (Fin 2) n ℂ)
    {κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix n n ℂ} (hκ : IsKPositive 1 κ) :
    IsDecomposableMap (codomainCongruenceMap G κ) :=
  isDecomposableMap_of_isPositive_fin3_fin2 (isKPositive_codomainCongruenceMap G hκ)

/-- Every `3`-dimensional codomain congruence `G * κ(·) * Gᴴ : M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` of any
`1`-positive map `κ : M_2(ℂ) →ₗ[ℂ] M_n(ℂ)` is unconditionally decomposable. -/
theorem codomainCongruenceMap_fin3_isDecomposable_of_isPositive_fin2
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix (Fin 3) n ℂ)
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix n n ℂ} (hκ : IsKPositive 1 κ) :
    IsDecomposableMap (codomainCongruenceMap G κ) :=
  isDecomposableMap_of_isPositive_fin2_fin3 (isKPositive_codomainCongruenceMap G hκ)

/-- Every `3`-dimensional codomain congruence `G * Φ(·) * Gᴴ : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` of any
`2`-positive map `Φ : M_3(ℂ) →ₗ[ℂ] M_n(ℂ)` (in particular `n = Fin 4` for `3 ⊗ 4`) is
unconditionally decomposable. -/
theorem codomainCongruenceMap_fin3_isDecomposable_of_isTwoPositive_fin3
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix (Fin 3) n ℂ)
    {Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive 2 Φ) :
    IsDecomposableMap (codomainCongruenceMap G Φ) :=
  isDecomposableMap_of_isTwoPositive_fin3_fin3 (isKPositive_codomainCongruenceMap G hΦ)

/-- **Unconditional `3 × 3` Alice–Bob Bi-Compression Decomposability for `2`-Positive Maps on
`M_4(ℂ)` (`E35`)**:
for every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` and every pair of `3`-dimensional
compression matrices `U_A : Matrix (Fin 4) (Fin 3) ℂ` and `G_B : Matrix (Fin 3) (Fin 4) ℂ`, the
`3 × 3` bi-compressed map `Y ↦ G_B * Φ(U_A * Y * U_Aᴴ) * G_Bᴴ : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` is
unconditionally decomposable. -/
theorem bicongruenceMap_fin3_isDecomposable_of_isTwoPositive_fin4
    (U_A : Matrix (Fin 4) (Fin 3) ℂ) (G_B : Matrix (Fin 3) (Fin 4) ℂ)
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hΦ : IsKPositive 2 Φ) :
    IsDecomposableMap (codomainCongruenceMap G_B (congruenceMap U_A Φ)) :=
  isDecomposableMap_of_isTwoPositive_fin3_fin3
    (isKPositive_codomainCongruenceMap G_B (isKPositive_congruenceMap U_A hΦ))

/-- **Unconditional `Gr(2, 4)` Hodge-Dual `2`-Frame Decomposability & Schur Complete Positivity on
`3 ⊗ 4` (`d = 2`)**:
for every `1`-positive map `κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)`, coupling `D : Fin 2 → M_4(ℂ)` with
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` `2`-positive, and every unitary `2 + 2` block
splitting `[V | W] ∈ U(4)`, *both* pure codomain compressions `Vᴴ * κ(·) * V` and `Wᴴ * κ(·) * W`
are unconditionally decomposable on `M_2(ℂ) →ₗ[ℂ] M_2(ℂ)` while *both* cross-coupled Hodge-dual
Schur maps `mapOfChoi (grassmannSchurMatrix κ D V)` and `mapOfChoi (grassmannSchurMatrix κ D W)`
are completely positive. -/
theorem hodgeDual_twoFrame_compressions_decomposable_and_schurCP_fin2
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hκ : IsKPositive 1 κ)
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (hΦ : IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix _ _ ℂ) D))
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    IsDecomposableMap (codomainCongruenceMap Vᴴ κ) ∧
      IsDecomposableMap (codomainCongruenceMap Wᴴ κ) ∧
      IsCompletelyPositive (mapOfChoi (grassmannSchurMatrix κ D V)) ∧
      IsCompletelyPositive (mapOfChoi (grassmannSchurMatrix κ D W)) := by
  obtain ⟨hSV, hSW, _, _⟩ := grassmannDualPair_posSemidef hκ D hΦ hV hW hVW
  refine ⟨codomainCongruenceMap_fin2_isDecomposable_of_isPositive_fin2 Vᴴ hκ,
    codomainCongruenceMap_fin2_isDecomposable_of_isPositive_fin2 Wᴴ hκ, ?_, ?_⟩
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_mapOfChoi]; exact hSV
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_mapOfChoi]; exact hSW

/-- **Unconditional `Gr(2, 4)` Hodge-Dual `2`-Frame Decomposability & Schur Complete Positivity on
`4 ⊗ 4` (`E35`, `d = 3`)**:
for every `1`-positive map `κ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)`, coupling `D : Fin 3 → M_4(ℂ)` with
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` `2`-positive, and every unitary `2 + 2` block
splitting `[V | W] ∈ U(4)`, *both* pure codomain compressions `Vᴴ * κ(·) * V` and `Wᴴ * κ(·) * W`
are unconditionally decomposable on `M_3(ℂ) →ₗ[ℂ] M_2(ℂ)` (unlike `ℂ⁵`, where `W` has rank `3` and
`Wᴴ * κ(·) * W : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` can stay indecomposable), while *both* `6 × 6` cross-coupled
Hodge-dual Schur maps `mapOfChoi (grassmannSchurMatrix κ D V)` and
`mapOfChoi (grassmannSchurMatrix κ D W)` are completely positive. -/
theorem hodgeDual_twoFrame_compressions_decomposable_and_schurCP_fin3
    {κ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hκ : IsKPositive 1 κ)
    (D : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hΦ : IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix _ _ ℂ) D))
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    IsDecomposableMap (codomainCongruenceMap Vᴴ κ) ∧
      IsDecomposableMap (codomainCongruenceMap Wᴴ κ) ∧
      IsCompletelyPositive (mapOfChoi (grassmannSchurMatrix κ D V)) ∧
      IsCompletelyPositive (mapOfChoi (grassmannSchurMatrix κ D W)) := by
  obtain ⟨hSV, hSW, _, _⟩ := grassmannDualPair_posSemidef hκ D hΦ hV hW hVW
  refine ⟨codomainCongruenceMap_fin2_isDecomposable_of_isPositive_fin3 Vᴴ hκ,
    codomainCongruenceMap_fin2_isDecomposable_of_isPositive_fin3 Wᴴ hκ, ?_, ?_⟩
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_mapOfChoi]; exact hSV
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_mapOfChoi]; exact hSW

/-! ### Section 2: Constructive projection-complement and `[V | W]` Hodge-dual anisotropic factor splits -/

/-- Projection-complement CP corner factor `C(P, c) = c • (1 - P) + P`. -/
def projectionAnisotropicC {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (c : ℝ) : Matrix n n ℂ :=
  (c : ℂ) • (1 - P) + P

/-- Projection-complement co-CP corner factor `T(P, s) = s • (1 - P)`. -/
def projectionAnisotropicT {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  (s : ℂ) • (1 - P)

/-- Pseudoinverse-free co-CP boundary factor `M_i = s • ((1 - P) * F_i)ᴴ`. -/
def projectionAnisotropicM {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (F : Fin d → Matrix n n ℂ) (s : ℝ) (i : Fin d) :
    Matrix n n ℂ :=
  (s : ℂ) • ((1 - P) * F i)ᴴ

/-- Pseudoinverse-free CP boundary factor
`N_i = (D_i - s² • ((1 - P) * F_i)) * (c⁻¹ • (1 - P) + P)`. -/
noncomputable def projectionAnisotropicN {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (D F : Fin d → Matrix n n ℂ) (c s : ℝ) (i : Fin d) :
    Matrix n n ℂ :=
  (D i - ((s ^ 2 : ℝ) : ℂ) • ((1 - P) * F i)) * (((c⁻¹ : ℝ) : ℂ) • (1 - P) + P)

theorem projectionAnisotropicSplit_identity {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPH : Pᴴ = P) (hP2 : P * P = P)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    projectionAnisotropicC P c * (projectionAnisotropicC P c)ᴴ +
      projectionAnisotropicT P s * (projectionAnisotropicT P s)ᴴ = 1 := by
  have hQ_herm : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2, sub_self,
      sub_zero]
  have hQP : (1 - P) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self]
  have hPQ : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
  have hCH : (projectionAnisotropicC P c)ᴴ = projectionAnisotropicC P c := by
    unfold projectionAnisotropicC
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hQ_herm, hPH, Complex.star_def,
      Complex.conj_ofReal]
  have hTH : (projectionAnisotropicT P s)ᴴ = projectionAnisotropicT P s := by
    unfold projectionAnisotropicT
    rw [Matrix.conjTranspose_smul, hQ_herm, Complex.star_def, Complex.conj_ofReal]
  rw [hCH, hTH]
  unfold projectionAnisotropicC projectionAnisotropicT
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ2,
    hQP, hPQ, hP2, smul_zero, add_zero, zero_add]
  have hcsC : ((c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ)) = 1 := by
    exact_mod_cast (by nlinarith [hcs] : c * c + s * s = 1)
  calc
    ((c : ℂ) * (c : ℂ)) • (1 - P) + P + ((s : ℂ) * (s : ℂ)) • (1 - P)
        = ((c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ)) • (1 - P) + P := by
          rw [add_smul]; abel
    _ = (1 - P) + P := by rw [hcsC, one_smul]
    _ = 1 := sub_add_cancel 1 P

theorem projectionAnisotropicSplit_coupling {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPH : Pᴴ = P) (hP2 : P * P = P)
    (D F : Fin d → Matrix n n ℂ) {c s : ℝ} (hc : c ≠ 0) (i : Fin d) :
    projectionAnisotropicN P D F c s i * (projectionAnisotropicC P c)ᴴ +
      projectionAnisotropicT P s * (projectionAnisotropicM P F s i)ᴴ = D i := by
  have hQ_herm : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2, sub_self,
      sub_zero]
  have hQP : (1 - P) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self]
  have hPQ : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
  have hCH : (projectionAnisotropicC P c)ᴴ = projectionAnisotropicC P c := by
    unfold projectionAnisotropicC
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hQ_herm, hPH, Complex.star_def,
      Complex.conj_ofReal]
  have hInv : (((c⁻¹ : ℝ) : ℂ) • (1 - P) + P) * projectionAnisotropicC P c = 1 := by
    unfold projectionAnisotropicC
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ2,
      hQP, hPQ, hP2, smul_zero, add_zero, zero_add]
    have hcc : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hc
    rw [hcc, one_smul, sub_add_cancel]
  have hTM : projectionAnisotropicT P s * (projectionAnisotropicM P F s i)ᴴ =
      ((s ^ 2 : ℝ) : ℂ) • ((1 - P) * F i) := by
    unfold projectionAnisotropicT projectionAnisotropicM
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hQ2]
    congr 1
    exact_mod_cast (sq s).symm
  rw [hCH]
  unfold projectionAnisotropicN
  rw [Matrix.mul_assoc, hInv, Matrix.mul_one, hTM, sub_add_cancel]

/-- **Universal Constructive Projection-Complement Anisotropic Peel Theorem**:
for any Hermitian projection `P` (`Pᴴ = P`, `P² = P`, including rank-`1` hyperplane projections
`P = pureProj u` and rank-`2` Hodge-dual projections `P = W * Wᴴ`), any `(c, s)` with
`c² + s² = 1`, `c ≠ 0`, and any gauge matrices `F : Fin d → M_n(ℂ)`, decomposability of
`anisotropicFactorPeeledMap κ D (projectionAnisotropicN P D F c s) (projectionAnisotropicM P F s)`
immediately forces `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` to be decomposable. -/
theorem isDecomposableMap_choiIdentityLift_of_projectionAnisotropicSplit
    {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D F : Fin d → Matrix n n ℂ)
    {P : Matrix n n ℂ} (hPH : Pᴴ = P) (hP2 : P * P = P)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 0)
    (hdec : IsDecomposableMap (anisotropicFactorPeeledMap κ D
      (projectionAnisotropicN P D F c s) (projectionAnisotropicM P F s))) :
    IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D) :=
  (isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ D).mpr
    ⟨projectionAnisotropicC P c, projectionAnisotropicT P s,
     projectionAnisotropicN P D F c s, projectionAnisotropicM P F s,
     projectionAnisotropicSplit_identity hPH hP2 hcs,
     projectionAnisotropicSplit_coupling hPH hP2 D F hc, hdec⟩

/-- Two-angle `[V | W]` Hodge-dual block CP corner factor `c₁ • (V * Vᴴ) + c₂ • (W * Wᴴ)`. -/
def hodgeDualBlockC (V W : Matrix (Fin 4) (Fin 2) ℂ) (c₁ c₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (c₁ : ℂ) • (V * Vᴴ) + (c₂ : ℂ) • (W * Wᴴ)

/-- Two-angle `[V | W]` Hodge-dual block co-CP corner factor `s₁ • (V * Vᴴ) + s₂ • (W * Wᴴ)`. -/
def hodgeDualBlockT (V W : Matrix (Fin 4) (Fin 2) ℂ) (s₁ s₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (s₁ : ℂ) • (V * Vᴴ) + (s₂ : ℂ) • (W * Wᴴ)

/-- Two-angle `[V | W]` Hodge-dual block co-CP boundary factor
`M_i = (s₁ • (V * Vᴴ * F_i) + s₂ • (W * Wᴴ * F_i))ᴴ`. -/
def hodgeDualBlockM {d : ℕ} (V W : Matrix (Fin 4) (Fin 2) ℂ)
    (F : Fin d → Matrix (Fin 4) (Fin 4) ℂ) (s₁ s₂ : ℝ) (i : Fin d) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((s₁ : ℂ) • (V * Vᴴ * F i) + (s₂ : ℂ) • (W * Wᴴ * F i))ᴴ

/-- Two-angle `[V | W]` Hodge-dual block CP boundary factor solving
`N_i * Cᴴ + T * M_iᴴ = D_i` for all `c₁ ≠ 0`, `c₂ ≠ 0`. -/
noncomputable def hodgeDualBlockN {d : ℕ} (V W : Matrix (Fin 4) (Fin 2) ℂ)
    (D F : Fin d → Matrix (Fin 4) (Fin 4) ℂ) (c₁ s₁ c₂ s₂ : ℝ) (i : Fin d) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (D i - hodgeDualBlockT V W s₁ s₂ * (hodgeDualBlockM V W F s₁ s₂ i)ᴴ) *
    (((c₁⁻¹ : ℝ) : ℂ) • (V * Vᴴ) + ((c₂⁻¹ : ℝ) : ℂ) • (W * Wᴴ))

private theorem hodgeDual_ortho_projections
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    (V * Vᴴ)ᴴ = V * Vᴴ ∧ (W * Wᴴ)ᴴ = W * Wᴴ ∧
      (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ ∧ (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ ∧
      (V * Vᴴ) * (W * Wᴴ) = 0 ∧ (W * Wᴴ) * (V * Vᴴ) = 0 := by
  have hPV_H : (V * Vᴴ)ᴴ = V * Vᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPW_H : (W * Wᴴ)ᴴ = W * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPV2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
  have hPW2 : (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
    calc (W * Wᴴ) * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Wᴴ := by rw [hW, Matrix.mul_one]
  have hPW_eq : W * Wᴴ = 1 - V * Vᴴ := by
    rw [← hVW, add_sub_cancel_left]
  have hPVW : (V * Vᴴ) * (W * Wᴴ) = 0 := by
    rw [hPW_eq, Matrix.mul_sub, Matrix.mul_one, hPV2, sub_self]
  have hPWV : (W * Wᴴ) * (V * Vᴴ) = 0 := by
    rw [hPW_eq, Matrix.sub_mul, Matrix.one_mul, hPV2, sub_self]
  exact ⟨hPV_H, hPW_H, hPV2, hPW2, hPVW, hPWV⟩

theorem hodgeDualBlockSplit_identity
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1)
    {c₁ s₁ c₂ s₂ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    hodgeDualBlockC V W c₁ c₂ * (hodgeDualBlockC V W c₁ c₂)ᴴ +
      hodgeDualBlockT V W s₁ s₂ * (hodgeDualBlockT V W s₁ s₂)ᴴ = 1 := by
  obtain ⟨hPV_H, hPW_H, hPV2, hPW2, hPVW, hPWV⟩ := hodgeDual_ortho_projections hV hW hVW
  have hCH : (hodgeDualBlockC V W c₁ c₂)ᴴ = hodgeDualBlockC V W c₁ c₂ := by
    unfold hodgeDualBlockC
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hPV_H, hPW_H, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hTH : (hodgeDualBlockT V W s₁ s₂)ᴴ = hodgeDualBlockT V W s₁ s₂ := by
    unfold hodgeDualBlockT
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hPV_H, hPW_H, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [hCH, hTH]
  unfold hodgeDualBlockC hodgeDualBlockT
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hPV2, hPW2, hPVW, hPWV, smul_zero, add_zero, zero_add]
  have hc₁C : ((c₁ : ℂ) * (c₁ : ℂ) + (s₁ : ℂ) * (s₁ : ℂ)) = 1 := by
    exact_mod_cast (by nlinarith [h₁] : c₁ * c₁ + s₁ * s₁ = 1)
  have hc₂C : ((c₂ : ℂ) * (c₂ : ℂ) + (s₂ : ℂ) * (s₂ : ℂ)) = 1 := by
    exact_mod_cast (by nlinarith [h₂] : c₂ * c₂ + s₂ * s₂ = 1)
  calc
    ((c₁ : ℂ) * (c₁ : ℂ)) • (V * Vᴴ) + ((c₂ : ℂ) * (c₂ : ℂ)) • (W * Wᴴ) +
        (((s₁ : ℂ) * (s₁ : ℂ)) • (V * Vᴴ) + ((s₂ : ℂ) * (s₂ : ℂ)) • (W * Wᴴ))
        = ((c₁ : ℂ) * (c₁ : ℂ) + (s₁ : ℂ) * (s₁ : ℂ)) • (V * Vᴴ) +
            ((c₂ : ℂ) * (c₂ : ℂ) + (s₂ : ℂ) * (s₂ : ℂ)) • (W * Wᴴ) := by
          rw [add_smul, add_smul]; abel
    _ = V * Vᴴ + W * Wᴴ := by rw [hc₁C, hc₂C, one_smul, one_smul]
    _ = 1 := hVW

theorem hodgeDualBlockSplit_coupling {d : ℕ}
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1)
    (D F : Fin d → Matrix (Fin 4) (Fin 4) ℂ)
    {c₁ s₁ c₂ s₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (i : Fin d) :
    hodgeDualBlockN V W D F c₁ s₁ c₂ s₂ i * (hodgeDualBlockC V W c₁ c₂)ᴴ +
      hodgeDualBlockT V W s₁ s₂ * (hodgeDualBlockM V W F s₁ s₂ i)ᴴ = D i := by
  obtain ⟨hPV_H, hPW_H, hPV2, hPW2, hPVW, hPWV⟩ := hodgeDual_ortho_projections hV hW hVW
  have hCH : (hodgeDualBlockC V W c₁ c₂)ᴴ = hodgeDualBlockC V W c₁ c₂ := by
    unfold hodgeDualBlockC
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hPV_H, hPW_H, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hInv :
      (((c₁⁻¹ : ℝ) : ℂ) • (V * Vᴴ) + ((c₂⁻¹ : ℝ) : ℂ) • (W * Wᴴ)) *
        hodgeDualBlockC V W c₁ c₂ = 1 := by
    unfold hodgeDualBlockC
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPV2, hPW2, hPVW, hPWV, smul_zero, add_zero, zero_add]
    have h1 : (c₁ : ℂ) * ((c₁⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hc₁
    have h2 : (c₂ : ℂ) * ((c₂⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hc₂
    rw [h1, h2, one_smul, one_smul, hVW]
  rw [hCH]
  unfold hodgeDualBlockN
  rw [Matrix.mul_assoc, hInv, Matrix.mul_one, sub_add_cancel]

theorem isDecomposableMap_choiIdentityLift_of_hodgeDualBlockSplit {d : ℕ}
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (D F : Fin d → Matrix (Fin 4) (Fin 4) ℂ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1)
    {c₁ s₁ c₂ s₂ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hdec : IsDecomposableMap (anisotropicFactorPeeledMap κ D
      (hodgeDualBlockN V W D F c₁ s₁ c₂ s₂) (hodgeDualBlockM V W F s₁ s₂))) :
    IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix _ _ ℂ) D) :=
  (isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ D).mpr
    ⟨hodgeDualBlockC V W c₁ c₂, hodgeDualBlockT V W s₁ s₂,
     hodgeDualBlockN V W D F c₁ s₁ c₂ s₂, hodgeDualBlockM V W F s₁ s₂,
     hodgeDualBlockSplit_identity hV hW hVW h₁ h₂,
     hodgeDualBlockSplit_coupling hV hW hVW D F hc₁ hc₂, hdec⟩

/-- **Singular Orthogonal Boundary Split (`C = V * Vᴴ`, `T = W * Wᴴ`) & Complete Positivity Under
`Vᴴ * D_i * W = 0`**:
when `D_i` leaves `Im W` invariant (`∀ i, Vᴴ * D_i * W = 0`), the singular orthogonal split
`C = V * Vᴴ`, `T = W * Wᴴ` (`C * Cᴴ + T * Tᴴ = 1`, neither `C` nor `T` invertible!) solves
`N_i * Cᴴ + T * M_iᴴ = D_i` *exactly* via `N_i = D_i * (V * Vᴴ)` and
`M_i = (W * Wᴴ) * D_iᴴ * (W * Wᴴ)`, AND `grassmannSchurMatrix κ D V` collapses identically to
`choiMatrix (codomainCongruenceMap Vᴴ κ)` (forcing `Vᴴ * κ(·) * V` to be completely positive
whenever `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is `2`-positive). -/
theorem hodgeDualSingularSplit_coupling_and_cp_of_crossBlock_zero {d : ℕ}
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hκ : IsKPositive 1 κ)
    (D : Fin d → Matrix (Fin 4) (Fin 4) ℂ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1)
    (hcross : ∀ i : Fin d, Vᴴ * D i * W = 0) :
    let C := V * Vᴴ
    let T := W * Wᴴ
    let N : Fin d → Matrix (Fin 4) (Fin 4) ℂ := fun i => D i * (V * Vᴴ)
    let M : Fin d → Matrix (Fin 4) (Fin 4) ℂ := fun i => (W * Wᴴ) * (D i)ᴴ * (W * Wᴴ)
    C * Cᴴ + T * Tᴴ = 1 ∧
      (∀ i : Fin d, N i * Cᴴ + T * (M i)ᴴ = D i) ∧
      grassmannSchurMatrix κ D V = choiMatrix (codomainCongruenceMap Vᴴ κ) ∧
      (IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix _ _ ℂ) D) →
        IsCompletelyPositive (codomainCongruenceMap Vᴴ κ)) := by
  obtain ⟨hPV_H, hPW_H, hPV2, hPW2, _, _⟩ := hodgeDual_ortho_projections hV hW hVW
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPV_H, hPW_H, hPV2, hPW2, hVW]
  · intro i
    rw [hPV_H]
    have hMH : ((W * Wᴴ) * (D i)ᴴ * (W * Wᴴ))ᴴ = (W * Wᴴ) * D i * (W * Wᴴ) := by
      rw [Matrix.conjTranspose_mul ((W * Wᴴ) * (D i)ᴴ) (W * Wᴴ),
        Matrix.conjTranspose_mul (W * Wᴴ) (D i)ᴴ, hPW_H,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hMH]
    have h1 : (D i * (V * Vᴴ)) * (V * Vᴴ) = D i * (V * Vᴴ) := by
      rw [Matrix.mul_assoc, hPV2]
    have h2 : (W * Wᴴ) * ((W * Wᴴ) * D i * (W * Wᴴ)) = (W * Wᴴ) * D i * (W * Wᴴ) := by
      calc (W * Wᴴ) * ((W * Wᴴ) * D i * (W * Wᴴ))
          = ((W * Wᴴ) * (W * Wᴴ)) * D i * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = (W * Wᴴ) * D i * (W * Wᴴ) := by rw [hPW2]
    have hPV_DW : (V * Vᴴ) * D i * (W * Wᴴ) = 0 := by
      calc (V * Vᴴ) * D i * (W * Wᴴ)
          = V * (Vᴴ * D i * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hcross i, Matrix.mul_zero, Matrix.zero_mul]
    rw [h1, h2]
    calc
      D i * (V * Vᴴ) + (W * Wᴴ) * D i * (W * Wᴴ)
          = D i * (V * Vᴴ) + ((V * Vᴴ) * D i * (W * Wᴴ) + (W * Wᴴ) * D i * (W * Wᴴ)) := by
            rw [hPV_DW, zero_add]
      _ = D i * (V * Vᴴ) + ((V * Vᴴ + W * Wᴴ) * D i) * (W * Wᴴ) := by
            rw [Matrix.add_mul, Matrix.add_mul]
      _ = D i * (V * Vᴴ) + D i * (W * Wᴴ) := by
            rw [hVW, Matrix.one_mul]
      _ = D i := by rw [← Matrix.mul_add, hVW, Matrix.mul_one]
  · rw [grassmannSchurMatrix_eq_of_complement κ D hVW]
    ext p q
    simp only [Matrix.of_apply, choiMatrix_apply, codomainCongruenceMap_apply,
      Matrix.conjTranspose_conjTranspose]
    have hVDW_p : Vᴴ * (D p.1 * W) = 0 := by rw [← Matrix.mul_assoc]; exact hcross p.1
    have hzero : Vᴴ * ((D p.1 * W) * (D q.1 * W)ᴴ) * V = 0 := by
      calc Vᴴ * ((D p.1 * W) * (D q.1 * W)ᴴ) * V
          = (Vᴴ * (D p.1 * W)) * (D q.1 * W)ᴴ * V := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hVDW_p, Matrix.zero_mul, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, hzero, add_zero]
  · intro hΦ2
    obtain ⟨hSV, _, _, _⟩ := grassmannDualPair_posSemidef hκ D hΦ2 hV hW hVW
    rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
    have hEq : grassmannSchurMatrix κ D V = choiMatrix (codomainCongruenceMap Vᴴ κ) := by
      rw [grassmannSchurMatrix_eq_of_complement κ D hVW]
      ext p q
      simp only [Matrix.of_apply, choiMatrix_apply, codomainCongruenceMap_apply,
        Matrix.conjTranspose_conjTranspose]
      have hVDW_p : Vᴴ * (D p.1 * W) = 0 := by rw [← Matrix.mul_assoc]; exact hcross p.1
      have hzero : Vᴴ * ((D p.1 * W) * (D q.1 * W)ᴴ) * V = 0 := by
        calc Vᴴ * ((D p.1 * W) * (D q.1 * W)ᴴ) * V
            = (Vᴴ * (D p.1 * W)) * (D q.1 * W)ᴴ * V := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hVDW_p, Matrix.zero_mul, Matrix.zero_mul]
      rw [Matrix.mul_add, Matrix.add_mul, hzero, add_zero]
    rwa [← hEq]

/-! ### Section 3: Unconditional single-product-kernel separability (`2 ⊗ 4`) & `InSchmidtCone 2` (`3 ⊗ 4`) and `4 ⊗ 4` hyperplane slice transfer -/

private theorem twoBySucc_ppt_product_kernel_compress_sep {d : ℕ}
    {σ : Matrix (Fin 2 × Fin (d + 1)) (Fin 2 × Fin (d + 1)) ℂ} (hσ : IsPPT σ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {w' : Fin (d + 1) → ℂ} (hw' : w' ≠ 0)
    (hk : σ.mulVec (vecTensor u w') = 0) :
    ∃ L₀ : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ,
      IsPPT L₀ ∧ (IsSeparable L₀ → IsSeparable σ) := by
  obtain ⟨D, hDSep, hKPPT, hKker⟩ := twoByN_ppt_product_kernel_peel hσ hu w' hk
  let K : Matrix (Fin 2 × Fin (d + 1)) (Fin 2 × Fin (d + 1)) ℂ := σ - D
  have hKD : K + D = σ := by dsimp [K]; abel
  obtain ⟨U, _, _, hUR, _, hU_last, _⟩ := exists_unitary_mulVec_single_last hw'
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let E : Matrix (Fin (d + 1)) (Fin d) ℂ := embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))
  let L : Matrix (Fin 2 × Fin (d + 1)) (Fin 2 × Fin (d + 1)) ℂ := localCongruence I₂ Uᴴ K
  have hLPPT : IsPPT L := isPPT_localCongruence I₂ Uᴴ hKPPT
  let L₀ : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := localCongruence I₂ Eᴴ L
  have hL₀PPT : IsPPT L₀ := isPPT_localCongruence I₂ Eᴴ hLPPT
  have hL_last : ∀ x : Fin 2 → ℂ,
      L.mulVec (vecTensor x (Pi.single (Fin.last d) 1)) = 0 := by
    intro x
    dsimp [L, localCongruence]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kroneckerMap_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hU_last, vecTensor_smul_right,
      Matrix.mulVec_smul, hKker x, smul_zero, Matrix.mulVec_zero]
  obtain ⟨t, φ, hL_sum⟩ := (posSemidef_iff_exists_sum_pureProj L).mp hLPPT.1
  have hφ_last : ∀ (a : Fin t) (i : Fin 2), φ a (i, Fin.last d) = 0 := by
    intro a i
    let e_il : Fin 2 × Fin (d + 1) → ℂ := vecTensor (Pi.single i 1) (Pi.single (Fin.last d) 1)
    have hquad0 : star e_il ⬝ᵥ L.mulVec e_il = 0 := by
      rw [hL_last (Pi.single i 1), dotProduct_zero]
    rw [hL_sum, Matrix.sum_mulVec, dotProduct_sum] at hquad0
    have hsum_real : (∑ b : Fin t, Complex.normSq (star (φ b) ⬝ᵥ e_il)) = 0 := by
      have h1 : (∑ b : Fin t, star e_il ⬝ᵥ (pureProj (φ b)).mulVec e_il) =
          ∑ b : Fin t, ((Complex.normSq (star (φ b) ⬝ᵥ e_il) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_dotProduct_pureProj_mulVec, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hquad0] at h1
      exact_mod_cast h1.symm
    have ha0 : Complex.normSq (star (φ a) ⬝ᵥ e_il) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hsum_real a
        (Finset.mem_univ a)
    have hdot : star (φ a) ⬝ᵥ e_il = star (φ a (i, Fin.last d)) := by
      unfold dotProduct
      rw [Finset.sum_eq_single (i, Fin.last d)]
      · simp [e_il, vecTensor_apply]
      · rintro ⟨i', j'⟩ _ hne
        simp only [e_il, vecTensor_apply, Pi.single_apply, Pi.star_apply]
        by_cases hi' : i' = i
        · subst hi'
          have hj' : j' ≠ Fin.last d := fun h => hne (by subst h; rfl)
          simp [hj']
        · simp [hi']
      · intro h; exact absurd (Finset.mem_univ (i, Fin.last d)) h
    have hst0 := Complex.normSq_eq_zero.mp ha0
    rw [hdot] at hst0
    exact star_eq_zero.mp hst0
  let φ₀ : Fin t → Fin 2 × Fin d → ℂ := fun a p => φ a (p.1, p.2.castSucc)
  have hKE_φ₀ : ∀ a : Fin t, (kroneckerMap I₂ E).mulVec (φ₀ a) = φ a := by
    intro a
    ext ⟨i, b⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [hφ_last a i]
      refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
      simp [kroneckerMap_apply, E, embedMatrix, Fin.castSucc_ne_last j']
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [kroneckerMap_apply, I₂, E, embedMatrix, φ₀]
        · intro j' _ hj'
          have hne : j'.castSucc ≠ j.castSucc := fun h => hj' (Fin.castSucc_inj.mp h)
          simp [kroneckerMap_apply, E, embedMatrix, hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        have hne : i ≠ i' := Ne.symm hi'
        simp [kroneckerMap_apply, I₂, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hK_E_L : kroneckerMap I₂ Eᴴ * kroneckerMap I₂ E = 1 := by
    rw [kroneckerMap_mul, Matrix.one_mul, conjTranspose_embedMatrix_mul_self]
    exact kroneckerMap_one
  have hL₀_sum : ∑ a : Fin t, pureProj (φ₀ a) = L₀ := by
    dsimp [L₀, localCongruence]
    rw [hL_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pureProj_mul_conjTranspose, ← hKE_φ₀ a, Matrix.mulVec_mulVec, hK_E_L,
      Matrix.one_mulVec]
  have hL_from_L₀ : localCongruence I₂ E L₀ = L := by
    dsimp [localCongruence]
    rw [← hL₀_sum, Matrix.mul_sum, Matrix.sum_mul]
    calc
      (∑ a : Fin t, kroneckerMap I₂ E * pureProj (φ₀ a) * (kroneckerMap I₂ E)ᴴ)
          = ∑ a : Fin t, pureProj (φ a) := by
            refine Finset.sum_congr rfl fun a _ => by
              rw [mul_pureProj_mul_conjTranspose, hKE_φ₀ a]
      _ = L := hL_sum.symm
  refine ⟨L₀, hL₀PPT, fun hSep₀ => ?_⟩
  have hLSep : IsSeparable L := by
    rw [← hL_from_L₀]
    exact inSchmidtCone_localCongruence I₂ E hSep₀
  have hKSep : IsSeparable K := by
    have hback : localCongruence I₂ U L = K := by
      dsimp [L, localCongruence]
      have h1 : kroneckerMap I₂ U * kroneckerMap I₂ Uᴴ = 1 := by
        rw [kroneckerMap_mul, Matrix.mul_one, hUR]; exact kroneckerMap_one
      have h2 : (kroneckerMap I₂ Uᴴ)ᴴ * (kroneckerMap I₂ U)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
      calc kroneckerMap I₂ U * (kroneckerMap I₂ Uᴴ * K * (kroneckerMap I₂ Uᴴ)ᴴ) *
              (kroneckerMap I₂ U)ᴴ
          = (kroneckerMap I₂ U * kroneckerMap I₂ Uᴴ) * K *
              ((kroneckerMap I₂ Uᴴ)ᴴ * (kroneckerMap I₂ U)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = K := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [← hback]
    exact inSchmidtCone_localCongruence I₂ U hLSep
  rw [← hKD]
  exact inSchmidtCone_add hKSep hDSep

/-- **Unconditional Single-Product-Kernel Qubit–Ququart (`2 ⊗ 4`) PPT Separability**:
every `2 ⊗ 4` `IsPPT` operator `ρ` admitting *even a single* nonzero product vector `u ⊗ w`
(`u ≠ 0`, `w ≠ 0`) in `ker ρ` or `ker ρ^{T_B}` is unconditionally separable (`IsSeparable ρ`). -/
theorem isSeparable_twoByFour_of_product_kernel
    {ρ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    IsSeparable ρ := by
  have hdirect : ∀ {σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ},
      IsPPT σ → ∀ {w' : Fin 4 → ℂ}, w' ≠ 0 →
      σ.mulVec (vecTensor u w') = 0 → IsSeparable σ := by
    intro σ hσ w' hw' hk
    obtain ⟨L₀, hL₀PPT, hback⟩ := twoBySucc_ppt_product_kernel_compress_sep (d := 3) hσ hu hw' hk
    exact hback (isSeparable_of_isPPT_twoByThree hL₀PPT)
  rcases hker with hk | hk_pt
  · exact hdirect hPPT hw hk
  · have hPT_PPT : IsPPT (partialTransposeB ρ) :=
      ⟨hPPT.2, by rw [partialTransposeB_partialTransposeB]; exact hPPT.1⟩
    exact (isSeparable_partialTransposeB_iff ρ).mp (hdirect hPT_PPT hw hk_pt)

/-- **Unconditional Single-Product-Kernel Qutrit–Ququart (`3 ⊗ 4`) `InSchmidtCone 2` Theorem**
(upgrading `inSchmidtCone_two_of_isPPT_fin3_fin4_of_four_orthog_product_kernels` from `4`
pairwise-orthogonal product vectors to a *single* arbitrary product vector in `ker ρ ∪ ker ρ^{T_B}`,
and covering every orthogonal or non-orthogonal `3 ⊗ 4` UPB state):
every `3 ⊗ 4` `IsPPT` operator `ρ` admitting a nonzero product vector `u ⊗ w` (`u ≠ 0`, `w ≠ 0`)
in `ker ρ` or `ker ρ^{T_B}` lies unconditionally in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 3 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 2 ρ := by
  have hdirect : ∀ {w' : Fin 4 → ℂ}, w' ≠ 0 →
      ρ.mulVec (vecTensor u w') = 0 → InSchmidtCone 2 ρ := by
    intro w' hw' hk
    obtain ⟨v, hv_ne, hvu⟩ := exists_orthog_single_fin3 u
    obtain ⟨_, ρ₂, hρ₂_PPT, hback, htrans⟩ := fin3_alice_slice_inSchmidtCone_two hPPT hv_ne
    obtain ⟨hu'_ne, hu'_ker⟩ := htrans u w' hvu hk
    exact hback (isSeparable_twoByFour_of_product_kernel hρ₂_PPT (hu'_ne hu) hw' (Or.inl hu'_ker))
  rcases hker with hk | hk_pt
  · exact hdirect hw hk
  · have hPT_PPT : IsPPT (partialTransposeB ρ) :=
      ⟨hPPT.2, by rw [partialTransposeB_partialTransposeB]; exact hPPT.1⟩
    have hk' : ρ.mulVec (vecTensor u (star w)) = 0 := by
      have h := partialTransposeB_mulVec_conj_product_zero hPT_PPT u w hk_pt
      rwa [partialTransposeB_partialTransposeB] at h
    exact hdirect (star_ne_zero.mpr hw) hk'

/-- **`4 ⊗ n` Hyperplane Alice-Slice Transfer Theorem (`IsSeparable ρ₃ → InSchmidtCone 2 ρ`)**:
for every `4 ⊗ n` `IsPPT` operator `ρ` (in particular `4 ⊗ 4` for `E35`) and every nonzero vector
`v : Fin 4 → ℂ`, projecting Alice onto the `3`-dimensional hyperplane `vᗮ ≅ ℂ³` yields an
isometric `3`-frame `W : Matrix (Fin 4) (Fin 3) ℂ` and a `3 ⊗ n` `IsPPT` operator `ρ₃` transferring
all orthogonal product kernel vectors `u ⊗ w ∈ ker ρ` (`star v ⬝ᵥ u = 0`) such that separability of
`ρ₃` immediately implies `InSchmidtCone 2 ρ`. -/
theorem fin4_alice_slice_of_separable_inSchmidtCone_two {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix (Fin 4 × n) (Fin 4 × n) ℂ} (hPPT : IsPPT ρ)
    {v : Fin 4 → ℂ} (hv : v ≠ 0) :
    ∃ (W : Matrix (Fin 4) (Fin 3) ℂ)
      (ρ₃ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ),
      Wᴴ * W = 1 ∧
      IsPPT ρ₃ ∧
      (IsSeparable ρ₃ → InSchmidtCone 2 ρ) ∧
      ∀ (u : Fin 4 → ℂ) (w : n → ℂ),
        star v ⬝ᵥ u = 0 →
        ρ.mulVec (vecTensor u w) = 0 →
        let u' : Fin 3 → ℂ := Wᴴ.mulVec u
        (u ≠ 0 → u' ≠ 0) ∧ ρ₃.mulVec (vecTensor u' w) = 0 := by
  obtain ⟨U_A, _, _, hUA_R, hUA_L, hUA_last, _⟩ :=
    exists_unitary_mulVec_single_last hv
  let E₃₄ : Matrix (Fin 4) (Fin 3) ℂ := embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
  let W : Matrix (Fin 4) (Fin 3) ℂ := U_A * E₃₄
  let P : Matrix (Fin 4) (Fin 4) ℂ := W * Wᴴ
  let q : Fin 4 → ℂ := U_A.mulVec (Pi.single (Fin.last 3) 1)
  have hW_iso : Wᴴ * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul]
    calc (E₃₄ᴴ * U_Aᴴ) * (U_A * E₃₄)
        = E₃₄ᴴ * (U_Aᴴ * U_A) * E₃₄ := by simp only [Matrix.mul_assoc]
      _ = E₃₄ᴴ * E₃₄ := by rw [hUA_L, Matrix.mul_one]
      _ = 1 := conjTranspose_embedMatrix_mul_self Fin.castSuccEmb
  have hE_compl : E₃₄ * E₃₄ᴴ + Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) = 1 := by
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp [E₃₄, embedMatrix, Fin.last]
  have h1_sub_P : (1 : Matrix (Fin 4) (Fin 4) ℂ) - P = pureProj q := by
    have hq_proj : U_A * Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) * U_Aᴴ = pureProj q := by
      have hsingle : Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) =
          pureProj (Pi.single (Fin.last 3) (1 : ℂ)) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pureProj_apply, Fin.last]
      rw [hsingle, mul_pureProj_mul_conjTranspose]
    have hsum : P + pureProj q = 1 := by
      dsimp [P, W]
      rw [Matrix.conjTranspose_mul, ← hq_proj]
      calc
        U_A * E₃₄ * (E₃₄ᴴ * U_Aᴴ) +
            U_A * Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) * U_Aᴴ
            = U_A * (E₃₄ * E₃₄ᴴ + Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ)) * U_Aᴴ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hE_compl, Matrix.mul_one, hUA_R]
    rw [← hsum, add_sub_cancel_left]
  let Iₙ : Matrix n n ℂ := 1
  let ρ₃ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ := localCongruence Wᴴ Iₙ ρ
  have hρ₃_PPT : IsPPT ρ₃ := isPPT_localCongruence Wᴴ Iₙ hPPT
  refine ⟨W, ρ₃, hW_iso, hρ₃_PPT, ?_, ?_⟩
  · intro hSep₃
    have hproj_eq : localCongruence P Iₙ ρ = localCongruence W Iₙ ρ₃ := by
      dsimp [ρ₃, P, localCongruence]
      have hK1 : kroneckerMap W Iₙ * kroneckerMap Wᴴ Iₙ = kroneckerMap (W * Wᴴ) Iₙ := by
        rw [kroneckerMap_mul, Matrix.mul_one]
      have hK2 : (kroneckerMap Wᴴ Iₙ)ᴴ * (kroneckerMap W Iₙ)ᴴ = (kroneckerMap (W * Wᴴ) Iₙ)ᴴ := by
        rw [← Matrix.conjTranspose_mul, hK1]
      calc
        kroneckerMap (W * Wᴴ) Iₙ * ρ * (kroneckerMap (W * Wᴴ) Iₙ)ᴴ
            = (kroneckerMap W Iₙ * kroneckerMap Wᴴ Iₙ) * ρ *
                ((kroneckerMap Wᴴ Iₙ)ᴴ * (kroneckerMap W Iₙ)ᴴ) := by rw [hK1, hK2]
        _ = kroneckerMap W Iₙ * (kroneckerMap Wᴴ Iₙ * ρ * (kroneckerMap Wᴴ Iₙ)ᴴ) *
              (kroneckerMap W Iₙ)ᴴ := by simp only [Matrix.mul_assoc]
    have hproj_cone : InSchmidtCone 1 (localCongruence P Iₙ ρ) := by
      rw [hproj_eq]
      exact inSchmidtCone_localCongruence W Iₙ hSep₃
    have hrank1 : HasOperatorRankAtMost 1 ((1 : Matrix (Fin 4) (Fin 4) ℂ) - P) := by
      rw [h1_sub_P]
      exact hasOperatorRankAtMost_pureProj q
    exact inSchmidtCone_of_localProjectionA hPPT.1 hrank1 hproj_cone
  · intro u w horth_u hker_u
    let u' : Fin 3 → ℂ := Wᴴ.mulVec u
    have hqu : star q ⬝ᵥ u = 0 := by
      change star (U_A.mulVec (Pi.single (Fin.last 3) 1)) ⬝ᵥ u = 0
      rw [hUA_last, star_smul, smul_dotProduct, horth_u, smul_zero]
    have hWu' : W.mulVec u' = u := by
      have h1 : (1 - P).mulVec u = 0 := by
        rw [h1_sub_P, pureProj_mulVec, hqu, zero_smul]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      have hPu : P.mulVec u = u := (sub_eq_zero.mp h1).symm
      dsimp [u', P] at hPu ⊢
      rwa [Matrix.mulVec_mulVec]
    refine ⟨?_, ?_⟩
    · intro hu_ne hu'_zero
      apply hu_ne
      dsimp [u'] at hWu'
      rw [← hWu', hu'_zero, Matrix.mulVec_zero]
    · change (localCongruence Wᴴ Iₙ ρ).mulVec (vecTensor u' w) = 0
      dsimp [Iₙ, localCongruence]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kroneckerMap_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hWu', hker_u, Matrix.mulVec_zero]

/-! ### Section 4: Unconditional Choi-swapped `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` (`I_3` rank-`1` `St(2, 3)` perturbation) equivalence for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`) -/

/-- **Unconditional Single-Singular-Output Decomposability on `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`**:
every `2`-positive linear map `Ψ : M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` mapping *even a single* nonzero rank-`1`
projection `pureProj v` (`v ≠ 0`) to operator rank at most `2` is unconditionally decomposable. -/
theorem isDecomposableMap_of_isTwoPositive_fin4_fin3_of_exists_rankAtMost_two
    {Ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (hΨ : IsKPositive 2 Ψ) {v : Fin 4 → ℂ} (hv : v ≠ 0)
    (hrank : HasOperatorRankAtMost 2 (Ψ (pureProj v))) :
    IsDecomposableMap Ψ := by
  obtain ⟨U, Ψ_CP, κ, _, _, hΨ_CP, hκ_2, hΨ_eq, _⟩ :=
    unitary_peelOff_fin_succ (d := 3) (le_refl 2) hΨ hv hrank
  have hκ_dec : IsDecomposableMap κ := isDecomposableMap_of_isTwoPositive_fin3_fin3 hκ_2
  rw [hΨ_eq]
  exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hΨ_CP)
    (isDecomposableMap_congruenceMap Uᴴ
      ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb κ).mpr hκ_dec))

/-- **Unconditional Dual-Bob-Rank-`≤ 2` Decomposability on `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` (`3 ⊗ 4`)**:
for every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)`, if there exists *even one* nonzero
Bob vector `w : Fin 4 → ℂ` (`w ≠ 0`) such that `swapChoiMap Φ (pureProj w) ∈ M_3(ℂ)` has operator
rank at most `2`, then `Φ` is unconditionally decomposable. -/
theorem isDecomposableMap_of_isTwoPositive_fin3_fin4_of_exists_swap_rankAtMost_two
    {Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hΦ : IsKPositive 2 Φ) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hrank : HasOperatorRankAtMost 2 (swapChoiMap Φ (pureProj w))) :
    IsDecomposableMap Φ :=
  (isDecomposableMap_swapChoiMap_iff Φ).mp
    (isDecomposableMap_of_isTwoPositive_fin4_fin3_of_exists_rankAtMost_two
      ((isKPositive_swapChoiMap_iff 2 Φ).mpr hΦ) hw hrank)

private theorem exists_invertible_conj_fin3_eq_one
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef)
    (hnot2 : ¬ HasOperatorRankAtMost 2 A) :
    ∃ G G_inv : Matrix (Fin 3) (Fin 3) ℂ,
      G * G_inv = 1 ∧ G_inv * G = 1 ∧ G * A * Gᴴ = 1 := by
  classical
  obtain ⟨G, G_inv, hGR, hGL, hGA⟩ := exists_invertible_conj_eq_canonicalProj hA
  let r : ℕ := (Finset.univ.filter (fun b : Fin 3 => hA.1.eigenvalues b ≠ 0)).card
  have hr_le3 : r ≤ 3 := by
    have h := Finset.card_le_univ (Finset.univ.filter (fun b : Fin 3 => hA.1.eigenvalues b ≠ 0))
    simpa [r] using h
  have hr_not_le2 : ¬ r ≤ 2 := fun hle2 =>
    hnot2 (hasOperatorRankAtMost_of_posSemidef_card_pos_eigenvalues_le hA hle2)
  have hr3 : r = 3 := by omega
  refine ⟨G, G_inv, hGR, hGL, ?_⟩
  calc G * A * Gᴴ = canonicalProj 3 r := hGA
    _ = canonicalProj 3 3 := by rw [hr3]
    _ = 1 := canonicalProj_self_eq_one 3

/-- **Unconditional Choi-Swapped `I_3` Rank-`1` `St(2, 3)` Perturbation & Anisotropic Factor-Split
Equivalence for Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
unlike the forward `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` formulation (where `I_4 - V * Vᴴ` has rank `2` on
`St(2, 4)`), applying `swapChoiMap` into `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` eliminates all singular outputs in
one step via `isDecomposableMap_of_isTwoPositive_fin4_fin3_of_exists_rankAtMost_two` and proves that
`QutritQuquartPPTSchmidtNumberThree` holds **if and only if** there exist an **indecomposable
`1`-positive two-qutrit map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`** and coupling blocks `D' : Fin 3 → M_3(ℂ)`
such that:
1. `(grassmannSchurMatrix κ' D' V).PosSemidef` holds for every isometric `2`-frame
   `V : Matrix (Fin 3) (Fin 2) ℂ` (`Vᴴ * V = 1`) — so for every unit normal `w : Fin 3 → ℂ` with
   `V * Vᴴ + pureProj w = 1`, `grassmannSchurMatrix κ' D' V` is a **rank-`≤ 1`** positive
   perturbation `Vᴴ * (κ'(E_{i,j}) + pureProj_cross (D'_i w) (D'_j w)) * V` of the `6 × 6`
   compressed Choi matrix of `κ'`;
2. every nonzero vector `v : Fin 4 → ℂ` maps under
   `trivialLift Fin.castSuccEmb κ' + choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D'` to **strictly
   full rank `3`** (`¬ HasOperatorRankAtMost 2`); and
3. every `3 × 3` pseudoinverse-free anisotropic factor splitting `C * Cᴴ + T * Tᴴ = 1`,
   `N_i * Cᴴ + T * M_iᴴ = D'_i` leaves `anisotropicFactorPeeledMap κ' D' N M` indecomposable on
   `M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift :
    (∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ) ↔
      ∃ (κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
        (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
        IsKPositive 1 κ' ∧ ¬ IsDecomposableMap κ' ∧
          (∀ V : Matrix (Fin 3) (Fin 2) ℂ, Vᴴ * V = 1 →
            (grassmannSchurMatrix κ' D' V).PosSemidef) ∧
          (∀ v : Fin 4 → ℂ, v ≠ 0 →
            ¬ HasOperatorRankAtMost 2
              ((trivialLift Fin.castSuccEmb κ' +
                choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') (pureProj v))) ∧
          (∀ (C T : Matrix (Fin 3) (Fin 3) ℂ)
            (N M : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
            C * Cᴴ + T * Tᴴ = 1 →
            (∀ i : Fin 3, N i * Cᴴ + T * (M i)ᴴ = D' i) →
            ¬ IsDecomposableMap (anisotropicFactorPeeledMap κ' D' N M)) := by
  classical
  have hbase :
      (∃ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
        IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ) ↔
      ∃ Ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
        IsKPositive 2 Ψ ∧ ¬ IsDecomposableMap Ψ := by
    constructor
    · rintro ⟨Φ, h2, hnd⟩
      exact ⟨swapChoiMap Φ, (isKPositive_swapChoiMap_iff 2 Φ).mpr h2,
        fun hdec => hnd ((isDecomposableMap_swapChoiMap_iff Φ).mp hdec)⟩
    · rintro ⟨Ψ, h2, hnd⟩
      exact ⟨swapChoiMap Ψ, (isKPositive_swapChoiMap_iff 2 Ψ).mpr h2,
        fun hdec => hnd ((isDecomposableMap_swapChoiMap_iff Ψ).mp hdec)⟩
  rw [hbase]
  constructor
  · rintro ⟨Ψ₀, hΨ₀_2, hΨ₀_nd⟩
    have hgt2₀ : ∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Ψ₀ (pureProj v)) :=
      fun v hv hle2 =>
        hΨ₀_nd (isDecomposableMap_of_isTwoPositive_fin4_fin3_of_exists_rankAtMost_two hΨ₀_2 hv hle2)
    let eLast : Fin 4 → ℂ := Pi.single (Fin.last 3) (1 : ℂ)
    have heLast_ne : eLast ≠ 0 := by
      intro h
      have h0 : eLast (Fin.last 3) = 0 := congrFun h (Fin.last 3)
      simp [eLast] at h0
    have h1pos : IsKPositive 1 Ψ₀ := isKPositive_anti (by decide : 1 ≤ 2) hΨ₀_2
    have hA₀_psd : (Ψ₀ (pureProj eLast)).PosSemidef :=
      apply_pureProj_posSemidef_of_isKPositive (le_refl 1) h1pos eLast
    obtain ⟨G, G_inv, _, hGL, hGA₁⟩ :=
      exists_invertible_conj_fin3_eq_one hA₀_psd (hgt2₀ eLast heLast_ne)
    let Ψ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      codomainCongruenceMap G Ψ₀
    have hΨ_2 : IsKPositive 2 Ψ := isKPositive_codomainCongruenceMap G hΨ₀_2
    have hΨ_nd : ¬ IsDecomposableMap Ψ := by
      dsimp [Ψ]
      rw [isDecomposableMap_codomainCongruenceMap_iff_of_mul_eq_one hGL]
      exact hΨ₀_nd
    have hΨ_gt2 : ∀ v : Fin 4 → ℂ, v ≠ 0 → ¬ HasOperatorRankAtMost 2 (Ψ (pureProj v)) := by
      intro v hv hle2
      change HasOperatorRankAtMost 2 (G * Ψ₀ (pureProj v) * Gᴴ) at hle2
      rw [hasOperatorRankAtMost_conj_iff_of_mul_eq_one hGL] at hle2
      exact hgt2₀ v hv hle2
    have hsingle_eq : Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) = pureProj eLast := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pureProj_apply, eLast, Fin.last]
    have hΨ_last : Ψ (Matrix.single (Fin.last 3) (Fin.last 3) 1) = 1 := by
      change G * Ψ₀ (Matrix.single (Fin.last 3) (Fin.last 3) 1) * Gᴴ = 1
      rw [hsingle_eq, hGA₁]
    have hcover : ∀ i : Fin 4, i ≠ Fin.last 3 →
        i ∈ Set.range (Fin.castSuccEmb : Fin 3 ↪ Fin 4) := by
      intro i hi
      refine ⟨⟨i.1, ?_⟩, Fin.ext rfl⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h => hi (Fin.ext h)
    obtain ⟨hCP, _, hκ1, hEq⟩ :=
      choi_peelOff_kPositive (le_refl 1) hΨ_2 (Fin.last 3) Fin.castSuccEmb hcover
    let κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      congruenceMap (embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4))
        (Ψ - choiPeelMap Ψ (Fin.last 3))
    let D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
      fun i => Ψ (Matrix.single i.castSucc (Fin.last 3) 1)
    obtain ⟨_, hPeelEq⟩ := choiPeelMap_last_eq_choiRankLift_of_isTwoPositive hΨ_2
    have hΨ_sum : trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D' = Ψ := by
      calc
        trivialLift Fin.castSuccEmb κ' + choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D'
            = choiRankLift (Ψ (Matrix.single (Fin.last 3) (Fin.last 3) 1)) D' +
                trivialLift Fin.castSuccEmb κ' := by
              rw [hΨ_last]
              exact add_comm _ _
        _ = choiPeelMap Ψ (Fin.last 3) + trivialLift Fin.castSuccEmb κ' := by rw [← hPeelEq]
        _ = Ψ := hEq.symm
    have hκ'_nd : ¬ IsDecomposableMap κ' := fun hdec =>
      hΨ_nd (by
        rw [hEq]
        exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hCP)
          ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb κ').mpr hdec))
    have hLift2 : IsKPositive 2
        (trivialLift Fin.castSuccEmb κ' + choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
      rwa [hΨ_sum]
    have hLift_nd : ¬ IsDecomposableMap
        (trivialLift Fin.castSuccEmb κ' + choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
      rwa [hΨ_sum]
    refine ⟨κ', D', hκ1, hκ'_nd,
      (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D').mp hLift2,
      fun v hv => by rw [hΨ_sum]; exact hΨ_gt2 v hv,
      fun C T N M hCT hNM hdec => hLift_nd
        ((isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ' D').mpr
          ⟨C, T, N, M, hCT, hNM, hdec⟩)⟩
  · rintro ⟨κ', D', hκ1, _, hGS, _, hno_split⟩
    refine ⟨trivialLift Fin.castSuccEmb κ' + choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D',
      (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef hκ1 D').mpr hGS,
      fun hdec => ?_⟩
    rcases (isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit κ' D').mp hdec with
      ⟨C, T, N, M, hCT, hNM, hpeel_dec⟩
    exact hno_split C T N M hCT hNM hpeel_dec

/-! ### Section 5: Quantitative negative-expectation Schur-complement lower bounds and linear-kernel inertia obstructions -/

private theorem star_dotProduct_conjTranspose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (x : β → ℂ) (y : α → ℂ) :
    star x ⬝ᵥ Mᴴ.mulVec y = star (M.mulVec x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Exact quadratic-form decomposition of `grassmannSchurMatrix κ D V` (`Vᴴ * V = 1`):
for any coordinate family `ξ : Fin d → Fin 2 → ℂ` with lifted vector
`ψ (i, b) = (V.mulVec (ξ i)) b`, the `grassmannSchurMatrix` expectation equals the Choi expectation
`⟨ψ, C_κ ψ⟩` plus the squared norm of `(1 - V * Vᴴ) *ᵥ ∑ i, (D i)ᴴ *ᵥ (V *ᵥ ξ i)`. -/
theorem grassmannSchurMatrix_quadForm_eq_choi_add_complement_normSq {d : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ)
    {V : Matrix n (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    (ξ : Fin d → Fin 2 → ℂ) :
    let ξFlat : Fin d × Fin 2 → ℂ := fun p => ξ p.1 p.2
    let ψ : Fin d × n → ℂ := fun p => (V.mulVec (ξ p.1)) p.2
    let η : n → ℂ :=
      ((1 : Matrix n n ℂ) - V * Vᴴ).mulVec (∑ i : Fin d, (D i)ᴴ.mulVec (V.mulVec (ξ i)))
    (star ξFlat ⬝ᵥ (grassmannSchurMatrix κ D V).mulVec ξFlat).re =
      (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re + ∑ b : n, Complex.normSq (η b) := by
  let ξFlat : Fin d × Fin 2 → ℂ := fun p => ξ p.1 p.2
  let ψ : Fin d × n → ℂ := fun p => (V.mulVec (ξ p.1)) p.2
  let Q : Matrix n n ℂ := (1 : Matrix n n ℂ) - V * Vᴴ
  let η : n → ℂ := Q.mulVec (∑ i : Fin d, (D i)ᴴ.mulVec (V.mulVec (ξ i)))
  change (star ξFlat ⬝ᵥ (grassmannSchurMatrix κ D V).mulVec ξFlat).re =
    (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re + ∑ b : n, Complex.normSq (η b)
  have hQ_herm : Qᴴ = Q := by
    dsimp [Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]
    have hPV2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
      calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPV2, sub_self,
      sub_zero]
  have hSplit :
      star ξFlat ⬝ᵥ (grassmannSchurMatrix κ D V).mulVec ξFlat =
        star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ + star η ⬝ᵥ η := by
    have hentry : ∀ i j : Fin d, ∀ a b : Fin 2,
        grassmannSchurMatrix κ D V (i, a) (j, b) =
          (Vᴴ * κ (Matrix.single i j 1) * V) a b +
            (Vᴴ * (D i * Q * (D j)ᴴ) * V) a b := by
      intro i j a b
      dsimp [grassmannSchurMatrix, Q]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    have hV_quad : ∀ (M : Matrix n n ℂ) (x y : Fin 2 → ℂ),
        (∑ a : Fin 2, star (x a) * ∑ b : Fin 2, (Vᴴ * M * V) a b * y b) =
          star (V.mulVec x) ⬝ᵥ M.mulVec (V.mulVec y) := by
      intro M x y
      have h1 : (∑ a : Fin 2, star (x a) * ∑ b : Fin 2, (Vᴴ * M * V) a b * y b) =
          star x ⬝ᵥ (Vᴴ * (M * V)).mulVec y := by
        rw [Matrix.mul_assoc]; rfl
      rw [h1, ← Matrix.mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : star ξFlat ⬝ᵥ (grassmannSchurMatrix κ D V).mulVec ξFlat =
        (∑ i : Fin d, ∑ j : Fin d,
          star (V.mulVec (ξ i)) ⬝ᵥ (κ (Matrix.single i j 1)).mulVec (V.mulVec (ξ j))) +
        (∑ i : Fin d, ∑ j : Fin d,
          star (V.mulVec (ξ i)) ⬝ᵥ
            (D i * Q * (D j)ᴴ).mulVec (V.mulVec (ξ j))) := by
      have hexp : star ξFlat ⬝ᵥ (grassmannSchurMatrix κ D V).mulVec ξFlat =
          ∑ i : Fin d, ∑ j : Fin d,
            ((∑ a : Fin 2, star (ξ i a) *
                ∑ b : Fin 2, (Vᴴ * κ (Matrix.single i j 1) * V) a b * ξ j b) +
             (∑ a : Fin 2, star (ξ i a) *
                ∑ b : Fin 2, (Vᴴ * (D i * Q * (D j)ᴴ) * V) a b * ξ j b)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, hentry, ξFlat, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hswap :
            (∑ a : Fin 2, star (ξ i a) *
              ∑ j : Fin d, ∑ b : Fin 2,
                ((Vᴴ * κ (Matrix.single i j 1) * V) a b +
                  (Vᴴ * (D i * Q * (D j)ᴴ) * V) a b) * ξ j b) =
            ∑ j : Fin d, ∑ a : Fin 2, star (ξ i a) *
              ∑ b : Fin 2,
                ((Vᴴ * κ (Matrix.single i j 1) * V) a b +
                  (Vᴴ * (D i * Q * (D j)ᴴ) * V) a b) * ξ j b := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine congrArg (star (ξ i a) * ·) (Finset.sum_congr rfl fun b _ => add_mul _ _ _)
      rw [hexp]
      simp only [Finset.sum_add_distrib, hV_quad]
    have hChoi :
        (∑ i : Fin d, ∑ j : Fin d,
          star (V.mulVec (ξ i)) ⬝ᵥ (κ (Matrix.single i j 1)).mulVec (V.mulVec (ξ j))) =
        star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, choiMatrix_apply, ψ,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    have hNorm :
        (∑ i : Fin d, ∑ j : Fin d,
          star (V.mulVec (ξ i)) ⬝ᵥ
            (D i * Q * (D j)ᴴ).mulVec (V.mulVec (ξ j))) =
        star η ⬝ᵥ η := by
      have hterm : ∀ i j : Fin d,
          star (V.mulVec (ξ i)) ⬝ᵥ (D i * Q * (D j)ᴴ).mulVec (V.mulVec (ξ j)) =
            star (Q.mulVec ((D i)ᴴ.mulVec (V.mulVec (ξ i)))) ⬝ᵥ
              (Q.mulVec ((D j)ᴴ.mulVec (V.mulVec (ξ j)))) := by
        intro i j
        have hM : D i * Q * (D j)ᴴ = (Q * (D i)ᴴ)ᴴ * (Q * (D j)ᴴ) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ_herm]
          symm
          calc (D i * Q) * (Q * (D j)ᴴ)
              = D i * (Q * Q) * (D j)ᴴ := by simp only [Matrix.mul_assoc]
            _ = D i * Q * (D j)ᴴ := by rw [hQ_idem]
        rw [hM, ← Matrix.mulVec_mulVec, star_dotProduct_conjTranspose_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hsum_eq :
          (∑ i : Fin d, ∑ j : Fin d,
            star (Q.mulVec ((D i)ᴴ.mulVec (V.mulVec (ξ i)))) ⬝ᵥ
              (Q.mulVec ((D j)ᴴ.mulVec (V.mulVec (ξ j))))) =
          star η ⬝ᵥ η := by
        dsimp [η]
        rw [Matrix.mulVec_sum, star_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dotProduct_sum]
      calc (∑ i : Fin d, ∑ j : Fin d,
              star (V.mulVec (ξ i)) ⬝ᵥ (D i * Q * (D j)ᴴ).mulVec (V.mulVec (ξ j)))
          = ∑ i : Fin d, ∑ j : Fin d,
              star (Q.mulVec ((D i)ᴴ.mulVec (V.mulVec (ξ i)))) ⬝ᵥ
                (Q.mulVec ((D j)ᴴ.mulVec (V.mulVec (ξ j)))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
        _ = star η ⬝ᵥ η := hsum_eq
    rw [h1, hChoi, hNorm]
  have hη_re : (star η ⬝ᵥ η).re = ∑ b : n, Complex.normSq (η b) := by
    have h1 : star η ⬝ᵥ η = ∑ b : n, ((Complex.normSq (η b) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h1]
    have hre : ∀ s : Finset n, (∑ b ∈ s, ((Complex.normSq (η b) : ℝ) : ℂ)).re =
        ∑ b ∈ s, Complex.normSq (η b) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Complex.add_re, ih]; simp
    exact hre Finset.univ
  rw [hSplit, Complex.add_re, hη_re]

/-- **Quantitative Negative-Expectation Schur-Complement Lower Bound**:
whenever `(grassmannSchurMatrix κ D V).PosSemidef` (`Vᴴ * V = 1`), every `Im V`-supported vector
`ψ (i, b) = (V.mulVec (ξ i)) b` satisfies
`-(star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re ≤ ‖(1 - V * Vᴴ) *ᵥ ∑ i, (D i)ᴴ *ᵥ (V *ᵥ ξ i)‖²`;
in particular, if `(star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re < 0`, then
`∑ i, (D i)ᴴ.mulVec (V.mulVec (ξ i))` cannot lie in `Im V` (and cannot vanish). -/
theorem grassmannSchur_complement_normSq_ge_neg_choi_re {d : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n]
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ}
    {D : Fin d → Matrix n n ℂ}
    {V : Matrix n (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    (hSV : (grassmannSchurMatrix κ D V).PosSemidef)
    (ξ : Fin d → Fin 2 → ℂ) :
    let ψ : Fin d × n → ℂ := fun p => (V.mulVec (ξ p.1)) p.2;
    let η : n → ℂ :=
      ((1 : Matrix n n ℂ) - V * Vᴴ).mulVec (∑ i : Fin d, (D i)ᴴ.mulVec (V.mulVec (ξ i)));
    -(star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re ≤ ∑ b : n, Complex.normSq (η b) := by
  let ξFlat : Fin d × Fin 2 → ℂ := fun p => ξ p.1 p.2
  have hnn : 0 ≤ (star ξFlat ⬝ᵥ (grassmannSchurMatrix κ D V).mulVec ξFlat).re :=
    (Complex.nonneg_iff.mp (hSV.dotProduct_mulVec_nonneg ξFlat)).1
  have hEq := grassmannSchurMatrix_quadForm_eq_choi_add_complement_normSq κ D hV ξ
  dsimp only at hEq ⊢
  linarith

private theorem exists_stiefel_fin4_fin2_spanning_one (v : Fin 4 → ℂ) :
    ∃ (V : Matrix (Fin 4) (Fin 2) ℂ) (c : Fin 2 → ℂ),
      Vᴴ * V = 1 ∧ V.mulVec c = v := by
  by_cases hv : v = 0
  · let E : Matrix (Fin 4) (Fin 2) ℂ := embedMatrix (Fin.castLEEmb (by decide : 2 ≤ 4))
    refine ⟨E, 0, conjTranspose_embedMatrix_mul_self _, ?_⟩
    rw [hv, Matrix.mulVec_zero]
  · obtain ⟨U, nw, hnw_pos, _, hUL, hU_last, _⟩ := exists_unitary_mulVec_single_last hv
    have hnw_ne : nw ≠ 0 := ne_of_gt hnw_pos
    let E : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of fun b a => if a = 0 then (if b = 2 then 1 else 0) else (if b = 3 then 1 else 0)
    have hE_iso : Eᴴ * E = 1 := by
      ext a₁ a₂
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases a₁ <;> fin_cases a₂ <;> simp [E, Matrix.conjTranspose_apply]
    let V : Matrix (Fin 4) (Fin 2) ℂ := U * E
    have hV_iso : Vᴴ * V = 1 := by
      dsimp [V]; rw [Matrix.conjTranspose_mul]
      calc (Eᴴ * Uᴴ) * (U * E) = Eᴴ * (Uᴴ * U) * E := by simp only [Matrix.mul_assoc]
        _ = Eᴴ * E := by rw [hUL, Matrix.mul_one]
        _ = 1 := hE_iso
    have hEe1 : E.mulVec ![0, (nw : ℂ)] = (nw : ℂ) • Pi.single (Fin.last 3) (1 : ℂ) := by
      ext b; fin_cases b <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.last]
    refine ⟨V, ![0, (nw : ℂ)], hV_iso, ?_⟩
    dsimp [V]
    rw [← Matrix.mulVec_mulVec, hEe1, Matrix.mulVec_smul, hU_last, smul_smul]
    have hmul1 : (nw : ℂ) * ((nw⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw_ne
    rw [hmul1, one_smul]

private theorem exists_stiefel_fin4_fin2_spanning_two (v₀ v₁ : Fin 4 → ℂ) :
    ∃ (V : Matrix (Fin 4) (Fin 2) ℂ) (ξ : Fin 2 → Fin 2 → ℂ),
      Vᴴ * V = 1 ∧ V.mulVec (ξ 0) = v₀ ∧ V.mulVec (ξ 1) = v₁ := by
  by_cases hv₀ : v₀ = 0
  · obtain ⟨V, c₁, hV, hc₁⟩ := exists_stiefel_fin4_fin2_spanning_one v₁
    refine ⟨V, fun i => if i = 0 then 0 else c₁, hV, ?_, ?_⟩
    · simp [hv₀]
    · simpa using hc₁
  · obtain ⟨U₁, nw₀, hnw₀_pos, hU₁R, hU₁L, hU₁_last, _⟩ := exists_unitary_mulVec_single_last hv₀
    have hnw₀_ne : nw₀ ≠ 0 := ne_of_gt hnw₀_pos
    have hv₀_eq : U₁.mulVec ((nw₀ : ℂ) • Pi.single (Fin.last 3) (1 : ℂ)) = v₀ := by
      rw [Matrix.mulVec_smul, hU₁_last, smul_smul]
      have h1 : (nw₀ : ℂ) * ((nw₀⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw₀_ne
      rw [h1, one_smul]
    let y : Fin 4 → ℂ := U₁ᴴ.mulVec v₁
    let yTop : Fin 3 → ℂ := fun j => y j.castSucc
    by_cases hyTop : yTop = 0
    · let E : Matrix (Fin 4) (Fin 2) ℂ :=
        Matrix.of fun b a => if a = 0 then (if b = 2 then 1 else 0) else (if b = 3 then 1 else 0)
      have hE_iso : Eᴴ * E = 1 := by
        ext a₁ a₂
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases a₁ <;> fin_cases a₂ <;> simp [E, Matrix.conjTranspose_apply]
      let V : Matrix (Fin 4) (Fin 2) ℂ := U₁ * E
      have hV_iso : Vᴴ * V = 1 := by
        dsimp [V]; rw [Matrix.conjTranspose_mul]
        calc (Eᴴ * U₁ᴴ) * (U₁ * E) = Eᴴ * (U₁ᴴ * U₁) * E := by simp only [Matrix.mul_assoc]
          _ = Eᴴ * E := by rw [hU₁L, Matrix.mul_one]
          _ = 1 := hE_iso
      have hy_eq : E.mulVec ![0, y (Fin.last 3)] = y := by
        ext b
        refine Fin.lastCases ?_ (fun j => ?_) b
        · simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.last]
        · have hj0 : y j.castSucc = 0 := congrFun hyTop j
          rw [hj0]
          fin_cases j <;> simp [E, Matrix.mulVec, dotProduct]
      have hE0 : E.mulVec ![0, (nw₀ : ℂ)] = (nw₀ : ℂ) • Pi.single (Fin.last 3) (1 : ℂ) := by
        ext b; fin_cases b <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.last]
      refine ⟨V, fun i => if i = 0 then ![0, (nw₀ : ℂ)] else ![0, y (Fin.last 3)], hV_iso, ?_, ?_⟩
      · change (U₁ * E).mulVec ![0, (nw₀ : ℂ)] = v₀
        rw [← Matrix.mulVec_mulVec, hE0, hv₀_eq]
      · change (U₁ * E).mulVec ![0, y (Fin.last 3)] = v₁
        rw [← Matrix.mulVec_mulVec, hy_eq]
        dsimp [y]; rw [Matrix.mulVec_mulVec, hU₁R, Matrix.one_mulVec]
    · obtain ⟨U₂, nw₁, hnw₁_pos, _, hU₂L, hU₂_last, _⟩ := exists_unitary_mulVec_single_last hyTop
      have hnw₁_ne : nw₁ ≠ 0 := ne_of_gt hnw₁_pos
      have hyTop_eq : U₂.mulVec ((nw₁ : ℂ) • Pi.single (Fin.last 2) (1 : ℂ)) = yTop := by
        rw [Matrix.mulVec_smul, hU₂_last, smul_smul]
        have h1 : (nw₁ : ℂ) * ((nw₁⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw₁_ne
        rw [h1, one_smul]
      let q₀ : Fin 4 → ℂ := fun b =>
        if h : b.1 < 3 then U₂ ⟨b.1, h⟩ (Fin.last 2) else 0
      let q₁ : Fin 4 → ℂ := Pi.single (Fin.last 3) (1 : ℂ)
      have hq₀₀ : star q₀ ⬝ᵥ q₀ = 1 := by
        have hcol : (U₂ᴴ * U₂) (Fin.last 2) (Fin.last 2) = 1 := by rw [hU₂L]; rfl
        rw [Matrix.mul_apply, Fin.sum_univ_three] at hcol
        simpa [q₀, dotProduct, Fin.sum_univ_four, Fin.last, Matrix.conjTranspose_apply] using hcol
      have hq₁₁ : star q₁ ⬝ᵥ q₁ = 1 := by
        simp [q₁, dotProduct, Fin.sum_univ_four, Fin.last]
      have hq₀₁ : star q₀ ⬝ᵥ q₁ = 0 := by
        simp [q₀, q₁, dotProduct, Fin.sum_univ_four, Fin.last]
      have hq₁₀ : star q₁ ⬝ᵥ q₀ = 0 := by
        simp [q₀, q₁, dotProduct, Fin.sum_univ_four, Fin.last]
      let E : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun b a => if a = 0 then q₀ b else q₁ b
      have hE_iso : Eᴴ * E = 1 := by
        ext a₁ a₂
        fin_cases a₁ <;> fin_cases a₂
        · simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hq₀₀
        · simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hq₀₁
        · simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hq₁₀
        · simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hq₁₁
      let V : Matrix (Fin 4) (Fin 2) ℂ := U₁ * E
      have hV_iso : Vᴴ * V = 1 := by
        dsimp [V]; rw [Matrix.conjTranspose_mul]
        calc (Eᴴ * U₁ᴴ) * (U₁ * E) = Eᴴ * (U₁ᴴ * U₁) * E := by simp only [Matrix.mul_assoc]
          _ = Eᴴ * E := by rw [hU₁L, Matrix.mul_one]
          _ = 1 := hE_iso
      have hE0 : E.mulVec ![0, (nw₀ : ℂ)] = (nw₀ : ℂ) • q₁ := by
        ext b
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, h10, ↓reduceIte, mul_zero, zero_add,
          Pi.smul_apply, smul_eq_mul]
        ring
      have hE1 : E.mulVec ![(nw₁ : ℂ), y (Fin.last 3)] = y := by
        ext b
        fin_cases b
        · have hj := congrFun hyTop_eq 0
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            Fin.last, yTop] at hj
          simp only [E, q₀, q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Fin.last, Pi.single_apply]
          norm_num at hj ⊢
          linear_combination hj
        · have hj := congrFun hyTop_eq 1
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            Fin.last, yTop] at hj
          simp only [E, q₀, q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Fin.last, Pi.single_apply]
          norm_num at hj ⊢
          linear_combination hj
        · have hj := congrFun hyTop_eq 2
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            Fin.last, yTop] at hj
          simp only [E, q₀, q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Fin.last, Pi.single_apply]
          norm_num at hj ⊢
          linear_combination hj
        · simp [E, q₀, q₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.last]
      refine ⟨V, fun i => if i = 0 then ![0, (nw₀ : ℂ)] else ![(nw₁ : ℂ), y (Fin.last 3)],
        hV_iso, ?_, ?_⟩
      · change (U₁ * E).mulVec ![0, (nw₀ : ℂ)] = v₀
        rw [← Matrix.mulVec_mulVec, hE0, hv₀_eq]
      · change (U₁ * E).mulVec ![(nw₁ : ℂ), y (Fin.last 3)] = v₁
        rw [← Matrix.mulVec_mulVec, hE1]
        dsimp [y]; rw [Matrix.mulVec_mulVec, hU₁R, Matrix.one_mulVec]

/-- **`3 ⊗ 4` Coupling-Kernel Nonnegativity Obstruction (`n_neg(C_κ) ≤ rank[D_0ᴴ | D_1ᴴ] ≤ 4`)**:
for any `I_4`-anchored `2`-positive Schur lift on `3 ⊗ 4` (`∀ V ∈ St(2, 4), S_V ⪰ 0`), the Choi
matrix `choiMatrix κ` is nonnegative (`0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re`) on the entire
linear kernel `{ψ ∈ ℂ² ⊗ ℂ⁴ | D_0ᴴ ψ_0 + D_1ᴴ ψ_1 = 0}` (a subspace of dimension `≥ 4` in `ℂ⁸`),
so no vector with `(star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re < 0` can ever annihilate `[D_0ᴴ | D_1ᴴ]`. -/
theorem choiMatrix_nonneg_on_coupling_adj_ker_fin2
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ}
    (hGS : ∀ V : Matrix (Fin 4) (Fin 2) ℂ, Vᴴ * V = 1 → (grassmannSchurMatrix κ D V).PosSemidef)
    (ψ : Fin 2 × Fin 4 → ℂ)
    (hker : (D 0)ᴴ.mulVec (fun b => ψ (0, b)) + (D 1)ᴴ.mulVec (fun b => ψ (1, b)) = 0) :
    0 ≤ (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).re := by
  obtain ⟨V, ξ, hV, hξ₀, hξ₁⟩ :=
    exists_stiefel_fin4_fin2_spanning_two (fun b => ψ (0, b)) (fun b => ψ (1, b))
  have hψ_eq : (fun p : Fin 2 × Fin 4 => (V.mulVec (ξ p.1)) p.2) = ψ := by
    ext ⟨i, b⟩
    fin_cases i
    · exact congrFun hξ₀ b
    · exact congrFun hξ₁ b
  have hsum_zero : ∑ i : Fin 2, (D i)ᴴ.mulVec (V.mulVec (ξ i)) = 0 := by
    rw [Fin.sum_univ_two, hξ₀, hξ₁]
    exact hker
  have hbound := grassmannSchur_complement_normSq_ge_neg_choi_re hV (hGS V hV) ξ
  dsimp only at hbound
  rw [hψ_eq, hsum_zero, Matrix.mulVec_zero] at hbound
  have hnorm0 : (∑ b : Fin 4, Complex.normSq ((0 : Fin 4 → ℂ) b)) = 0 := by simp
  rw [hnorm0] at hbound
  linarith

/-- **Swapped `3 ⊗ 4` (`I_3` on `St(2, 3)`) Rank-`1` Hyperplane Nonnegativity Theorem**:
in the Choi-swapped `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` `I_3` equivalence
(`exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift`), for *every*
isometric `2`-frame `V : Matrix (Fin 3) (Fin 2) ℂ` and unit normal `w : Fin 3 → ℂ`
(`V * Vᴴ + pureProj w = 1`), the `6 × 6` compressed Choi matrix `(I_3 ⊗ Vᴴ) C_{κ'} (I_3 ⊗ V)` is
nonnegative on the `5`-dimensional complex hyperplane
`{ξ : Fin 3 → Fin 2 → ℂ | ∑ i, star w ⬝ᵥ (D' i)ᴴ.mulVec (V.mulVec (ξ i)) = 0}` (forcing
`(I_3 ⊗ Vᴴ) C_{κ'} (I_3 ⊗ V)` to have at most one negative eigenvalue for every `V ∈ St(2, 3)`). -/
theorem swappedQutrit_compressedChoi_nonneg_on_rankOne_hyperplane
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    {V : Matrix (Fin 3) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {w : Fin 3 → ℂ} (hVw : V * Vᴴ + pureProj w = 1)
    (hSV : (grassmannSchurMatrix κ' D' V).PosSemidef)
    (ξ : Fin 3 → Fin 2 → ℂ)
    (hlin : ∑ i : Fin 3, star w ⬝ᵥ (D' i)ᴴ.mulVec (V.mulVec (ξ i)) = 0) :
    let ψ : Fin 3 × Fin 3 → ℂ := fun p => (V.mulVec (ξ p.1)) p.2
    0 ≤ (star ψ ⬝ᵥ (choiMatrix κ').mulVec ψ).re := by
  dsimp only
  have hperp : (1 : Matrix (Fin 3) (Fin 3) ℂ) - V * Vᴴ = pureProj w := by
    rw [← hVw, add_sub_cancel_left]
  have hη0 :
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) - V * Vᴴ).mulVec
        (∑ i : Fin 3, (D' i)ᴴ.mulVec (V.mulVec (ξ i))) = 0 := by
    rw [hperp, pureProj_mulVec, dotProduct_sum, hlin, zero_smul]
  have hbound := grassmannSchur_complement_normSq_ge_neg_choi_re hV hSV ξ
  dsimp only at hbound
  rw [hη0] at hbound
  have hnorm0 : (∑ b : Fin 3, Complex.normSq ((0 : Fin 3 → ℂ) b)) = 0 := by simp
  rw [hnorm0] at hbound
  linarith

end TruthMines.QuquartPPTSchmidtNumber
