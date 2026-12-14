import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.ConeSeparation
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection
import TruthMines.QuquartPPTSchmidtNumber.DirectAndMapReductions
import TruthMines.QuquartPPTSchmidtNumber.ChoiPeelOff
import TruthMines.QuquartPPTSchmidtNumber.RankBoundedPeelOff
import TruthMines.QuquartPPTSchmidtNumber.SchurAndCompressionObstructions
import TruthMines.QuquartPPTSchmidtNumber.CoCPAndRankThreeElimination
import TruthMines.QuquartPPTSchmidtNumber.IdentityLiftAndQutritReduction

/-!
# `Gr(2, 4)` Hodge Self-Duality, Pseudoinverse-Free Anisotropic Factor-Split Equivalence, and Unconditional Two-Qubit / Product-Kernel Separability

Establishes three unconditional structural and low-dimensional pillars for **Open Quantum Problems
E35** (`https://openquantumproblems.com/p/E35`, `M_PPT(4, 4)`) and **Yang–Leung–Tang Question 3.9**
(`arXiv:1603.03534`, `M_PPT(3, 4)`):

## Main results
1. **`Gr(2, 4)` Hodge Self-Duality and Exact Pseudoinverse-Free Anisotropic Factor-Split
   Equivalence on `A = I_n`**
   (`grassmannSchurMatrix_eq_of_complement`, `grassmannDualPair_posSemidef`,
   `anisotropicFactorPeeledMap`, `anisotropicFactorPeeledMap_eq_gaugeCommutatorPeeledMap`,
   `isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit`):
   * On `ℂ⁴` (`n = 4`), unlike `ℂ⁵` where `1 - V Vᴴ` has rank `3`, every unitary block splitting
     `[V, W] ∈ U(4)` (`Vᴴ V = 1`, `Wᴴ W = 1`, `V Vᴴ + W Wᴴ = 1`) pairs each `2`-plane with a
     `2`-plane complement, simultaneously enforcing positive semidefiniteness of both `2d × 2d`
     Hodge-dual Schur matrices `Vᴴ (κ(E_{i,j}) + (D_i W)(D_j W)ᴴ) V` and
     `Wᴴ (κ(E_{i,j}) + (D_i V)(D_j V)ᴴ) W`.
   * Eliminates all Moore–Penrose pseudoinverses from `coCPPeeledMap`, proving an exact `↔`
     equivalence: `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is decomposable if and only if
     there exist matrix factors `C, T : M_n(ℂ)` with `C Cᴴ + T Tᴴ = 1` and boundary factors
     `N, M : Fin d → M_n(ℂ)` satisfying `N_i Cᴴ + T M_iᴴ = D_i` (capturing the partial-transpose
     right-vs.-left multiplication reversal) such that `anisotropicFactorPeeledMap κ D N M` is
     decomposable.
2. **Complete Unconditional Proof of Peres–Horodecki–Størmer Two-Qubit (`2 ⊗ 2`) PPT Separability**
   (`isSeparable_of_isPPT_twoByTwo`, `isDecomposableMap_of_isPositive_fin2_fin2`):
   proves unconditionally from first principles (without importing Størmer or Woronowicz) that every
   `IsPPT` operator on `ℂ² ⊗ ℂ²` is separable, and dually every `1`-positive linear map
   `M_2(ℂ) →ₗ[ℂ] M_2(ℂ)` is decomposable.
3. **Unconditional Product-Kernel Two-Qutrit (`3 ⊗ 3`) and Qutrit–Ququart (`3 ⊗ 4`) `InSchmidtCone 2`
   Theorems**
   (`isSeparable_twoByThree_of_product_kernel`,
   `inSchmidtCone_two_of_isPPT_fin3_fin3_of_product_kernel`,
   `isSeparable_twoByFour_of_two_orthog_product_kernels`,
   `inSchmidtCone_two_of_isPPT_fin3_fin4_of_two_orthog_product_kernels`):
   proves without Woronowicz that every `2 ⊗ 3` PPT operator with a nonzero product kernel vector is
   separable, every `3 ⊗ 3` PPT operator with a nonzero product vector in `ker ρ` or `ker ρ^{T_B}`
   (including all `3 ⊗ 3` UPB states) lies unconditionally in `InSchmidtCone 2`, and every `3 ⊗ 4`
   PPT operator admitting two right-orthogonal product kernel directions on a rank-`2` Alice slice
   lies unconditionally in `InSchmidtCone 2`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: `Gr(2, 4)` Hodge self-duality and exact anisotropic factor-split equivalence -/

/-- When `V, W : Matrix n (Fin 2) ℂ` span orthogonal complementary subspaces (`V * Vᴴ + W * Wᴴ = 1`,
in particular on `ℂ⁴` where `Gr(2, 4)` is Hodge self-dual), `grassmannSchurMatrix κ D V` rewrites
directly in terms of the rank-`2` cross-coupled blocks `(D_i * W) * (D_j * W)ᴴ`. -/
theorem grassmannSchurMatrix_eq_of_complement {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ)
    {V W : Matrix n (Fin 2) ℂ} (hVW : V * Vᴴ + W * Wᴴ = 1) :
    grassmannSchurMatrix κ D V =
      Matrix.of fun p q : Fin d × Fin 2 =>
        (Vᴴ * (κ (Matrix.single p.1 q.1 (1 : ℂ)) +
          (D p.1 * W) * (D q.1 * W)ᴴ) * V) p.2 q.2 := by
  have hperp : (1 : Matrix n n ℂ) - V * Vᴴ = W * Wᴴ := by
    rw [← hVW, add_sub_cancel_left]
  ext p q
  simp only [grassmannSchurMatrix, Matrix.of_apply, hperp, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **`Gr(2, 4)` Hodge-Dual Simultaneous `2d × 2d` Schur Positivity**:
on `ℂ⁴` (`Fin 4`), every unitary `2 + 2` block splitting `V, W : Matrix (Fin 4) (Fin 2) ℂ`
(`Vᴴ * V = 1`, `Wᴴ * W = 1`, `V * Vᴴ + W * Wᴴ = 1`) forces *both* Hodge-dual `2d × 2d` compressed
operators `grassmannSchurMatrix κ D V` and `grassmannSchurMatrix κ D W` to be positive semidefinite
whenever `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is `2`-positive. -/
theorem grassmannDualPair_posSemidef {d : ℕ}
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hκ : IsKPositive 1 κ)
    (D : Fin d → Matrix (Fin 4) (Fin 4) ℂ)
    (hΦ : IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix _ _ ℂ) D))
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    (grassmannSchurMatrix κ D V).PosSemidef ∧
      (grassmannSchurMatrix κ D W).PosSemidef ∧
      grassmannSchurMatrix κ D V =
        (Matrix.of fun p q : Fin d × Fin 2 =>
          (Vᴴ * (κ (Matrix.single p.1 q.1 (1 : ℂ)) +
            (D p.1 * W) * (D q.1 * W)ᴴ) * V) p.2 q.2) ∧
      grassmannSchurMatrix κ D W =
        (Matrix.of fun p q : Fin d × Fin 2 =>
          (Wᴴ * (κ (Matrix.single p.1 q.1 (1 : ℂ)) +
            (D p.1 * V) * (D q.1 * V)ᴴ) * W) p.2 q.2) := by
  have hall :=
    (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef (r := 2) hκ D).mp hΦ
  have hWV : W * Wᴴ + V * Vᴴ = 1 := by rw [add_comm]; exact hVW
  exact ⟨hall V hV, hall W hW,
    grassmannSchurMatrix_eq_of_complement κ D hVW,
    grassmannSchurMatrix_eq_of_complement κ D hWV⟩

/-- Pseudoinverse-free **anisotropic factor-split co-CP peeled linear map** `M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`
whose `(i, j)` Choi block is `κ(E_{i,j}) + D_i D_jᴴ - N_i N_jᴴ - M_j M_iᴴ` (note the partial-transpose
index swap `(j, i)` in `M_j M_iᴴ`). -/
def anisotropicFactorPeeledMap {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D N M : Fin d → Matrix n n ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
  mapOfChoi <| Matrix.of fun p q : Fin d × n =>
    (κ (Matrix.single p.1 q.1 (1 : ℂ)) +
      D p.1 * (D q.1)ᴴ - N p.1 * (N q.1)ᴴ - M q.1 * (M p.1)ᴴ) p.2 q.2

/-- Isotropic scalar gauge specialization: at `N_i = c • D_i - s • K_i` and
`M_i = s • D_iᴴ + c • K_iᴴ`, `anisotropicFactorPeeledMap` specializes identically to
`gaugeCommutatorPeeledMap κ D K c s`. -/
theorem anisotropicFactorPeeledMap_eq_gaugeCommutatorPeeledMap
    {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D K : Fin d → Matrix n n ℂ) (c s : ℝ) :
    anisotropicFactorPeeledMap κ D
      (fun i => (c : ℂ) • D i - (s : ℂ) • K i)
      (fun i => (s : ℂ) • (D i)ᴴ + (c : ℂ) • (K i)ᴴ) =
      gaugeCommutatorPeeledMap κ D K c s := rfl

private theorem exists_hermitian_sqrt_pair_of_posSemidef {n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ C C_pinv : Matrix n n ℂ,
      C.IsHermitian ∧ C_pinv.IsHermitian ∧
        C * Cᴴ = A ∧
        C_pinv * C_pinvᴴ = psdPseudoInv A ∧
        C_pinv * Cᴴ = psdPseudoInv A * A := by
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  have hU_R : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2
  have hU_L : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.2
  let dC : n → ℂ := fun a => ((Real.sqrt (hA.1.eigenvalues a) : ℝ) : ℂ)
  let dP : n → ℂ := fun a =>
    ((if hA.1.eigenvalues a = 0 then (0 : ℝ) else (Real.sqrt (hA.1.eigenvalues a))⁻¹ : ℝ) : ℂ)
  let C : Matrix n n ℂ := U * Matrix.diagonal dC * Uᴴ
  let C_pinv : Matrix n n ℂ := U * Matrix.diagonal dP * Uᴴ
  have hdiag_herm : ∀ f : n → ℝ,
      (Matrix.diagonal (fun a => (f a : ℂ)))ᴴ = Matrix.diagonal (fun a => (f a : ℂ)) := by
    intro f; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hC_herm : C.IsHermitian := by
    change (U * Matrix.diagonal dC * Uᴴ)ᴴ = U * Matrix.diagonal dC * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdiag_herm (fun a => Real.sqrt (hA.1.eigenvalues a)), Matrix.mul_assoc]
  have hP_herm : C_pinv.IsHermitian := by
    change (U * Matrix.diagonal dP * Uᴴ)ᴴ = U * Matrix.diagonal dP * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdiag_herm (fun a => if hA.1.eigenvalues a = 0 then 0 else (Real.sqrt (hA.1.eigenvalues a))⁻¹),
      Matrix.mul_assoc]
  have hconj_mul : ∀ (f₁ f₂ : n → ℂ),
      (U * Matrix.diagonal f₁ * Uᴴ) * (U * Matrix.diagonal f₂ * Uᴴ) =
        U * Matrix.diagonal (fun a => f₁ a * f₂ a) * Uᴴ := by
    intro f₁ f₂
    calc
      (U * Matrix.diagonal f₁ * Uᴴ) * (U * Matrix.diagonal f₂ * Uᴴ)
          = U * Matrix.diagonal f₁ * (Uᴴ * U) * Matrix.diagonal f₂ * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal f₁ * Matrix.diagonal f₂) * Uᴴ := by
            rw [hU_L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun a => f₁ a * f₂ a) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
  have hA_spec : A = U * Matrix.diagonal (fun a => (hA.1.eigenvalues a : ℂ)) * Uᴴ := by
    exact hA.1.spectral_theorem
  have hPinv_spec : psdPseudoInv A =
      U * Matrix.diagonal (fun a =>
        ((if hA.1.eigenvalues a = 0 then (0 : ℝ) else (hA.1.eigenvalues a)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    unfold psdPseudoInv; simp [hA.1, U]
  refine ⟨C, C_pinv, hC_herm, hP_herm, ?_, ?_, ?_⟩
  · rw [hC_herm.eq]
    dsimp [C]
    rw [hconj_mul, hA_spec]
    congr 2
    refine congr_arg Matrix.diagonal (funext fun a => ?_)
    dsimp [dC]
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg a)
  · rw [hP_herm.eq]
    dsimp [C_pinv]
    rw [hconj_mul, hPinv_spec]
    congr 2
    refine congr_arg Matrix.diagonal (funext fun a => ?_)
    dsimp [dP]
    split_ifs with h0
    · simp
    · norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (hA.eigenvalues_nonneg a)]
  · rw [hC_herm.eq]
    dsimp [C_pinv, C]
    have hRHS : psdPseudoInv A * A =
        (U * Matrix.diagonal (fun a =>
          ((if hA.1.eigenvalues a = 0 then (0 : ℝ) else (hA.1.eigenvalues a)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun a => (hA.1.eigenvalues a : ℂ)) * Uᴴ) :=
      (congrArg (· * A) hPinv_spec).trans (congrArg (_ * ·) hA_spec)
    rw [hconj_mul, hRHS, hconj_mul]
    congr 2
    refine congr_arg Matrix.diagonal (funext fun a => ?_)
    dsimp [dP, dC]
    split_ifs with h0
    · simp [h0]
    · have hpos : 0 < hA.1.eigenvalues a :=
        lt_of_le_of_ne (hA.eigenvalues_nonneg a) (Ne.symm h0)
      have hsq_ne : Real.sqrt (hA.1.eigenvalues a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      norm_cast
      rw [inv_mul_cancel₀ hsq_ne, inv_mul_cancel₀ h0]

/-- **Exact Pseudoinverse-Free Anisotropic Factor-Split Equivalence for `I_n`-Anchored Schur Lifts**:
for any linear map `κ : M_d(ℂ) →ₗ[ℂ] M_n(ℂ)` and coupling blocks `D : Fin d → M_n(ℂ)`, the lifted
map `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is decomposable if and only if there exist
anisotropic corner factors `C, T : M_n(ℂ)` with `C * Cᴴ + T * Tᴴ = 1` and boundary factors
`N, M : Fin d → M_n(ℂ)` satisfying `N_i * Cᴴ + T * M_iᴴ = D_i` such that
`anisotropicFactorPeeledMap κ D N M` is decomposable on `M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`. -/
theorem isDecomposableMap_choiIdentityLift_iff_exists_anisotropicFactorSplit
    {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ) :
    IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D) ↔
      ∃ (C T : Matrix n n ℂ) (N M : Fin d → Matrix n n ℂ),
        C * Cᴴ + T * Tᴴ = 1 ∧
        (∀ i : Fin d, N i * Cᴴ + T * (M i)ᴴ = D i) ∧
        IsDecomposableMap (anisotropicFactorPeeledMap κ D N M) := by
  have hPin1 : psdPseudoInv (1 : Matrix n n ℂ) = 1 :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent Matrix.isHermitian_one (Matrix.mul_one 1)
  constructor
  · intro hdec
    obtain ⟨A₁, A₂, D₁, F, hA₁, hA₂, hA_sum, hD₁_range, hF_range, hDF_sum, hcoCP⟩ :=
      (isDecomposableMap_trivialLift_add_choiRankLift_iff κ (1 : Matrix n n ℂ) D).mp hdec
    obtain ⟨C, C_pinv, _, _, hCC, hCP, hCPC⟩ := exists_hermitian_sqrt_pair_of_posSemidef hA₁
    obtain ⟨T, T_pinv, hT_herm, hTP_herm, hTT, hTP, hTPT⟩ :=
      exists_hermitian_sqrt_pair_of_posSemidef hA₂
    let N : Fin d → Matrix n n ℂ := fun i => D₁ i * C_pinv
    let M : Fin d → Matrix n n ℂ := fun i => F i * T_pinv
    refine ⟨C, T, N, M, ?_, ?_, ?_⟩
    · rw [hCC, hTT, hA_sum]
    · intro i
      have h1 : N i * Cᴴ = D₁ i := by
        dsimp [N]
        rw [Matrix.mul_assoc, hCPC, ← Matrix.mul_assoc, hD₁_range i]
      have h2 : T * (M i)ᴴ = (F i)ᴴ := by
        dsimp [M]
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
        have hT_TP : T * T_pinvᴴ = (T_pinv * Tᴴ)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [hT_TP, hTPT]
        have hFT : (psdPseudoInv A₂ * A₂)ᴴ * (F i)ᴴ = (F i * (psdPseudoInv A₂ * A₂))ᴴ := by
          rw [← Matrix.conjTranspose_mul]
        rw [hFT, ← Matrix.mul_assoc, hF_range i]
      rw [h1, h2, hDF_sum i]
    · have hmap_eq : anisotropicFactorPeeledMap κ D N M =
          coCPPeeledMap κ (1 : Matrix n n ℂ) D A₁ A₂ D₁ F := by
        unfold anisotropicFactorPeeledMap coCPPeeledMap
        congr 1
        ext ⟨i, b₁⟩ ⟨j, b₂⟩
        simp only [Matrix.of_apply, choiMatrix_apply, hPin1, Matrix.mul_one]
        have hNN : N i * (N j)ᴴ = D₁ i * psdPseudoInv A₁ * (D₁ j)ᴴ := by
          dsimp [N]
          rw [Matrix.conjTranspose_mul]
          calc
            (D₁ i * C_pinv) * (C_pinvᴴ * (D₁ j)ᴴ)
                = D₁ i * (C_pinv * C_pinvᴴ) * (D₁ j)ᴴ := by simp only [Matrix.mul_assoc]
            _ = D₁ i * psdPseudoInv A₁ * (D₁ j)ᴴ := by rw [hCP]
        have hMM : M j * (M i)ᴴ = F j * psdPseudoInv A₂ * (F i)ᴴ := by
          dsimp [M]
          rw [Matrix.conjTranspose_mul]
          calc
            (F j * T_pinv) * (T_pinvᴴ * (F i)ᴴ)
                = F j * (T_pinv * T_pinvᴴ) * (F i)ᴴ := by simp only [Matrix.mul_assoc]
            _ = F j * psdPseudoInv A₂ * (F i)ᴴ := by rw [hTP]
        rw [hNN, hMM]
        simp only [Matrix.add_apply, Matrix.sub_apply]
        ring
      rwa [hmap_eq]
  · rintro ⟨C, T, N, M, hCT, hNM, hdec⟩
    let E_d : Matrix (Fin (d + 1)) (Fin d) ℂ := embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))
    obtain ⟨P₀, Q₀, hP₀, hQ₀, hC₀⟩ :=
      (isDecomposableMap_iff_exists_posSemidef (anisotropicFactorPeeledMap κ D N M)).mp hdec
    let L₁ : Matrix (Fin (d + 1) × n) n ℂ := Matrix.of fun p x =>
      (Fin.lastCases (motive := fun _ => Matrix n n ℂ) C N p.1) p.2 x
    let L₂ : Matrix (Fin (d + 1) × n) n ℂ := Matrix.of fun p x =>
      (Fin.lastCases (motive := fun _ => Matrix n n ℂ) T M p.1) p.2 x
    let P : Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ :=
      localCongruence E_d (1 : Matrix n n ℂ) P₀ + L₁ * L₁ᴴ
    let Q : Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ :=
      localCongruence E_d (1 : Matrix n n ℂ) Q₀ + L₂ * L₂ᴴ
    have hP_psd : P.PosSemidef :=
      (localCongruence_posSemidef E_d 1 hP₀).add (Matrix.posSemidef_self_mul_conjTranspose L₁)
    have hQ_psd : Q.PosSemidef :=
      (localCongruence_posSemidef E_d 1 hQ₀).add (Matrix.posSemidef_self_mul_conjTranspose L₂)
    rw [isDecomposableMap_iff_exists_posSemidef]
    refine ⟨P, Q, hP_psd, hQ_psd, ?_⟩
    have hloc_gen : ∀ (X : Matrix (Fin d × n) (Fin d × n) ℂ)
        (p₁ : Fin (d + 1)) (p₂ : n) (q₁ : Fin (d + 1)) (q₂ : n),
        localCongruence E_d (1 : Matrix n n ℂ) X (p₁, p₂) (q₁, q₂) =
          Fin.lastCases 0 (fun p' => Fin.lastCases 0 (fun q' => X (p', p₂) (q', q₂)) q₁) p₁ := by
      intro X p₁ p₂ q₁ q₂
      dsimp [localCongruence]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
        E_d, embedMatrix, Fintype.sum_prod_type]
      refine Fin.lastCases ?_ (fun p' => ?_) p₁
      · simp
      · refine Fin.lastCases ?_ (fun q' => ?_) q₁
        · simp
        · rw [Finset.sum_eq_single q']
          · rw [Finset.sum_eq_single q₂]
            · simp only [Fin.castSuccEmb_apply, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single p']
              · rw [Finset.sum_eq_single p₂]
                · simp
                · intro x _ hx; simp [hx.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro k _ hk
                have hne : ¬ (k.castSucc = p'.castSucc) := fun h => hk (Fin.castSucc_inj.mp h)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y _ hy; have hby : ¬ (q₂ = y) := hy.symm; simp [hby]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk
            have hne : ¬ (k.castSucc = q'.castSucc) := fun h => hk (Fin.castSucc_inj.mp h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    ext ⟨i, a⟩ ⟨j, b⟩
    have hLHS : choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D)
        (i, a) (j, b) =
        Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' =>
          κ (Matrix.single i' j' 1) a b) j) i +
        (Fin.lastCases
          (Fin.lastCases ((1 : Matrix n n ℂ) a b) (fun j' => (D j')ᴴ a b) j)
          (fun i' => Fin.lastCases (D i' a b) (fun j' => (D i' * (D j')ᴴ) a b) j) i) := by
      rw [choiMatrix_add, Matrix.add_apply]
      congr 1
      · rw [choiMatrix_apply, trivialLift, congruenceMap_apply, Matrix.conjTranspose_conjTranspose]
        have hE_single : ∀ (p q : Fin (d + 1)),
            E_dᴴ * Matrix.single p q (1 : ℂ) * E_d =
              Matrix.of fun x y : Fin d =>
                if x.castSucc = p ∧ y.castSucc = q then (1 : ℂ) else 0 := by
          intro p q; ext x y
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E_d, embedMatrix,
            Matrix.single_apply, Matrix.of_apply, Fin.castSuccEmb_apply]
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single p]
            · by_cases h1 : x.castSucc = p <;> by_cases h2 : y.castSucc = q <;> simp [h1, h2]
            · intro l _ hl; have hpl : ¬ (p = l) := hl.symm; simp [hpl]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk; have hqk : ¬ (q = k) := hk.symm; simp [hqk]
          · intro h; exact absurd (Finset.mem_univ _) h
        change κ (E_dᴴ * Matrix.single i j (1 : ℂ) * E_d) a b = _
        rw [hE_single i j]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · have h0 : (Matrix.of fun x y : Fin d =>
              if x.castSucc = Fin.last d ∧ y.castSucc = j then (1 : ℂ) else 0) = 0 := by
            ext x y; simp [Fin.castSucc_ne_last]
          rw [h0, map_zero, Matrix.zero_apply, Fin.lastCases_last]
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · have h0 : (Matrix.of fun x y : Fin d =>
                if x.castSucc = i'.castSucc ∧ y.castSucc = Fin.last d then (1 : ℂ) else 0) = 0 := by
              ext x y; simp [Fin.castSucc_ne_last]
            rw [h0, map_zero, Matrix.zero_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          · have h1 : (Matrix.of fun x y : Fin d =>
                if x.castSucc = i'.castSucc ∧ y.castSucc = j'.castSucc then (1 : ℂ) else 0) =
                Matrix.single i' j' (1 : ℂ) := by
              ext x y; simp [Matrix.single_apply, Fin.castSucc_inj, eq_comm]
            rw [h1, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      · unfold choiRankLift
        rw [choiMatrix_mapOfChoi, hPin1]
        refine Fin.lastCases ?_ (fun i' => ?_) i <;>
          refine Fin.lastCases ?_ (fun j' => ?_) j <;>
          simp
    rw [hLHS]
    dsimp only [P, Q]
    have hPTA_add : partialTransposeA (localCongruence E_d (1 : Matrix n n ℂ) Q₀ + L₂ * L₂ᴴ) =
        partialTransposeA (localCongruence E_d (1 : Matrix n n ℂ) Q₀) +
          partialTransposeA (L₂ * L₂ᴴ) := by
      ext x y; rfl
    rw [hPTA_add, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    have hPT_loc : partialTransposeA (localCongruence E_d (1 : Matrix n n ℂ) Q₀) (i, a) (j, b) =
        localCongruence E_d (1 : Matrix n n ℂ) (partialTransposeA Q₀) (i, a) (j, b) := by
      change localCongruence E_d (1 : Matrix n n ℂ) Q₀ (j, a) (i, b) = _
      rw [hloc_gen Q₀ j a i b, hloc_gen (partialTransposeA Q₀) i a j b]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;>
        refine Fin.lastCases ?_ (fun j' => ?_) j <;>
        simp [partialTransposeA]
    rw [hPT_loc, hloc_gen P₀ i a j b, hloc_gen (partialTransposeA Q₀) i a j b]
    have hL₁_blk : ∀ (u v : Fin (d + 1)),
        (L₁ * L₁ᴴ) (u, a) (v, b) =
          ((Fin.lastCases (motive := fun _ => Matrix n n ℂ) C N u) *
            (Fin.lastCases (motive := fun _ => Matrix n n ℂ) C N v)ᴴ) a b := by
      intro u v
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [L₁, Matrix.conjTranspose_apply]
    have hL₂_blk : ∀ (u v : Fin (d + 1)),
        partialTransposeA (L₂ * L₂ᴴ) (u, a) (v, b) =
          ((Fin.lastCases (motive := fun _ => Matrix n n ℂ) T M v) *
            (Fin.lastCases (motive := fun _ => Matrix n n ℂ) T M u)ᴴ) a b := by
      intro u v
      change (L₂ * L₂ᴴ) (v, a) (u, b) = _
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [L₂, Matrix.conjTranspose_apply]
    rw [hL₁_blk i j, hL₂_blk i j]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.lastCases_last, zero_add]
        have h := congrFun (congrFun hCT a) b
        rw [Matrix.add_apply] at h
        exact h.symm
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_add]
        have h := congrFun (congrFun (congrArg Matrix.conjTranspose (hNM j')) a) b
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
          Matrix.add_apply] at h
        exact h.symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_add]
        have h := congrFun (congrFun (hNM i') a) b
        rw [Matrix.add_apply] at h
        exact h.symm
      · simp only [Fin.lastCases_castSucc]
        have h0 := congrFun (congrFun hC₀ (i', a)) (j', b)
        rw [anisotropicFactorPeeledMap, choiMatrix_mapOfChoi, Matrix.of_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply] at h0
        linear_combination h0

/-! ### Section 2: Unconditional Peres–Horodecki–Størmer two-qubit (`2 ⊗ 2`) PPT separability -/

/-- `2 × 2` determinant `φ(0,0) φ(1,1) - φ(0,1) φ(1,0)` of a two-qubit vector `φ : Fin 2 × Fin 2 → ℂ`. -/
def det2Vec (φ : Fin 2 × Fin 2 → ℂ) : ℂ :=
  φ (0, 0) * φ (1, 1) - φ (0, 1) * φ (1, 0)

/-- Any nonzero two-qubit vector `φ` with `det2Vec φ = 0` is a product of two nonzero local vectors. -/
private theorem exists_product_of_det2Vec_eq_zero {φ : Fin 2 × Fin 2 → ℂ}
    (hdet : det2Vec φ = 0) (hne : φ ≠ 0) :
    ∃ u w : Fin 2 → ℂ, u ≠ 0 ∧ w ≠ 0 ∧ φ = vecTensor u w := by
  have hex : ∃ p : Fin 2 × Fin 2, φ p ≠ 0 := by
    by_contra hall
    apply hne; ext p; by_contra hp; exact hall ⟨p, hp⟩
  rcases hex with ⟨⟨i₀, j₀⟩, h0⟩
  let u : Fin 2 → ℂ := fun i => φ (i, j₀)
  let w : Fin 2 → ℂ := fun j => (φ (i₀, j₀))⁻¹ * φ (i₀, j)
  have hu : u ≠ 0 := fun hu0 => h0 (congrFun hu0 i₀)
  have hw : w ≠ 0 := by
    intro hw0
    have h1 := congrFun hw0 j₀
    dsimp [w] at h1
    rw [inv_mul_cancel₀ h0] at h1
    exact one_ne_zero h1
  refine ⟨u, w, hu, hw, ?_⟩
  ext ⟨i, j⟩
  rw [vecTensor_apply]
  dsimp [u, w]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hminor : φ (i₀, j₀) * φ (i, j) = φ (i₀, j) * φ (i, j₀) := by
    have hd : φ (0, 0) * φ (1, 1) = φ (0, 1) * φ (1, 0) := sub_eq_zero.mp hdet
    by_cases hi : i₀ = i
    · subst hi; ring
    · by_cases hj : j₀ = j
      · subst hj; ring
      · rcases hfin2 i₀ with rfl | rfl <;>
          rcases hfin2 i with rfl | rfl <;>
          rcases hfin2 j₀ with rfl | rfl <;>
          rcases hfin2 j with rfl | rfl
        all_goals try exact absurd rfl hi
        all_goals try exact absurd rfl hj
        · exact hd
        · exact hd.symm
        · linear_combination -hd
        · linear_combination hd
  calc
    φ (i, j) = (φ (i₀, j₀))⁻¹ * (φ (i₀, j₀) * φ (i, j)) := by
      rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ = (φ (i₀, j₀))⁻¹ * (φ (i₀, j) * φ (i, j₀)) := by rw [hminor]
    _ = φ (i, j₀) * ((φ (i₀, j₀))⁻¹ * φ (i₀, j)) := by ring

private theorem exists_sq_eq_complex (z : ℂ) : ∃ s : ℂ, s * s = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_add, add_halves, Complex.exp_log hz]

/-- Every `2`-dimensional subspace spanned by two nonzero orthogonal two-qubit vectors `φ₁ ⊥ φ₂`
contains a nonzero product vector `u ⊗ w` (`u ≠ 0`, `w ≠ 0`). -/
private theorem exists_product_of_two_orthog_fin2
    {φ₁ φ₂ : Fin 2 × Fin 2 → ℂ} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0) (horth : star φ₁ ⬝ᵥ φ₂ = 0) :
    ∃ (α β : ℂ) (u w : Fin 2 → ℂ),
      u ≠ 0 ∧ w ≠ 0 ∧ α • φ₁ + β • φ₂ = vecTensor u w := by
  by_cases hd₂ : det2Vec φ₂ = 0
  · obtain ⟨u, w, hu, hw, hEq⟩ := exists_product_of_det2Vec_eq_zero hd₂ h₂
    refine ⟨0, 1, u, w, hu, hw, ?_⟩
    simp [hEq]
  · let c₂ : ℂ := det2Vec φ₂
    let c₁ : ℂ := φ₁ (0, 0) * φ₂ (1, 1) + φ₂ (0, 0) * φ₁ (1, 1) -
      φ₁ (0, 1) * φ₂ (1, 0) - φ₂ (0, 1) * φ₁ (1, 0)
    let c₀ : ℂ := det2Vec φ₁
    obtain ⟨s, hs⟩ := exists_sq_eq_complex (c₁ * c₁ - 4 * c₂ * c₀)
    have h2c : 2 * c₂ ≠ 0 := mul_ne_zero two_ne_zero hd₂
    obtain ⟨t, hmul_t⟩ : ∃ t : ℂ, (2 * c₂) * t = -c₁ + s :=
      ⟨(-c₁ + s) * (2 * c₂)⁻¹, by rw [mul_comm (2 * c₂), mul_assoc, inv_mul_cancel₀ h2c, mul_one]⟩
    have hdet_t : det2Vec ((1 : ℂ) • φ₁ + t • φ₂) = 0 := by
      have hpoly : det2Vec ((1 : ℂ) • φ₁ + t • φ₂) = c₂ * (t * t) + c₁ * t + c₀ := by
        simp only [det2Vec, Pi.add_apply, Pi.smul_apply, one_smul, smul_eq_mul, c₂, c₁, c₀]
        ring
      rw [hpoly]
      have hscaled : (4 * c₂) * (c₂ * (t * t) + c₁ * t + c₀) = 0 := by
        have h1 : (2 * c₂ * t + c₁ + s) * (2 * c₂ * t - (-c₁ + s)) = 0 := by
          rw [hmul_t, sub_self, mul_zero]
        have h2 : s * s - (c₁ * c₁ - 4 * c₂ * c₀) = 0 := sub_eq_zero.mpr hs
        have hid : (4 * c₂) * (c₂ * (t * t) + c₁ * t + c₀) =
            (2 * c₂ * t + c₁ + s) * (2 * c₂ * t - (-c₁ + s)) +
              (s * s - (c₁ * c₁ - 4 * c₂ * c₀)) := by ring
        rw [hid, h1, h2, add_zero]
      exact (mul_eq_zero.mp hscaled).resolve_left (mul_ne_zero (by norm_num) hd₂)
    have hne_t : (1 : ℂ) • φ₁ + t • φ₂ ≠ 0 := by
      intro hzero
      have hdot : star φ₁ ⬝ᵥ ((1 : ℂ) • φ₁ + t • φ₂) = 0 := by rw [hzero, dotProduct_zero]
      rw [one_smul, dotProduct_add, dotProduct_smul, horth, smul_zero, add_zero] at hdot
      have hsum : (∑ p : Fin 2 × Fin 2, Complex.normSq (φ₁ p)) = 0 := by
        have h1 : star φ₁ ⬝ᵥ φ₁ = ∑ p : Fin 2 × Fin 2, ((Complex.normSq (φ₁ p) : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hdot] at h1
        exact_mod_cast h1.symm
      apply h₁; ext p
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg _).mp
          hsum p (Finset.mem_univ p))
    obtain ⟨u, w, hu, hw, hEq⟩ := exists_product_of_det2Vec_eq_zero hdet_t hne_t
    exact ⟨1, t, u, w, hu, hw, hEq⟩

private theorem isSeparable_twoByTwo_of_two_orthog_kernel
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hPPT : IsPPT ρ)
    {φ₁ φ₂ : Fin 2 × Fin 2 → ℂ} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (horth : star φ₁ ⬝ᵥ φ₂ = 0)
    (hk₁ : ρ.mulVec φ₁ = 0) (hk₂ : ρ.mulVec φ₂ = 0) :
    IsSeparable ρ := by
  obtain ⟨α, β, u, w, hu, hw, hEq⟩ := exists_product_of_two_orthog_fin2 h₁ h₂ horth
  apply isSeparable_twoByTwo_of_product_kernel hPPT hu hw
  rw [← hEq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hk₁, hk₂,
    smul_zero, smul_zero, add_zero]

/-- Kernel trichotomy for a `2 ⊗ 2` PPT operator `M` (applied to `ρ` or `ρ^{T_B}`): either `M` is
already separable, or `ker M = {0}`, or `ker M = ℂ φ` is one-dimensional with `det2Vec φ ≠ 0`. -/
private theorem twoByTwo_ppt_kernel_trichotomy
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hPPT : IsPPT M) :
    IsSeparable M ∨
      (∀ z : Fin 2 × Fin 2 → ℂ, M.mulVec z = 0 → z = 0) ∨
      (∃ φ : Fin 2 × Fin 2 → ℂ,
        M.mulVec φ = 0 ∧ det2Vec φ ≠ 0 ∧
          ∀ z : Fin 2 × Fin 2 → ℂ, M.mulVec z = 0 → ∃ c : ℂ, z = c • φ) := by
  by_cases hall0 : ∀ z : Fin 2 × Fin 2 → ℂ, M.mulVec z = 0 → z = 0
  · exact Or.inr (Or.inl hall0)
  · push Not at hall0
    rcases hall0 with ⟨φ, hkφ, hφ_ne⟩
    by_cases hdet : det2Vec φ = 0
    · obtain ⟨u, w, hu, hw, hEq⟩ := exists_product_of_det2Vec_eq_zero hdet hφ_ne
      rw [hEq] at hkφ
      exact Or.inl (isSeparable_twoByTwo_of_product_kernel hPPT hu hw hkφ)
    · by_cases h1D : ∀ z : Fin 2 × Fin 2 → ℂ, M.mulVec z = 0 → ∃ c : ℂ, z = c • φ
      · exact Or.inr (Or.inr ⟨φ, hkφ, hdet, h1D⟩)
      · push Not at h1D
        rcases h1D with ⟨z, hkz, hz_not⟩
        have hφ_norm : star φ ⬝ᵥ φ ≠ 0 := by
          intro h0
          have hsum : (∑ p : Fin 2 × Fin 2, Complex.normSq (φ p)) = 0 := by
            have h1 : star φ ⬝ᵥ φ = ∑ p : Fin 2 × Fin 2, ((Complex.normSq (φ p) : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
            rw [h0] at h1
            exact_mod_cast h1.symm
          apply hφ_ne; ext p
          exact Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg _).mp
              hsum p (Finset.mem_univ p))
        let c : ℂ := (star φ ⬝ᵥ z) * (star φ ⬝ᵥ φ)⁻¹
        let z' : Fin 2 × Fin 2 → ℂ := z - c • φ
        have hz'_ne : z' ≠ 0 := by
          intro h0
          exact hz_not c (sub_eq_zero.mp h0)
        have hkz' : M.mulVec z' = 0 := by
          dsimp [z']
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hkz, hkφ, smul_zero, sub_zero]
        have horth : star φ ⬝ᵥ z' = 0 := by
          dsimp [z', c]
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_assoc,
            inv_mul_cancel₀ hφ_norm, mul_one, sub_self]
        exact Or.inl (isSeparable_twoByTwo_of_two_orthog_kernel hPPT hφ_ne hz'_ne horth hkφ hkz')

private theorem mul_psdPseudoInv_mulVec_of_orthog_ker {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {e : α → ℂ}
    (horth : ∀ z : α → ℂ, A.mulVec z = 0 → star z ⬝ᵥ e = 0) :
    (A * psdPseudoInv A).mulVec e = e := by
  let P : Matrix α α ℂ := A * psdPseudoInv A
  let r : α → ℂ := e - P.mulVec e
  have hAP : A * P = A := by
    dsimp [P]
    rw [mul_psdPseudoInv_comm A, ← Matrix.mul_assoc, self_mul_psdPseudoInv_mul_self hA]
  have hAr : A.mulVec r = 0 := by
    dsimp [r]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAP, sub_self]
  have hre : star r ⬝ᵥ e = 0 := horth r hAr
  have hP_herm : Pᴴ = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_mul, (psdPseudoInv_isHermitian A).eq, hA.eq, mul_psdPseudoInv_comm]
  have hPr : P.mulVec r = 0 := by
    dsimp [P]
    rw [mul_psdPseudoInv_comm, ← Matrix.mulVec_mulVec, hAr, Matrix.mulVec_zero]
  have hrPe : star r ⬝ᵥ P.mulVec e = 0 := by
    have h2 : star r ⬝ᵥ P.mulVec e = star (P.mulVec r) ⬝ᵥ e := by
      have h3 : star (P.mulVec r) ⬝ᵥ e = star r ⬝ᵥ Pᴴ.mulVec e := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h3, hP_herm]
    rw [h2, hPr, star_zero, zero_dotProduct]
  have hrr : star r ⬝ᵥ r = 0 := by
    change star r ⬝ᵥ (e - P.mulVec e) = 0
    rw [dotProduct_sub, hre, hrPe, sub_zero]
  have hr0 : r = 0 := by
    have hsum : (∑ i : α, Complex.normSq (r i)) = 0 := by
      have h1 : star r ⬝ᵥ r = ∑ i : α, ((Complex.normSq (r i) : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hrr] at h1
      exact_mod_cast h1.symm
    ext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp
        hsum i (Finset.mem_univ i))
  exact (sub_eq_zero.mp hr0).symm

private theorem psd_sub_smul_pureProj_and_new_ker {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {e : α → ℂ} (he : e ≠ 0)
    (horth : ∀ z : α → ℂ, A.mulVec z = 0 → star z ⬝ᵥ e = 0) :
    let x : α → ℂ := (psdPseudoInv A).mulVec e
    let γ : ℝ := (star x ⬝ᵥ A.mulVec x).re
    0 < γ ∧ x ≠ 0 ∧ A.mulVec x = e ∧
      (∀ z : α → ℂ, A.mulVec z = 0 → star z ⬝ᵥ x = 0) ∧
      (∀ {t : ℝ}, 0 ≤ t → t ≤ γ⁻¹ → (A - (t : ℂ) • pureProj e).PosSemidef) ∧
      (A - ((γ⁻¹ : ℝ) : ℂ) • pureProj e).mulVec x = 0 := by
  intro x γ
  have hAx : A.mulVec x = e := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec]
    exact mul_psdPseudoInv_mulVec_of_orthog_ker hA.1 horth
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply he
    rw [← hAx, hx0, Matrix.mulVec_zero]
  have hquad_ne : star x ⬝ᵥ A.mulVec x ≠ 0 := by
    intro h0
    have hAx0 := (posSemidef_dotProduct_mulVec_eq_zero_iff hA x).mp h0
    rw [hAx] at hAx0
    exact he hAx0
  have hquad_nn : 0 ≤ star x ⬝ᵥ A.mulVec x := hA.dotProduct_mulVec_nonneg x
  have hquad_im : (star x ⬝ᵥ A.mulVec x).im = 0 := (Complex.nonneg_iff.mp hquad_nn).2.symm
  have hquad_eq : star x ⬝ᵥ A.mulVec x = (γ : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [hquad_im]
  have hγ_pos : 0 < γ := by
    have hγ_nn : 0 ≤ γ := (Complex.nonneg_iff.mp hquad_nn).1
    refine lt_of_le_of_ne hγ_nn fun h0 => hquad_ne ?_
    rw [hquad_eq, ← h0, Complex.ofReal_zero]
  have hzx_orth : ∀ z : α → ℂ, A.mulVec z = 0 → star z ⬝ᵥ x = 0 := by
    intro z hz
    have hPA : psdPseudoInv A = psdPseudoInv A * (psdPseudoInv A * A) := by
      calc
        psdPseudoInv A = psdPseudoInv A * (A * psdPseudoInv A) := by
          rw [← Matrix.mul_assoc, psdPseudoInv_mul_self_mul_psdPseudoInv]
        _ = psdPseudoInv A * (psdPseudoInv A * A) := by
          rw [mul_psdPseudoInv_comm A]
    have hPz : (psdPseudoInv A).mulVec z = 0 := by
      rw [hPA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hsym : star z ⬝ᵥ (psdPseudoInv A).mulVec e = star ((psdPseudoInv A).mulVec z) ⬝ᵥ e := by
      have hPh := (psdPseudoInv_isHermitian A).eq
      have h1 : star ((psdPseudoInv A).mulVec z) ⬝ᵥ e =
          star z ⬝ᵥ (psdPseudoInv A)ᴴ.mulVec e := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hPh]
    dsimp [x]
    rw [hsym, hPz, star_zero, zero_dotProduct]
  have hschur_eq : schurTerm A x = ((γ⁻¹ : ℝ) : ℂ) • pureProj e := by
    unfold schurTerm
    rw [ite_eq_right_iff.mpr fun h => absurd h hquad_ne, hquad_eq, hAx, Complex.ofReal_inv]
  obtain ⟨hschur_psd, hschur_ker⟩ := posSemidef_sub_schurTerm hA x
  rw [hschur_eq] at hschur_psd hschur_ker
  refine ⟨hγ_pos, hx_ne, hAx, hzx_orth, ?_, hschur_ker⟩
  intro t _ ht_le
  have hsplit : A - (t : ℂ) • pureProj e =
      (A - ((γ⁻¹ : ℝ) : ℂ) • pureProj e) + (((γ⁻¹ - t : ℝ) : ℂ) • pureProj e) := by
    push_cast
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  have hrem_psd : (((γ⁻¹ - t : ℝ) : ℂ) • pureProj e).PosSemidef := by
    have hdiff : 0 ≤ γ⁻¹ - t := sub_nonneg.mpr ht_le
    have h1 : (((γ⁻¹ - t : ℝ) : ℂ) • pureProj e) =
        pureProj (((Real.sqrt (γ⁻¹ - t) : ℝ) : ℂ) • e) := by
      rw [pureProj_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hdiff]
    rw [h1]
    exact pureProj_posSemidef _
  exact hschur_psd.add hrem_psd

/-- **Bipartite PPT Product Rank-Drop Step**:
given a PPT operator `ρ` and nonzero local vectors `u, w` such that `u ⊗ w ⊥ ker ρ` and
`u ⊗ star w ⊥ ker ρ^{T_B}`, subtracting `min(γ₁⁻¹, γ₂⁻¹) • pureProj (u ⊗ w)` yields a PPT operator
`ρ'` preserving all existing kernel vectors of `ρ` and `ρ^{T_B}`, satisfying
`IsSeparable ρ' → IsSeparable ρ`, and introducing a new nonzero kernel vector orthogonal to the
prior kernel in either `ρ'` or `ρ'^{T_B}`. -/
private theorem ppt_product_rank_drop_step {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hPPT : IsPPT ρ)
    {u : m → ℂ} {w : n → ℂ} (hu : u ≠ 0) (hw : w ≠ 0)
    (horth₁ : ∀ z : m × n → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ vecTensor u w = 0)
    (horth₂ : ∀ z : m × n → ℂ, (partialTransposeB ρ).mulVec z = 0 →
      star z ⬝ᵥ vecTensor u (star w) = 0) :
    ∃ ρ' : Matrix (m × n) (m × n) ℂ,
      IsPPT ρ' ∧
      (IsSeparable ρ' → IsSeparable ρ) ∧
      (∀ z : m × n → ℂ, ρ.mulVec z = 0 → ρ'.mulVec z = 0) ∧
      (∀ z : m × n → ℂ, (partialTransposeB ρ).mulVec z = 0 →
        (partialTransposeB ρ').mulVec z = 0) ∧
      ((∃ x₁ : m × n → ℂ, x₁ ≠ 0 ∧ ρ'.mulVec x₁ = 0 ∧
          ∀ z : m × n → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ x₁ = 0) ∨
       (∃ x₂ : m × n → ℂ, x₂ ≠ 0 ∧ (partialTransposeB ρ').mulVec x₂ = 0 ∧
          ∀ z : m × n → ℂ, (partialTransposeB ρ).mulVec z = 0 → star z ⬝ᵥ x₂ = 0)) := by
  let e : m × n → ℂ := vecTensor u w
  let e' : m × n → ℂ := vecTensor u (star w)
  have he : e ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by
      by_contra h; apply hu; ext i; by_contra hi; exact h ⟨i, hi⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; apply hw; ext j; by_contra hj; exact h ⟨j, hj⟩
    intro he0
    exact mul_ne_zero hi₀ hj₀ (congrFun he0 (i₀, j₀))
  have he' : e' ≠ 0 := by
    have hsw : star w ≠ 0 := star_ne_zero.mpr hw
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by
      by_contra h; apply hu; ext i; by_contra hi; exact h ⟨i, hi⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j, (star w) j ≠ 0 := by
      by_contra h; apply hsw; ext j; by_contra hj; exact h ⟨j, hj⟩
    intro he0
    exact mul_ne_zero hi₀ hj₀ (congrFun he0 (i₀, j₀))
  obtain ⟨γ₁_pos, hx₁_ne, _, hx₁_orth, hpsd₁, hker₁⟩ :=
    psd_sub_smul_pureProj_and_new_ker hPPT.1 he horth₁
  obtain ⟨γ₂_pos, hx₂_ne, _, hx₂_orth, hpsd₂, hker₂⟩ :=
    psd_sub_smul_pureProj_and_new_ker hPPT.2 he' horth₂
  set γ₁ : ℝ := (star ((psdPseudoInv ρ).mulVec e) ⬝ᵥ ρ.mulVec ((psdPseudoInv ρ).mulVec e)).re
  set γ₂ : ℝ := (star ((psdPseudoInv (partialTransposeB ρ)).mulVec e') ⬝ᵥ
    (partialTransposeB ρ).mulVec ((psdPseudoInv (partialTransposeB ρ)).mulVec e')).re
  let t : ℝ := min γ₁⁻¹ γ₂⁻¹
  have ht_nn : 0 ≤ t := le_min (inv_nonneg.mpr (le_of_lt γ₁_pos)) (inv_nonneg.mpr (le_of_lt γ₂_pos))
  let ρ' : Matrix (m × n) (m × n) ℂ := ρ - (t : ℂ) • pureProj e
  have hPT_e : partialTransposeB (pureProj e) = pureProj e' := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [partialTransposeB, pureProj_apply, e, e', vecTensor_apply, Pi.star_apply,
      star_mul', star_star]
    ring
  have hPT_ρ' : partialTransposeB ρ' = partialTransposeB ρ - (t : ℂ) • pureProj e' := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have h := congrFun (congrFun hPT_e (i₁, j₁)) (i₂, j₂)
    simp only [ρ', partialTransposeB, Matrix.sub_apply, Matrix.smul_apply] at h ⊢
    rw [h]
  refine ⟨ρ', ⟨hpsd₁ ht_nn (min_le_left _ _), ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hPT_ρ']
    exact hpsd₂ ht_nn (min_le_right _ _)
  · intro hsep'
    have hdecomp : ρ = ρ' + (t : ℂ) • pureProj e := by dsimp [ρ']; abel
    rw [hdecomp]
    exact inSchmidtCone_add hsep'
      (inSchmidtCone_smul_of_nonneg ht_nn
        (inSchmidtCone_pureProj (hasSchmidtRankAtMost_vecTensor u w)))
  · intro z hz
    have hdot : star e ⬝ᵥ z = 0 := by
      have h1 : star z ⬝ᵥ e = 0 := horth₁ z hz
      have hconj := congrArg star h1
      simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
        mul_comm] using hconj
    dsimp [ρ']
    rw [Matrix.sub_mulVec, hz, Matrix.smul_mulVec, pureProj_mulVec, hdot, zero_smul, smul_zero,
      sub_zero]
  · intro z hz
    have hdot : star e' ⬝ᵥ z = 0 := by
      have h1 : star z ⬝ᵥ e' = 0 := horth₂ z hz
      have hconj := congrArg star h1
      simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
        mul_comm] using hconj
    rw [hPT_ρ', Matrix.sub_mulVec, hz, Matrix.smul_mulVec, pureProj_mulVec, hdot, zero_smul,
      smul_zero, sub_zero]
  · by_cases hle : γ₁⁻¹ ≤ γ₂⁻¹
    · have ht_eq : t = γ₁⁻¹ := min_eq_left hle
      refine Or.inl ⟨(psdPseudoInv ρ).mulVec e, hx₁_ne, ?_, hx₁_orth⟩
      dsimp [ρ']
      rw [ht_eq]
      exact hker₁
    · have ht_eq : t = γ₂⁻¹ := min_eq_right (le_of_not_ge hle)
      refine Or.inr ⟨(psdPseudoInv (partialTransposeB ρ)).mulVec e', hx₂_ne, ?_, hx₂_orth⟩
      rw [hPT_ρ', ht_eq]
      exact hker₂

private theorem posDef_twoByTwo_of_diag_and_det
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hH : P.IsHermitian)
    (h00 : 0 < (P 0 0).re)
    (hdet : 0 < (P 0 0).re * (P 1 1).re - Complex.normSq (P 0 1)) :
    ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ P.mulVec v).re := by
  intro v hv
  have h00_im : (P 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h11_im : (P 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h10 : P 1 0 = star (P 0 1) := by
    have h := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hP00 : P 0 0 = ((P 0 0).re : ℂ) := Complex.ext rfl (by simp [h00_im])
  have hP11 : P 1 1 = ((P 1 1).re : ℂ) := Complex.ext rfl (by simp [h11_im])
  let p₀ : ℝ := (P 0 0).re
  let p₁ : ℝ := (P 1 1).re
  have hp₀_ne : p₀ ≠ 0 := ne_of_gt h00
  have hquad_re : (star v ⬝ᵥ P.mulVec v).re =
      p₀ * Complex.normSq (v 0 + ((p₀⁻¹ : ℝ) : ℂ) * P 0 1 * v 1) +
        ((p₀ * p₁ - Complex.normSq (P 0 1)) * p₀⁻¹) * Complex.normSq (v 1) := by
    have hexp : star v ⬝ᵥ P.mulVec v =
        star (v 0) * (P 0 0 * v 0 + P 0 1 * v 1) +
          star (v 1) * (P 1 0 * v 0 + P 1 1 * v 1) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hexp, hP00, hP11, h10]
    change (star (v 0) * ((p₀ : ℂ) * v 0 + P 0 1 * v 1) +
      star (v 1) * (star (P 0 1) * v 0 + (p₁ : ℂ) * v 1)).re = _
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    field_simp [hp₀_ne]
    ring
  rw [hquad_re]
  have hcoef2 : 0 < (p₀ * p₁ - Complex.normSq (P 0 1)) * p₀⁻¹ :=
    mul_pos hdet (inv_pos.mpr h00)
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro hv0
      apply hv; ext i; fin_cases i
      · exact hv0
      · exact hv1
    have hns1 : Complex.normSq (v 1) = 0 := by simp [hv1]
    have hns0 : 0 < Complex.normSq (v 0 + ((p₀⁻¹ : ℝ) : ℂ) * P 0 1 * v 1) := by
      rw [hv1, mul_zero, add_zero]
      exact Complex.normSq_pos.mpr hv0
    nlinarith
  · have hns1 : 0 < Complex.normSq (v 1) := Complex.normSq_pos.mpr hv1
    have hns0 : 0 ≤ Complex.normSq (v 0 + ((p₀⁻¹ : ℝ) : ℂ) * P 0 1 * v 1) :=
      Complex.normSq_nonneg _
    nlinarith

/-- Any `2 × 2` complex matrix `M` whose numerical range avoids `0` (`∀ u ≠ 0, star u ⬝ᵥ M u ≠ 0`)
admits a nonzero phase/scale multiplier `z₀ : ℂ` whose Hermitian part `z₀ • M + star z₀ • Mᴴ` is
strictly positive definite. -/
private theorem exists_posDef_herm_of_twoByTwo_numRange_ne_zero
    {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hNR : ∀ u : Fin 2 → ℂ, u ≠ 0 → star u ⬝ᵥ M.mulVec u ≠ 0) :
    ∃ z₀ : ℂ, z₀ ≠ 0 ∧
      let P := z₀ • M + star z₀ • Mᴴ
      P.IsHermitian ∧ ∀ u : Fin 2 → ℂ, u ≠ 0 → 0 < (star u ⬝ᵥ P.mulVec u).re := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hex_eig : ∃ (ev₁ : ℂ) (u₀ : Fin 2 → ℂ), u₀ ≠ 0 ∧ M.mulVec u₀ = ev₁ • u₀ := by
    by_cases h01 : M 0 1 = 0
    · refine ⟨M 1 1, Pi.single 1 1, fun h => one_ne_zero (congrFun h 1), ?_⟩
      ext i; rcases hfin2 i with rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
    · let tr : ℂ := M 0 0 + M 1 1
      let dt : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0
      obtain ⟨s, hs⟩ := exists_sq_eq_complex (tr * tr - 4 * dt)
      obtain ⟨ev₁, hev₁⟩ : ∃ ev₁ : ℂ, 2 * ev₁ = tr + s :=
        ⟨(tr + s) * (2 : ℂ)⁻¹, by rw [mul_comm (2 : ℂ), mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]⟩
      let u₀ : Fin 2 → ℂ := fun i => if i = 0 then M 0 1 else ev₁ - M 0 0
      have hu₀ : u₀ ≠ 0 := fun h => h01 (congrFun h 0)
      have hchar : (M 0 0 - ev₁) * (M 1 1 - ev₁) - M 0 1 * M 1 0 = 0 := by
        have h4 : (4 : ℂ) * ((M 0 0 - ev₁) * (M 1 1 - ev₁) - M 0 1 * M 1 0) = 0 := by
          have h1 : (2 * ev₁ - tr) * (2 * ev₁ - tr) = s * s := by
            have h2 : 2 * ev₁ - tr = s := by linear_combination hev₁
            rw [h2]
          dsimp [tr, dt] at hs h1
          linear_combination h1 + hs
        exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
      refine ⟨ev₁, u₀, hu₀, ?_⟩
      ext i; rcases hfin2 i with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u₀, Fin.isValue, ↓reduceIte,
          one_ne_zero, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u₀, Fin.isValue, ↓reduceIte,
          one_ne_zero, Pi.smul_apply, smul_eq_mul]
        linear_combination -hchar
  obtain ⟨ev₁, u₀, hu₀_ne, hu₀_eig⟩ := hex_eig
  -- Step 2: Build unitary `U` whose first column is normalized `u₀`, triangularizing `M`.
  let s₀ : ℝ := Complex.normSq (u₀ 0) + Complex.normSq (u₀ 1)
  have hs₀_pos : 0 < s₀ := by
    by_contra hle
    have h0 : Complex.normSq (u₀ 0) = 0 := by
      linarith [Complex.normSq_nonneg (u₀ 0), Complex.normSq_nonneg (u₀ 1)]
    have h1 : Complex.normSq (u₀ 1) = 0 := by
      linarith [Complex.normSq_nonneg (u₀ 0), Complex.normSq_nonneg (u₀ 1)]
    apply hu₀_ne; ext i; rcases hfin2 i with rfl | rfl
    · exact Complex.normSq_eq_zero.mp h0
    · exact Complex.normSq_eq_zero.mp h1
  let n₀ : ℝ := Real.sqrt s₀
  have hn₀_pos : 0 < n₀ := Real.sqrt_pos.mpr hs₀_pos
  have hn₀_ne : (n₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn₀_pos)
  let q : Fin 2 → ℂ := ((n₀ : ℂ)⁻¹) • u₀
  have hq_norm : star (q 0) * q 0 + star (q 1) * q 1 = 1 := by
    have hns_c : ∀ w : ℂ, star w * w = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have h1 : star (q 0) * q 0 + star (q 1) * q 1 =
        ((n₀ : ℂ)⁻¹ * (n₀ : ℂ)⁻¹) * (star (u₀ 0) * u₀ 0 + star (u₀ 1) * u₀ 1) := by
      have hsn : star ((n₀ : ℂ)⁻¹) = (n₀ : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      change star ((n₀ : ℂ)⁻¹ * u₀ 0) * ((n₀ : ℂ)⁻¹ * u₀ 0) +
        star ((n₀ : ℂ)⁻¹ * u₀ 1) * ((n₀ : ℂ)⁻¹ * u₀ 1) = _
      rw [star_mul', star_mul', hsn]
      ring
    rw [h1, hns_c (u₀ 0), hns_c (u₀ 1)]
    have hn2 : (n₀ : ℂ) * (n₀ : ℂ) = (s₀ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (le_of_lt hs₀_pos)
    have hsc : ((Complex.normSq (u₀ 0) : ℝ) : ℂ) + ((Complex.normSq (u₀ 1) : ℝ) : ℂ) = (s₀ : ℂ) :=
      (Complex.ofReal_add _ _).symm
    rw [hsc, ← hn2, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hn₀_ne hn₀_ne)]
  let U₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b =>
    if b = 0 then q a else (if a = 0 then -star (q 1) else star (q 0))
  have hU₁L : U₁ᴴ * U₁ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
    · simp only [U₁, Matrix.of_apply, Fin.isValue, ↓reduceIte]; exact hq_norm
    · simp only [U₁, Matrix.of_apply, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]; ring
    · simp only [U₁, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
        star_neg, star_star]; ring
    · simp only [U₁, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, star_neg, star_star]
      linear_combination hq_norm
  have hU₁R : U₁ * U₁ᴴ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
    · simp only [U₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, star_neg, star_star]
      linear_combination hq_norm
    · simp only [U₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
        star_star]; ring
    · simp only [U₁, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
        star_neg, star_star]; ring
    · simp only [U₁, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, star_star]
      linear_combination hq_norm
  have hMq : M.mulVec q = ev₁ • q := by
    dsimp [q]
    rw [Matrix.mulVec_smul, hu₀_eig, smul_comm]
  have hev₁_ne : ev₁ ≠ 0 := by
    have hq_ne : q ≠ 0 := by
      intro h0; apply hu₀_ne
      ext i
      have hi := congrFun h0 i
      dsimp [q] at hi
      exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hn₀_ne)
    have hnr_q := hNR q hq_ne
    have hqq : star q ⬝ᵥ q = 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hq_norm
    rw [hMq, dotProduct_smul, hqq, smul_eq_mul, mul_one] at hnr_q
    exact hnr_q
  -- Rotate column 1 by a unit complex phase so the `(0, 1)` entry of `ev₁⁻¹ • (Uᴴ * M * U)` is `r ≥ 0`.
  let T₀ : Matrix (Fin 2) (Fin 2) ℂ := (ev₁⁻¹ : ℂ) • (U₁ᴴ * M * U₁)
  have hT₀_00 : T₀ 0 0 = 1 := by
    have h1 : (U₁ᴴ * M * U₁) 0 0 = star q ⬝ᵥ M.mulVec q := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, U₁]
      ring
    change ev₁⁻¹ * (U₁ᴴ * M * U₁) 0 0 = 1
    rw [h1, hMq, dotProduct_smul, smul_eq_mul]
    have hqq : star q ⬝ᵥ q = 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hq_norm
    rw [hqq, mul_one, inv_mul_cancel₀ hev₁_ne]
  have hT₀_10 : T₀ 1 0 = 0 := by
    have h1 : (U₁ᴴ * M * U₁) 1 0 = (-q 1) * (M.mulVec q 0) + (q 0) * (M.mulVec q 1) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, U₁]
      ring
    change ev₁⁻¹ * (U₁ᴴ * M * U₁) 1 0 = 0
    rw [h1, hMq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  let γ : ℂ := T₀ 0 1
  let r : ℝ := Real.sqrt (Complex.normSq γ)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  let ph : ℂ := if γ = 0 then 1 else star γ * ((r : ℂ)⁻¹)
  have hph_norm : star ph * ph = 1 := by
    dsimp [ph]
    split_ifs with hγ0
    · simp
    · have hr_pos : 0 < r := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hγ0)
      have hr_cne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hr2 : (r : ℂ) * (r : ℂ) = ((Complex.normSq γ : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg γ)
      have hg : γ * (starRingEnd ℂ) γ = ((Complex.normSq γ : ℝ) : ℂ) := Complex.mul_conj γ
      simp only [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
      calc
        (γ * (r : ℂ)⁻¹) * ((starRingEnd ℂ) γ * (r : ℂ)⁻¹)
            = (γ * (starRingEnd ℂ) γ) * ((r : ℂ) * (r : ℂ))⁻¹ := by rw [mul_inv]; ring
        _ = 1 := by rw [hg, ← hr2, mul_inv_cancel₀ (mul_ne_zero hr_cne hr_cne)]
  have hγ_ph : γ * ph = (r : ℂ) := by
    dsimp [ph]
    split_ifs with hγ0
    · simp [r, hγ0]
    · have hr_pos : 0 < r := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hγ0)
      have hr_cne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      have hr2 : (r : ℂ) * (r : ℂ) = ((Complex.normSq γ : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg γ)
      have hg : γ * (starRingEnd ℂ) γ = ((Complex.normSq γ : ℝ) : ℂ) := Complex.mul_conj γ
      change γ * ((starRingEnd ℂ) γ * (r : ℂ)⁻¹) = (r : ℂ)
      rw [← mul_assoc, hg, ← hr2, mul_assoc, mul_inv_cancel₀ hr_cne, mul_one]
  let D_ph : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i => if i = 0 then 1 else ph
  have hDD_R : D_ph * D_phᴴ = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · simp [D_ph]
    · simp [D_ph]
    · simp [D_ph]
    · simp only [D_ph, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, star_zero, zero_mul, zero_add]
      rw [mul_comm]; exact hph_norm
  have hDD_L : D_phᴴ * D_ph = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · simp [D_ph]
    · simp [D_ph]
    · simp [D_ph]
    · simp only [D_ph, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, star_zero, zero_mul, zero_add]
      exact hph_norm
  let U : Matrix (Fin 2) (Fin 2) ℂ := U₁ * D_ph
  have hU_R : U * Uᴴ = 1 := by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U₁, hDD_R,
      Matrix.mul_one, hU₁R]
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := (ev₁⁻¹ : ℂ) • (Uᴴ * M * U)
  have hM₁_eq : M₁ = D_phᴴ * T₀ * D_ph := by
    ext i j
    simp only [M₁, U, T₀, Matrix.conjTranspose_mul, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul]
    ring
  have hM₁_00 : M₁ 0 0 = 1 := by
    rw [hM₁_eq]; simp [D_ph, Matrix.mul_apply, Fin.sum_univ_two, hT₀_00]
  have hM₁_10 : M₁ 1 0 = 0 := by
    rw [hM₁_eq]; simp [D_ph, Matrix.mul_apply, Fin.sum_univ_two, hT₀_10]
  have hM₁_01 : M₁ 0 1 = (r : ℂ) := by
    rw [hM₁_eq]
    have h1 : (D_phᴴ * T₀ * D_ph) 0 1 = γ * ph := by
      simp [D_ph, Matrix.mul_apply, Fin.sum_univ_two, γ]
    rw [h1, hγ_ph]
  let a : ℝ := (M₁ 1 1).re
  let b : ℝ := (M₁ 1 1).im
  have hM₁_11 : M₁ 1 1 = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im (M₁ 1 1)).symm
  have hNR₁ : ∀ v : Fin 2 → ℂ, v ≠ 0 → star v ⬝ᵥ M₁.mulVec v ≠ 0 := by
    intro v hv
    have hUv_ne : U.mulVec v ≠ 0 := by
      intro h0; apply hv
      have hUL : Uᴴ * U = 1 := by
        dsimp [U]
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D_phᴴ, hU₁L,
          Matrix.mul_one, hDD_L]
      calc
        v = (Uᴴ * U).mulVec v := by rw [hUL, Matrix.one_mulVec]
        _ = Uᴴ.mulVec (U.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hdot_eq : star v ⬝ᵥ M₁.mulVec v = ev₁⁻¹ * (star (U.mulVec v) ⬝ᵥ M.mulVec (U.mulVec v)) := by
      dsimp [M₁]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Pi.star_apply, star_add, star_mul']
      ring
    rw [hdot_eq]
    exact mul_ne_zero (inv_ne_zero hev₁_ne) (hNR (U.mulVec v) hUv_ne)
  have hM₁_quad : ∀ v : Fin 2 → ℂ,
      star v ⬝ᵥ M₁.mulVec v =
        star (v 0) * v 0 + (r : ℂ) * star (v 0) * v 1 +
          ((a : ℂ) + (b : ℂ) * Complex.I) * star (v 1) * v 1 := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      hM₁_00, hM₁_01, hM₁_10, hM₁_11]
    ring
  -- Step 3: Construct `z` with `(z • M₁ + star z • M₁ᴴ)` strictly positive definite.
  have hex_z : ∃ z : ℂ, z ≠ 0 ∧
      let P₁ := z • M₁ + star z • M₁ᴴ
      P₁.IsHermitian ∧ ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ P₁.mulVec v).re := by
    have hHerm_gen : ∀ z : ℂ, (z • M₁ + star z • M₁ᴴ).IsHermitian := by
      intro z
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        star_add, star_mul', star_star]
      ring
    by_cases hb : b = 0
    · refine ⟨1, one_ne_zero, hHerm_gen 1, ?_⟩
      have hdisc : r ^ 2 < 4 * a := by
        by_contra hge
        have hnn : 0 ≤ r ^ 2 - 4 * a := by linarith
        let x₁ : ℝ := (-r + Real.sqrt (r ^ 2 - 4 * a)) / 2
        have hx_eq : x₁ * x₁ + r * x₁ + a = 0 := by
          have hsq : (Real.sqrt (r ^ 2 - 4 * a)) ^ 2 = r ^ 2 - 4 * a := Real.sq_sqrt hnn
          dsimp [x₁]; nlinarith
        let v : Fin 2 → ℂ := ![(x₁ : ℂ), 1]
        have hv_ne : v ≠ 0 := fun h => one_ne_zero (congrFun h 1)
        apply hNR₁ v hv_ne
        rw [hM₁_quad]
        have hv0 : v 0 = (x₁ : ℂ) := rfl
        have hv1 : v 1 = 1 := rfl
        rw [hv0, hv1]
        simp only [Complex.star_def, Complex.conj_ofReal, map_one, hb, Complex.ofReal_zero,
          zero_mul, add_zero, mul_one]
        exact_mod_cast hx_eq
      apply posDef_twoByTwo_of_diag_and_det (hHerm_gen 1)
      · simp [hM₁_00]
      · have h00 : (((1 : ℂ) • M₁ + star (1 : ℂ) • M₁ᴴ) 0 0).re = 2 := by
          simp [hM₁_00]; norm_num
        have h11 : (((1 : ℂ) • M₁ + star (1 : ℂ) • M₁ᴴ) 1 1).re = 2 * a := by
          simp [hM₁_11, hb]; ring
        have h01 : (((1 : ℂ) • M₁ + star (1 : ℂ) • M₁ᴴ) 0 1) = (r : ℂ) := by
          simp [hM₁_01, hM₁_10]
        rw [h00, h11, h01, Complex.normSq_ofReal]
        nlinarith
    · by_cases hr0 : r = 0
      · let t : ℝ := (1 - a) / b
        let z : ℂ := 1 - (t : ℂ) * Complex.I
        have hz_ne : z ≠ 0 := by
          intro h0
          have him := congrArg Complex.re h0
          simp [z] at him
        refine ⟨z, hz_ne, hHerm_gen z, ?_⟩
        apply posDef_twoByTwo_of_diag_and_det (hHerm_gen z)
        · simp [z, hM₁_00]
        · have h00 : ((z • M₁ + star z • M₁ᴴ) 0 0).re = 2 := by simp [z, hM₁_00]; norm_num
          have h11 : ((z • M₁ + star z • M₁ᴴ) 1 1).re = 2 * (a + b * t) := by
            simp [z, hM₁_11]; ring
          have h01 : ((z • M₁ + star z • M₁ᴴ) 0 1) = 0 := by
            simp [z, hM₁_01, hM₁_10, hr0]
          have habt : a + b * t = 1 := by
            dsimp [t]; field_simp [hb]; ring
          rw [h00, h11, habt, h01, Complex.normSq_zero]
          norm_num
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        let t : ℝ := 2 * b / (r ^ 2)
        let z : ℂ := 1 - (t : ℂ) * Complex.I
        have hz_ne : z ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp [z] at hre
        have hΔ_pos : 0 < b ^ 2 / r ^ 2 + a - r ^ 2 / 4 := by
          by_contra hle
          have hΔ_le : b ^ 2 / r ^ 2 + a - r ^ 2 / 4 ≤ 0 := not_lt.mp hle
          have hb_abs_pos : 0 < |b| := abs_pos.mpr hb
          let A_q : ℝ := b ^ 2 / r ^ 2
          have hAq_pos : 0 < A_q := div_pos (sq_pos_of_ne_zero hb) (pow_pos hr_pos 2)
          have hdisc_q : 0 ≤ |b| ^ 2 - 4 * A_q * (A_q + a) := by
            have hid : |b| ^ 2 - 4 * A_q * (A_q + a) =
                -4 * A_q * (b ^ 2 / r ^ 2 + a - r ^ 2 / 4) := by
              dsimp [A_q]
              rw [sq_abs]
              field_simp [ne_of_gt hr_pos]
              ring
            rw [hid]
            nlinarith
          obtain ⟨sq_d, hsq_d⟩ : ∃ sq_d : ℝ, 0 ≤ sq_d ∧ sq_d ^ 2 = |b| ^ 2 - 4 * A_q * (A_q + a) :=
            ⟨Real.sqrt (|b| ^ 2 - 4 * A_q * (A_q + a)), Real.sqrt_nonneg _, Real.sq_sqrt hdisc_q⟩
          obtain ⟨u, hu_pos, hu_mul⟩ : ∃ u : ℝ, 0 < u ∧ (2 * A_q) * u = |b| + sq_d := by
            refine ⟨(|b| + sq_d) / (2 * A_q),
              div_pos (add_pos_of_pos_of_nonneg hb_abs_pos hsq_d.1) (by linarith), ?_⟩
            field_simp [ne_of_gt hAq_pos]
          have hu_eq : A_q * u ^ 2 - |b| * u + (A_q + a) = 0 := by
            have h4A : (4 * A_q) * (A_q * u ^ 2 - |b| * u + (A_q + a)) = 0 := by
              linear_combination (2 * A_q * u - |b| + sq_d) * hu_mul + hsq_d.2
            exact (mul_eq_zero.mp h4A).resolve_left (ne_of_gt (by linarith))
          obtain ⟨den, hden_pos, hden_sq⟩ : ∃ den : ℝ, 0 < den ∧ den ^ 2 = 1 + u ^ 2 :=
            ⟨Real.sqrt (1 + u ^ 2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
          let sgn : ℝ := if 0 < b then 1 else -1
          have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          have hsgn_b : b * sgn = |b| := by
            dsimp [sgn]
            split_ifs with hbp
            · rw [mul_one, abs_of_pos hbp]
            · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb
              rw [mul_neg_one, abs_of_neg hbn]
          let s_v : ℝ := sgn / den
          let c_v : ℝ := u / den
          have hs_ne : s_v ≠ 0 := by
            dsimp [s_v]
            refine div_ne_zero ?_ (ne_of_gt hden_pos)
            dsimp [sgn]; split_ifs <;> norm_num
          have hcs_sq : c_v ^ 2 + s_v ^ 2 = 1 := by
            calc
              c_v ^ 2 + s_v ^ 2 = (u ^ 2 + sgn ^ 2) / (den ^ 2) := by
                dsimp [c_v, s_v]; rw [div_pow, div_pow, add_div]
              _ = 1 := by
                rw [hsgn_sq, hden_sq, add_comm (u ^ 2), div_self (ne_of_gt (by positivity))]
          let x_v : ℝ := -(b * sgn) * den / r
          have hrs_x : r * x_v * s_v = -b := by
            calc
              r * x_v * s_v = -(b * (sgn ^ 2)) * (r * den) / (r * den) := by
                dsimp [x_v, s_v]; ring
              _ = -(b * (sgn ^ 2)) := by
                rw [mul_div_cancel_right₀ _ (ne_of_gt (mul_pos hr_pos hden_pos))]
              _ = -b := by rw [hsgn_sq, mul_one]
          let v : Fin 2 → ℂ := ![(x_v : ℂ), (c_v : ℂ) + (s_v : ℂ) * Complex.I]
          have hv_ne : v ≠ 0 := by
            intro h0
            have him := congrArg Complex.im (congrFun h0 1)
            simp [v] at him
            exact hs_ne him
          apply hNR₁ v hv_ne
          rw [hM₁_quad]
          have hv0 : v 0 = (x_v : ℂ) := rfl
          have hv1 : v 1 = (c_v : ℂ) + (s_v : ℂ) * Complex.I := rfl
          rw [hv0, hv1]
          have hre_part : x_v ^ 2 + r * x_v * c_v + a * (c_v ^ 2 + s_v ^ 2) = 0 := by
            rw [hcs_sq, mul_one]
            have hrc : r * x_v * c_v = -|b| * u := by
              dsimp [x_v, c_v]
              rw [hsgn_b]
              field_simp [ne_of_gt hr_pos, ne_of_gt hden_pos]
            have hx2 : x_v ^ 2 = A_q * (1 + u ^ 2) := by
              dsimp [x_v, A_q]
              rw [hsgn_b, div_pow, mul_pow, neg_sq, sq_abs, hden_sq]
              ring
            rw [hx2, hrc]
            linarith [hu_eq]
          have him_part : r * x_v * s_v + b * (c_v ^ 2 + s_v ^ 2) = 0 := by
            rw [hcs_sq, mul_one, hrs_x]; ring
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
              Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re]
            linarith [hre_part]
          · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
              Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im]
            linarith [him_part]
        refine ⟨z, hz_ne, hHerm_gen z, ?_⟩
        apply posDef_twoByTwo_of_diag_and_det (hHerm_gen z)
        · simp [z, hM₁_00]
        · have h00 : ((z • M₁ + star z • M₁ᴴ) 0 0).re = 2 := by simp [z, hM₁_00]; norm_num
          have h11 : ((z • M₁ + star z • M₁ᴴ) 1 1).re = 2 * (a + b * t) := by
            simp [z, hM₁_11]; ring
          have h01 : ((z • M₁ + star z • M₁ᴴ) 0 1) = z * (r : ℂ) := by
            simp [z, hM₁_01, hM₁_10]
          have hns01 : Complex.normSq (z * (r : ℂ)) = (1 + t ^ 2) * r ^ 2 := by
            rw [Complex.normSq_mul, Complex.normSq_ofReal]
            have hnz : Complex.normSq z = 1 + t ^ 2 := by
              dsimp [z]; simp [Complex.normSq_apply]; ring
            rw [hnz]; ring
          rw [h00, h11, h01, hns01]
          have hdet_eq : 2 * (2 * (a + b * t)) - (1 + t ^ 2) * r ^ 2 =
              4 * (b ^ 2 / r ^ 2 + a - r ^ 2 / 4) := by
            dsimp [t]
            field_simp [ne_of_gt hr_pos]
            ring
          rw [hdet_eq]
          linarith
  obtain ⟨z, hz_ne, hP₁_herm, hP₁_pos⟩ := hex_z
  let z₀ : ℂ := z * ev₁⁻¹
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero hz_ne (inv_ne_zero hev₁_ne)
  let P : Matrix (Fin 2) (Fin 2) ℂ := z₀ • M + star z₀ • Mᴴ
  have hP_herm : P.IsHermitian := by
    ext i j
    simp only [P, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      star_add, star_mul', star_star]
    ring
  refine ⟨z₀, hz₀_ne, hP_herm, fun u hu => ?_⟩
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := z • M₁ + star z • M₁ᴴ
  have hP_rel : Uᴴ * P * U = P₁ := by
    ext i j
    simp only [P, P₁, M₁, z₀, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, smul_eq_mul, star_mul', star_add, star_star]
    ring
  have hUu_ne : Uᴴ.mulVec u ≠ 0 := by
    intro h0; apply hu
    calc
      u = (U * Uᴴ).mulVec u := by rw [hU_R, Matrix.one_mulVec]
      _ = U.mulVec (Uᴴ.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad_eq : star u ⬝ᵥ P.mulVec u = star (Uᴴ.mulVec u) ⬝ᵥ P₁.mulVec (Uᴴ.mulVec u) := by
    rw [← hP_rel]
    have hUHu : U * Uᴴ = 1 := hU_R
    calc
      star u ⬝ᵥ P.mulVec u
          = star u ⬝ᵥ ((U * Uᴴ) * P * (U * Uᴴ)).mulVec u := by
            rw [hUHu, Matrix.one_mul, Matrix.mul_one]
      _ = star (Uᴴ.mulVec u) ⬝ᵥ (Uᴴ * P * U).mulVec (Uᴴ.mulVec u) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star]
            ring
  rw [hquad_eq]
  exact hP₁_pos (Uᴴ.mulVec u) hUu_ne

/-- Congruence diagonalization of a `2 × 2` matrix `z₀ • M` whose Hermitian part
`P = z₀ • M + star z₀ • Mᴴ` is strictly positive definite onto a unit-modulus diagonal
`Matrix.diagonal ![z₁, z₂]` with `0 < z₁.re` and `0 < z₂.re`. -/
private theorem exists_congruence_diag_unit_of_posDef_hermPart
    {M : Matrix (Fin 2) (Fin 2) ℂ} {z₀ : ℂ}
    (hP_herm : (z₀ • M + star z₀ • Mᴴ).IsHermitian)
    (hP_pos : ∀ u : Fin 2 → ℂ, u ≠ 0 →
      0 < (star u ⬝ᵥ (z₀ • M + star z₀ • Mᴴ).mulVec u).re) :
    ∃ (X X_inv : Matrix (Fin 2) (Fin 2) ℂ) (z₁ z₂ : ℂ),
      X_inv * X = 1 ∧ X * X_inv = 1 ∧
        Complex.normSq z₁ = 1 ∧ Complex.normSq z₂ = 1 ∧
        0 < z₁.re ∧ 0 < z₂.re ∧
        Xᴴ * (z₀ • M) * X = Matrix.diagonal fun i => if i = 0 then z₁ else z₂ := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := z₀ • M + star z₀ • Mᴴ
  have hPh : P.IsHermitian := hP_herm
  let U_P : Matrix (Fin 2) (Fin 2) ℂ := (hPh.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hUP_R : U_P * U_Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hPh.eigenvectorUnitary.2
  have hUP_L : U_Pᴴ * U_P = 1 := Matrix.mem_unitaryGroup_iff'.mp hPh.eigenvectorUnitary.2
  have hP_spec : P = U_P * Matrix.diagonal (fun a => (hPh.eigenvalues a : ℂ)) * U_Pᴴ :=
    hPh.spectral_theorem
  have hUP_diag : U_Pᴴ * P * U_P = Matrix.diagonal (fun a => (hPh.eigenvalues a : ℂ)) := by
    have h1 : U_Pᴴ * (U_P * Matrix.diagonal (fun a => (hPh.eigenvalues a : ℂ)) * U_Pᴴ) * U_P =
        (U_Pᴴ * U_P) * Matrix.diagonal (fun a => (hPh.eigenvalues a : ℂ)) * (U_Pᴴ * U_P) := by
      simp only [Matrix.mul_assoc]
    calc
      U_Pᴴ * P * U_P =
          U_Pᴴ * (U_P * Matrix.diagonal (fun a => (hPh.eigenvalues a : ℂ)) * U_Pᴴ) * U_P :=
        congrArg (fun Q => U_Pᴴ * Q * U_P) hP_spec
      _ = _ := by rw [h1, hUP_L, Matrix.one_mul, Matrix.mul_one]
  have hev_pos : ∀ a : Fin 2, 0 < hPh.eigenvalues a := by
    intro a
    let e_a : Fin 2 → ℂ := Pi.single a 1
    let u_a : Fin 2 → ℂ := U_P.mulVec e_a
    have hua_ne : u_a ≠ 0 := by
      intro h0
      have h1 : U_Pᴴ.mulVec u_a = e_a := by
        dsimp [u_a]; rw [Matrix.mulVec_mulVec, hUP_L, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      have h2 := congrFun h1.symm a
      simp [e_a] at h2
    have hpos := hP_pos u_a hua_ne
    have hval : star u_a ⬝ᵥ P.mulVec u_a = (hPh.eigenvalues a : ℂ) := by
      have h1 : star u_a ⬝ᵥ P.mulVec u_a = star e_a ⬝ᵥ (U_Pᴴ * P * U_P).mulVec e_a := by
        dsimp [u_a]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Pi.star_apply, star_add, star_mul']
        ring
      rw [h1, hUP_diag]
      fin_cases a <;> simp [e_a, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hval, Complex.ofReal_re] at hpos
    exact hpos
  have hdiag_herm : ∀ f : Fin 2 → ℝ,
      (Matrix.diagonal (fun a => (f a : ℂ)))ᴴ = Matrix.diagonal (fun a => (f a : ℂ)) := by
    intro f; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let d₁ : Fin 2 → ℝ := fun a => Real.sqrt (2 / hPh.eigenvalues a)
  let d₁_inv : Fin 2 → ℝ := fun a => Real.sqrt (hPh.eigenvalues a / 2)
  have hd₁_mul : ∀ a : Fin 2, d₁_inv a * d₁ a = 1 := by
    intro a
    dsimp [d₁, d₁_inv]
    have hp1 : 0 ≤ hPh.eigenvalues a / 2 := div_nonneg (le_of_lt (hev_pos a)) (by norm_num)
    rw [← Real.sqrt_mul hp1]
    have hcancel : (hPh.eigenvalues a / 2) * (2 / hPh.eigenvalues a) = 1 := by
      field_simp [ne_of_gt (hev_pos a)]
    rw [hcancel, Real.sqrt_one]
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := U_P * Matrix.diagonal (fun a => (d₁ a : ℂ))
  let X₁_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun a => (d₁_inv a : ℂ)) * U_Pᴴ
  have hX₁_L : X₁_inv * X₁ = 1 := by
    dsimp [X₁, X₁_inv]
    calc
      Matrix.diagonal (fun a => (d₁_inv a : ℂ)) * U_Pᴴ *
          (U_P * Matrix.diagonal (fun a => (d₁ a : ℂ)))
          = Matrix.diagonal (fun a => (d₁_inv a : ℂ)) * (U_Pᴴ * U_P) *
              Matrix.diagonal (fun a => (d₁ a : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (d₁_inv a : ℂ) * (d₁ a : ℂ)) := by
            rw [hUP_L, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun a => (d₁_inv a : ℂ) * (d₁ a : ℂ)) = fun _ => (1 : ℂ) := by
              funext a; exact_mod_cast hd₁_mul a
            rw [h1, Matrix.diagonal_one]
  have hX₁_R : X₁ * X₁_inv = 1 := by
    dsimp [X₁, X₁_inv]
    calc
      U_P * Matrix.diagonal (fun a => (d₁ a : ℂ)) *
          (Matrix.diagonal (fun a => (d₁_inv a : ℂ)) * U_Pᴴ)
          = U_P * (Matrix.diagonal (fun a => (d₁ a : ℂ)) *
              Matrix.diagonal (fun a => (d₁_inv a : ℂ))) * U_Pᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U_P * (1 : Matrix (Fin 2) (Fin 2) ℂ) * U_Pᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun a => (d₁ a : ℂ) * (d₁_inv a : ℂ)) = fun _ => (1 : ℂ) := by
              funext a; rw [mul_comm]; exact_mod_cast hd₁_mul a
            rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUP_R]
  have hX₁_P : X₁ᴴ * P * X₁ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [X₁]
    rw [Matrix.conjTranspose_mul, hdiag_herm d₁]
    calc
      Matrix.diagonal (fun a => (d₁ a : ℂ)) * U_Pᴴ * P *
          (U_P * Matrix.diagonal (fun a => (d₁ a : ℂ)))
          = Matrix.diagonal (fun a => (d₁ a : ℂ)) * (U_Pᴴ * P * U_P) *
              Matrix.diagonal (fun a => (d₁ a : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (d₁ a : ℂ) * (hPh.eigenvalues a : ℂ) * (d₁ a : ℂ)) := by
            rw [hUP_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      _ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            have h2 : (fun a => (d₁ a : ℂ) * (hPh.eigenvalues a : ℂ) * (d₁ a : ℂ)) =
                fun _ => (2 : ℂ) := by
              funext a
              have hr : d₁ a * hPh.eigenvalues a * d₁ a = 2 := by
                have hsq : d₁ a * d₁ a = 2 / hPh.eigenvalues a :=
                  Real.mul_self_sqrt (div_nonneg (by norm_num) (le_of_lt (hev_pos a)))
                calc
                  d₁ a * hPh.eigenvalues a * d₁ a = (d₁ a * d₁ a) * hPh.eigenvalues a := by ring
                  _ = 2 := by rw [hsq, div_mul_cancel₀ _ (ne_of_gt (hev_pos a))]
              exact_mod_cast hr
            rw [h2]
            ext i j; by_cases hij : i = j <;> simp [hij]
  let N₁ : Matrix (Fin 2) (Fin 2) ℂ := X₁ᴴ * (z₀ • M) * X₁
  have hN₁_add : N₁ + N₁ᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← hX₁_P]
    ext i j
    simp only [N₁, P, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, smul_eq_mul, star_add, star_mul', star_star]
    ring
  let S₁ : Matrix (Fin 2) (Fin 2) ℂ := (-(Complex.I * (2 : ℂ)⁻¹)) • (N₁ - N₁ᴴ)
  have hS₁_herm : S₁.IsHermitian := by
    ext i j
    simp only [S₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_neg, star_sub, star_star, star_inv₀]
    have hI : star Complex.I = -Complex.I := by simp
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [hI, h2]
    ring
  have hN₁_decomp : N₁ = (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • S₁ := by
    ext i j
    have hsum := congrFun (congrFun hN₁_add i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsum
    simp only [S₁, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI2 : Complex.I * (-Complex.I) = 1 := by simp
    calc
      N₁ i j = (2 : ℂ)⁻¹ * (N₁ i j + N₁ᴴ i j) + (2 : ℂ)⁻¹ * (N₁ i j - N₁ᴴ i j) := by
        field_simp [two_ne_zero]; ring
      _ = (2 : ℂ)⁻¹ * (2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) +
            Complex.I * (-(Complex.I * (2 : ℂ)⁻¹) * (N₁ i j - N₁ᴴ i j)) := by
        rw [hsum]
        congr 1
        linear_combination (2 : ℂ)⁻¹ * (N₁ i j - N₁ᴴ i j) * hI2.symm
      _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
            Complex.I * (-(Complex.I * (2 : ℂ)⁻¹) * (N₁ i j - N₁ᴴ i j)) := by
        rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  let U_S : Matrix (Fin 2) (Fin 2) ℂ := (hS₁_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hUS_R : U_S * U_Sᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS₁_herm.eigenvectorUnitary.2
  have hUS_L : U_Sᴴ * U_S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS₁_herm.eigenvectorUnitary.2
  have hS₁_spec : S₁ = U_S * Matrix.diagonal (fun a => (hS₁_herm.eigenvalues a : ℂ)) * U_Sᴴ :=
    hS₁_herm.spectral_theorem
  have hUS_diag : U_Sᴴ * S₁ * U_S =
      Matrix.diagonal (fun a => (hS₁_herm.eigenvalues a : ℂ)) := by
    have h1 : U_Sᴴ * (U_S * Matrix.diagonal (fun a => (hS₁_herm.eigenvalues a : ℂ)) * U_Sᴴ) * U_S =
        (U_Sᴴ * U_S) * Matrix.diagonal (fun a => (hS₁_herm.eigenvalues a : ℂ)) * (U_Sᴴ * U_S) := by
      simp only [Matrix.mul_assoc]
    calc
      U_Sᴴ * S₁ * U_S =
          U_Sᴴ * (U_S * Matrix.diagonal (fun a => (hS₁_herm.eigenvalues a : ℂ)) * U_Sᴴ) * U_S :=
        congrArg (fun Q => U_Sᴴ * Q * U_S) hS₁_spec
      _ = _ := by rw [h1, hUS_L, Matrix.one_mul, Matrix.mul_one]
  let μ : Fin 2 → ℝ := hS₁_herm.eigenvalues
  let rad : Fin 2 → ℝ := fun a => Real.sqrt (1 + (μ a) ^ 2)
  have hrad_pos : ∀ a : Fin 2, 0 < rad a := fun a => Real.sqrt_pos.mpr (by positivity)
  let d₂ : Fin 2 → ℝ := fun a => (Real.sqrt (rad a))⁻¹
  let d₂_inv : Fin 2 → ℝ := fun a => Real.sqrt (rad a)
  have hd₂_mul : ∀ a : Fin 2, d₂_inv a * d₂ a = 1 := fun a =>
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hrad_pos a)))
  let D₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun a => (d₂ a : ℂ))
  let D₂_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun a => (d₂_inv a : ℂ))
  have hD₂_L : D₂_inv * D₂ = 1 := by
    dsimp [D₂, D₂_inv]
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun a => (d₂_inv a : ℂ) * (d₂ a : ℂ)) = fun _ => (1 : ℂ) := by
      funext a; exact_mod_cast hd₂_mul a
    rw [h1, Matrix.diagonal_one]
  have hD₂_R : D₂ * D₂_inv = 1 := by
    dsimp [D₂, D₂_inv]
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun a => (d₂ a : ℂ) * (d₂_inv a : ℂ)) = fun _ => (1 : ℂ) := by
      funext a; rw [mul_comm]; exact_mod_cast hd₂_mul a
    rw [h1, Matrix.diagonal_one]
  let X : Matrix (Fin 2) (Fin 2) ℂ := X₁ * U_S * D₂
  let X_inv : Matrix (Fin 2) (Fin 2) ℂ := D₂_inv * U_Sᴴ * X₁_inv
  have hX_L : X_inv * X = 1 := by
    dsimp [X, X_inv]
    calc
      (D₂_inv * U_Sᴴ * X₁_inv) * (X₁ * U_S * D₂)
          = D₂_inv * (U_Sᴴ * (X₁_inv * X₁) * U_S) * D₂ := by simp only [Matrix.mul_assoc]
      _ = D₂_inv * D₂ := by rw [hX₁_L, Matrix.mul_one, hUS_L, Matrix.mul_one]
      _ = 1 := hD₂_L
  have hX_R : X * X_inv = 1 := by
    dsimp [X, X_inv]
    calc
      (X₁ * U_S * D₂) * (D₂_inv * U_Sᴴ * X₁_inv)
          = X₁ * (U_S * (D₂ * D₂_inv) * U_Sᴴ) * X₁_inv := by simp only [Matrix.mul_assoc]
      _ = X₁ * X₁_inv := by rw [hD₂_R, Matrix.mul_one, hUS_R, Matrix.mul_one]
      _ = 1 := hX₁_R
  let z_u : Fin 2 → ℂ := fun a => (1 + (μ a : ℂ) * Complex.I) * (((rad a)⁻¹ : ℝ) : ℂ)
  have hz_ns : ∀ a : Fin 2, Complex.normSq (z_u a) = 1 := by
    intro a
    dsimp [z_u]
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (1 + (μ a : ℂ) * Complex.I) = 1 + (μ a) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    have h2 : (rad a)⁻¹ * (rad a)⁻¹ = (1 + (μ a) ^ 2)⁻¹ := by
      rw [← mul_inv]
      congr 1
      exact Real.mul_self_sqrt (by positivity)
    rw [h1, h2, mul_inv_cancel₀ (ne_of_gt (by positivity))]
  have hz_re : ∀ a : Fin 2, 0 < (z_u a).re := by
    intro a
    dsimp [z_u]
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
    have hp := inv_pos.mpr (hrad_pos a)
    linarith
  refine ⟨X, X_inv, z_u 0, z_u 1, hX_L, hX_R, hz_ns 0, hz_ns 1, hz_re 0, hz_re 1, ?_⟩
  have hUS_N₁ : U_Sᴴ * N₁ * U_S =
      Matrix.diagonal (fun a => 1 + (μ a : ℂ) * Complex.I) := by
    rw [hN₁_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUS_L,
      Matrix.mul_smul, Matrix.smul_mul, hUS_diag]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [μ, mul_comm Complex.I]
    · simp [hij]
  calc
    Xᴴ * (z₀ • M) * X = D₂ᴴ * (U_Sᴴ * N₁ * U_S) * D₂ := by
      dsimp [X, N₁]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun a => (d₂ a : ℂ) * (1 + (μ a : ℂ) * Complex.I) * (d₂ a : ℂ)) := by
      rw [hdiag_herm d₂, hUS_N₁]
      dsimp [D₂]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    _ = Matrix.diagonal (fun i => if i = 0 then z_u 0 else z_u 1) := by
      refine congr_arg Matrix.diagonal (funext fun a => ?_)
      have hd2_sq : (d₂ a : ℂ) * (d₂ a : ℂ) = (((rad a)⁻¹ : ℝ) : ℂ) := by
        have hr : d₂ a * d₂ a = (rad a)⁻¹ := by
          dsimp [d₂]
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hrad_pos a))]
        exact_mod_cast hr
      have hval : (d₂ a : ℂ) * (1 + (μ a : ℂ) * Complex.I) * (d₂ a : ℂ) = z_u a := by
        dsimp [z_u]
        calc
          (d₂ a : ℂ) * (1 + (μ a : ℂ) * Complex.I) * (d₂ a : ℂ)
              = (1 + (μ a : ℂ) * Complex.I) * ((d₂ a : ℂ) * (d₂ a : ℂ)) := by ring
          _ = (1 + (μ a : ℂ) * Complex.I) * (((rad a)⁻¹ : ℝ) : ℂ) := by rw [hd2_sq]
      rw [hval]
      fin_cases a <;> simp

private theorem exists_inv_twoByTwo {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0) :
    ∃ B_inv : Matrix (Fin 2) (Fin 2) ℂ, B_inv * B = 1 ∧ B * B_inv = 1 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  let d : ℂ := B 0 0 * B 1 1 - B 0 1 * B 1 0
  let adj : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then B 1 1 else -B 0 1)
    else (if j = 0 then -B 1 0 else B 0 0)
  refine ⟨d⁻¹ • adj, ?_, ?_⟩
  · ext i j
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      smul_eq_mul]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · simp only [adj, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      have h1 : B 1 1 * B 0 0 + -B 0 1 * B 1 0 = d := by dsimp [d]; ring
      rw [h1, inv_mul_cancel₀ hd]
    · simp only [adj, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]; ring
    · simp only [adj, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]; ring
    · simp only [adj, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      have h1 : -B 1 0 * B 0 1 + B 0 0 * B 1 1 = d := by dsimp [d]; ring
      rw [h1, inv_mul_cancel₀ hd]
  · ext i j
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      smul_eq_mul]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · simp only [adj, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      have h1 : B 0 0 * B 1 1 + B 0 1 * -B 1 0 = d := by dsimp [d]; ring
      rw [h1, inv_mul_cancel₀ hd]
    · simp only [adj, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]; ring
    · simp only [adj, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    · simp only [adj, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      have h1 : B 1 0 * -B 0 1 + B 1 1 * B 0 0 = d := by dsimp [d]; ring
      rw [h1, inv_mul_cancel₀ hd]

private theorem localCongruence_left_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A A_inv : Matrix m m ℂ} {B B_inv : Matrix n n ℂ}
    (hA : A_inv * A = 1) (hB : B_inv * B = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    localCongruence A_inv B_inv (localCongruence A B ρ) = ρ := by
  unfold localCongruence
  have hK1 : kroneckerMap A_inv B_inv * kroneckerMap A B = 1 := by
    rw [kroneckerMap_mul, hA, hB, kroneckerMap_one]
  have hK2 : (kroneckerMap A B)ᴴ * (kroneckerMap A_inv B_inv)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hK1, Matrix.conjTranspose_one]
  calc
    kroneckerMap A_inv B_inv * (kroneckerMap A B * ρ * (kroneckerMap A B)ᴴ) *
        (kroneckerMap A_inv B_inv)ᴴ
        = (kroneckerMap A_inv B_inv * kroneckerMap A B) * ρ *
            ((kroneckerMap A B)ᴴ * (kroneckerMap A_inv B_inv)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hK1, hK2, Matrix.one_mul, Matrix.mul_one]

private theorem localCongruence_ker_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A A_inv : Matrix m m ℂ} {B B_inv : Matrix n n ℂ}
    (hA : A_inv * A = 1) (hB : B_inv * B = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) (z : m × n → ℂ) :
    (localCongruence A B ρ).mulVec z = 0 ↔
      ρ.mulVec ((kroneckerMap Aᴴ Bᴴ).mulVec z) = 0 := by
  unfold localCongruence
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kroneckerMap_conjTranspose]
  constructor
  · intro h
    have hK1 : kroneckerMap A_inv B_inv * kroneckerMap A B = 1 := by
      rw [kroneckerMap_mul, hA, hB, kroneckerMap_one]
    have hmul := congrArg (kroneckerMap A_inv B_inv).mulVec h
    rw [Matrix.mulVec_mulVec, hK1, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  · intro h
    rw [h, Matrix.mulVec_zero]

private theorem isSeparable_twoByTwo_of_both_1D_kernels
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hPPT : IsPPT ρ)
    {φ₁ : Fin 2 × Fin 2 → ℂ} (hk₁ : ρ.mulVec φ₁ = 0) (hdet₁ : det2Vec φ₁ ≠ 0)
    (h1D₁ : ∀ z : Fin 2 × Fin 2 → ℂ, ρ.mulVec z = 0 → ∃ c : ℂ, z = c • φ₁)
    {φ₂ : Fin 2 × Fin 2 → ℂ} (hk₂ : (partialTransposeB ρ).mulVec φ₂ = 0) (hφ₂_ne : φ₂ ≠ 0)
    (h1D₂ : ∀ z : Fin 2 × Fin 2 → ℂ, (partialTransposeB ρ).mulVec z = 0 → ∃ c : ℂ, z = c • φ₂) :
    IsSeparable ρ := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  let φ_J : Fin 2 × Fin 2 → ℂ := fun p =>
    if p.1 = 0 then (if p.2 = 0 then 0 else 1) else (if p.2 = 0 then -1 else 0)
  have hφJ_ne : φ_J ≠ 0 := fun h => one_ne_zero (congrFun h (0, 1))
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b =>
    if a = 0 then -star (φ₁ (1, b)) else star (φ₁ (0, b))
  have hdetB₁ : B₁ 0 0 * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 ≠ 0 := by
    have h1 : B₁ 0 0 * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = star (det2Vec φ₁) := by
      simp only [B₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, det2Vec,
        star_sub, star_mul']
      ring
    rw [h1]
    exact star_ne_zero.mpr hdet₁
  obtain ⟨B₁_inv, hB₁_L, hB₁_R⟩ := exists_inv_twoByTwo hdetB₁
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hB₁_map : (kroneckerMap I₂ᴴ B₁ᴴ).mulVec φ_J = φ₁ := by
    ext ⟨a, b⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, kroneckerMap_apply, Matrix.conjTranspose_one, I₂,
      Matrix.conjTranspose_apply, B₁, Matrix.of_apply, φ_J]
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;> simp
  let σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := localCongruence I₂ B₁ ρ
  have hσ_PPT : IsPPT σ := isPPT_localCongruence I₂ B₁ hPPT
  have hσ_to_ρ : IsSeparable σ → IsSeparable ρ := fun hsep => by
    have hback := localCongruence_left_inv (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) ℂ)) hB₁_L ρ
    rw [← hback]
    exact inSchmidtCone_localCongruence I₂ B₁_inv hsep
  have hσ_k₁ : σ.mulVec φ_J = 0 := by
    rw [localCongruence_ker_iff (Matrix.one_mul I₂) hB₁_L, hB₁_map, hk₁]
  have hKB₁_inv : kroneckerMap I₂ (B₁_invᴴ) * kroneckerMap I₂ᴴ B₁ᴴ = 1 := by
    have h1 : B₁_invᴴ * B₁ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hB₁_R, Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_one, kroneckerMap_mul, Matrix.one_mul, h1]
    exact kroneckerMap_one
  have hσ_1D₁ : ∀ z : Fin 2 × Fin 2 → ℂ, σ.mulVec z = 0 → ∃ c : ℂ, z = c • φ_J := by
    intro z hz
    rw [localCongruence_ker_iff (Matrix.one_mul I₂) hB₁_L] at hz
    obtain ⟨c, hc⟩ := h1D₁ _ hz
    rw [← hB₁_map] at hc
    refine ⟨c, ?_⟩
    have hmul := congrArg (kroneckerMap I₂ (B₁_invᴴ)).mulVec hc
    rw [Matrix.mulVec_mulVec, hKB₁_inv, Matrix.one_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hKB₁_inv, Matrix.one_mulVec] at hmul
    exact hmul
  have hPT_σ : partialTransposeB σ = localCongruence I₂ (B₁ᴴ)ᵀ (partialTransposeB ρ) :=
    partialTransposeB_localCongruence I₂ B₁ ρ
  have hB₁_pt_L : (B₁_invᴴ)ᵀ * (B₁ᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.conjTranspose_mul, hB₁_L,
      Matrix.conjTranspose_one, Matrix.transpose_one]
  have hB₁_pt_R : (B₁ᴴ)ᵀ * (B₁_invᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.conjTranspose_mul, hB₁_R,
      Matrix.conjTranspose_one, Matrix.transpose_one]
  let ψ₂ : Fin 2 × Fin 2 → ℂ := (kroneckerMap I₂ (((B₁_invᴴ)ᵀ)ᴴ)).mulVec φ₂
  have hKPT_R : kroneckerMap I₂ᴴ (((B₁ᴴ)ᵀ)ᴴ) * kroneckerMap I₂ (((B₁_invᴴ)ᵀ)ᴴ) = 1 := by
    have h1 : ((B₁ᴴ)ᵀ)ᴴ * ((B₁_invᴴ)ᵀ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hB₁_pt_L, Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_one, kroneckerMap_mul, Matrix.one_mul, h1]
    exact kroneckerMap_one
  have hKPT_L : kroneckerMap I₂ (((B₁_invᴴ)ᵀ)ᴴ) * kroneckerMap I₂ᴴ (((B₁ᴴ)ᵀ)ᴴ) = 1 := by
    have h1 : ((B₁_invᴴ)ᵀ)ᴴ * ((B₁ᴴ)ᵀ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hB₁_pt_R, Matrix.conjTranspose_one]
    rw [Matrix.conjTranspose_one, kroneckerMap_mul, Matrix.one_mul, h1]
    exact kroneckerMap_one
  have hψ₂_map : (kroneckerMap I₂ᴴ (((B₁ᴴ)ᵀ)ᴴ)).mulVec ψ₂ = φ₂ := by
    dsimp [ψ₂]
    rw [Matrix.mulVec_mulVec, hKPT_R, Matrix.one_mulVec]
  have hψ₂_ne : ψ₂ ≠ 0 := by
    intro h0; apply hφ₂_ne
    rw [← hψ₂_map, h0, Matrix.mulVec_zero]
  have hσ_k₂ : (partialTransposeB σ).mulVec ψ₂ = 0 := by
    rw [hPT_σ, localCongruence_ker_iff (Matrix.one_mul I₂) hB₁_pt_L, hψ₂_map, hk₂]
  have hσ_1D₂ : ∀ z : Fin 2 × Fin 2 → ℂ,
      (partialTransposeB σ).mulVec z = 0 → ∃ c : ℂ, z = c • ψ₂ := by
    intro z hz
    rw [hPT_σ, localCongruence_ker_iff (Matrix.one_mul I₂) hB₁_pt_L] at hz
    obtain ⟨c, hc⟩ := h1D₂ _ hz
    rw [← hψ₂_map] at hc
    refine ⟨c, ?_⟩
    have hmul := congrArg (kroneckerMap I₂ (((B₁_invᴴ)ᵀ)ᴴ)).mulVec hc
    rw [Matrix.mulVec_mulVec, hKPT_L, Matrix.one_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hKPT_L, Matrix.one_mulVec] at hmul
    exact hmul
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun b a => star (ψ₂ (a, b))
  have horth_J : ∀ u : Fin 2 → ℂ, star φ_J ⬝ᵥ vecTensor u u = 0 := by
    intro u
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Pi.star_apply, φ_J, Fin.isValue, ↓reduceIte, one_ne_zero,
      star_zero, star_one, star_neg, vecTensor_apply]
    ring
  have hdot_M : ∀ u : Fin 2 → ℂ,
      star ψ₂ ⬝ᵥ vecTensor u (star u) = star u ⬝ᵥ M.mulVec u := by
    intro u
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Pi.star_apply, M, Matrix.of_apply,
      vecTensor_apply]
    ring
  apply hσ_to_ρ
  by_cases hzero : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ star u ⬝ᵥ M.mulVec u = 0
  · obtain ⟨u, hu, huM⟩ := hzero
    have horth₁ : ∀ z : Fin 2 × Fin 2 → ℂ, σ.mulVec z = 0 → star z ⬝ᵥ vecTensor u u = 0 := by
      intro z hz
      obtain ⟨c, rfl⟩ := hσ_1D₁ z hz
      rw [star_smul, smul_dotProduct, horth_J u, smul_zero]
    have horth₂ : ∀ z : Fin 2 × Fin 2 → ℂ,
        (partialTransposeB σ).mulVec z = 0 → star z ⬝ᵥ vecTensor u (star u) = 0 := by
      intro z hz
      obtain ⟨c, rfl⟩ := hσ_1D₂ z hz
      rw [star_smul, smul_dotProduct, hdot_M u, huM, smul_zero]
    obtain ⟨σ', hσ'_PPT, hsep_back, hk_pres₁, hk_pres₂, hnew⟩ :=
      ppt_product_rank_drop_step hσ_PPT hu hu horth₁ horth₂
    apply hsep_back
    rcases hnew with ⟨x₁, hx₁_ne, hx₁_k, hx₁_orth⟩ | ⟨x₂, hx₂_ne, hx₂_k, hx₂_orth⟩
    · exact isSeparable_twoByTwo_of_two_orthog_kernel hσ'_PPT hφJ_ne hx₁_ne
        (hx₁_orth φ_J hσ_k₁) (hk_pres₁ φ_J hσ_k₁) hx₁_k
    · have hPT_PPT : IsPPT (partialTransposeB σ') :=
        ⟨hσ'_PPT.2, by rw [partialTransposeB_partialTransposeB]; exact hσ'_PPT.1⟩
      exact (isSeparable_partialTransposeB_iff σ').mp
        (isSeparable_twoByTwo_of_two_orthog_kernel hPT_PPT hψ₂_ne hx₂_ne
          (hx₂_orth ψ₂ hσ_k₂) (hk_pres₂ ψ₂ hσ_k₂) hx₂_k)
  · have hNR : ∀ u : Fin 2 → ℂ, u ≠ 0 → star u ⬝ᵥ M.mulVec u ≠ 0 :=
      fun u hu h0 => hzero ⟨u, hu, h0⟩
    obtain ⟨z₀, _, hP_herm, hP_pos⟩ := exists_posDef_herm_of_twoByTwo_numRange_ne_zero hNR
    obtain ⟨X, X_inv, z₁, z₂, hX_L, hX_R, _, _, hz₁_re, hz₂_re, hX_diag⟩ :=
      exists_congruence_diag_unit_of_posDef_hermPart hP_herm hP_pos
    let τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := localCongruence X_inv X_inv σ
    have hτ_PPT : IsPPT τ := isPPT_localCongruence X_inv X_inv hσ_PPT
    have hback_σ : localCongruence X X τ = σ := localCongruence_left_inv hX_R hX_R σ
    suffices hτ_zero : τ = 0 by
      rw [← hback_σ, hτ_zero]
      exact inSchmidtCone_localCongruence X X (inSchmidtCone_zero 1)
    have hXJ_map : (kroneckerMap X_invᴴ X_invᴴ).mulVec φ_J =
        (X_invᴴ 0 0 * X_invᴴ 1 1 - X_invᴴ 0 1 * X_invᴴ 1 0) • φ_J := by
      ext ⟨a, b⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, kroneckerMap_apply, φ_J, Pi.smul_apply, smul_eq_mul]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    have hτ_kJ : τ.mulVec φ_J = 0 := by
      rw [localCongruence_ker_iff hX_R hX_R, hXJ_map, Matrix.mulVec_smul, hσ_k₁, smul_zero]
    let D_z : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun i => if i = 0 then star z₁ else star z₂
    have hM_conj : star z₀ • Mᴴ = X_invᴴ * D_z * X_inv := by
      have hconj := congrArg Matrix.conjTranspose hX_diag
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul] at hconj
      have hDz_eq : (Matrix.diagonal (fun i : Fin 2 => if i = 0 then z₁ else z₂))ᴴ = D_z := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D_z]
      rw [hDz_eq] at hconj
      have hXh_L : X_invᴴ * Xᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hX_R, Matrix.conjTranspose_one]
      calc
        star z₀ • Mᴴ = (X_invᴴ * Xᴴ) * (star z₀ • Mᴴ) * (X * X_inv) := by
          rw [hXh_L, hX_R, Matrix.one_mul, Matrix.mul_one]
        _ = X_invᴴ * (Xᴴ * ((star z₀ • Mᴴ) * X)) * X_inv := by simp only [Matrix.mul_assoc]
        _ = X_invᴴ * D_z * X_inv := by rw [hconj]
    let ψ₃ : Fin 2 × Fin 2 → ℂ := fun p =>
      if p.1 = p.2 then (if p.1 = 0 then star z₁ else star z₂) else 0
    have hψ₃_map : (kroneckerMap X_invᴴ (((X_invᴴ)ᵀ)ᴴ)).mulVec ψ₃ = star z₀ • ψ₂ := by
      ext ⟨a, b⟩
      have hRHS : (star z₀ • ψ₂) (a, b) = (X_invᴴ * D_z * X_inv) a b := by
        rw [← hM_conj]
        simp [M]
      rw [hRHS]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply,
        Fin.sum_univ_two, kroneckerMap_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, star_star, ψ₃, D_z, Matrix.diagonal_apply, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    have hPT_τ_k₃ : (partialTransposeB τ).mulVec ψ₃ = 0 := by
      rw [partialTransposeB_localCongruence X_inv X_inv σ]
      unfold localCongruence
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kroneckerMap_conjTranspose,
        hψ₃_map, Matrix.mulVec_smul, hσ_k₂, smul_zero, Matrix.mulVec_zero]
    have hdiag_nn : ∀ p : Fin 2 × Fin 2,
        0 ≤ (τ p p).re ∧ τ p p = ((τ p p).re : ℂ) := by
      intro p
      let ep : Fin 2 × Fin 2 → ℂ := Pi.single p 1
      have h1 : star ep ⬝ᵥ τ.mulVec ep = τ p p := by
        rw [dotProduct, Finset.sum_eq_single p]
        · simp only [ep, Pi.single_eq_same, Pi.star_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
          · intro h; exact absurd (Finset.mem_univ p) h
        · intro q _ hqp; simp [ep, Pi.single_eq_of_ne hqp]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hnn := Complex.nonneg_iff.mp (h1 ▸ hτ_PPT.1.dotProduct_mulVec_nonneg ep)
      exact ⟨hnn.1, Complex.ext rfl hnn.2.symm⟩
    have h01_eq : τ (0, 1) (1, 0) = τ (0, 1) (0, 1) := by
      have h := congrFun hτ_kJ (0, 1)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp only [Fin.sum_univ_two, φ_J, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero,
        mul_one, mul_neg, zero_add, add_zero, Pi.zero_apply] at h
      linear_combination -h
    have h10_eq : τ (1, 0) (1, 0) = τ (1, 0) (0, 1) := by
      have h := congrFun hτ_kJ (1, 0)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp only [Fin.sum_univ_two, φ_J, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero,
        mul_one, mul_neg, zero_add, add_zero, Pi.zero_apply] at h
      linear_combination -h
    have h10_01 : τ (1, 0) (0, 1) = τ (0, 1) (0, 1) := by
      have hh := congrFun (congrFun hτ_PPT.1.1 (0, 1)) (1, 0)
      rw [Matrix.conjTranspose_apply] at hh
      have hst : star (τ (1, 0) (0, 1)) = τ (0, 1) (0, 1) := hh.trans h01_eq
      have hreal := (hdiag_nn (0, 1)).2
      calc
        τ (1, 0) (0, 1) = star (star (τ (1, 0) (0, 1))) := (star_star _).symm
        _ = star (τ (0, 1) (0, 1)) := by rw [hst]
        _ = τ (0, 1) (0, 1) := by rw [hreal, Complex.star_def, Complex.conj_ofReal]
    have hpt_00 : τ (0, 0) (0, 0) * star z₁ + τ (0, 1) (0, 1) * star z₂ = 0 := by
      have h := congrFun hPT_τ_k₃ (0, 0)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp only [Fin.sum_univ_two, partialTransposeB, ψ₃, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_zero, add_zero, zero_add] at h
      rwa [h01_eq] at h
    have hpt_11 : τ (0, 1) (0, 1) * star z₁ + τ (1, 1) (1, 1) * star z₂ = 0 := by
      have h := congrFun hPT_τ_k₃ (1, 1)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp only [Fin.sum_univ_two, partialTransposeB, ψ₃, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_zero, add_zero, zero_add] at h
      rwa [h10_01] at h
    have hre_00 : (τ (0, 0) (0, 0)).re * z₁.re + (τ (0, 1) (0, 1)).re * z₂.re = 0 := by
      have hre := congrArg Complex.re hpt_00
      conv_lhs at hre => rw [(hdiag_nn (0, 0)).2, (hdiag_nn (0, 1)).2]
      simpa [Complex.add_re, Complex.mul_re, Complex.star_def] using hre
    have hre_11 : (τ (0, 1) (0, 1)).re * z₁.re + (τ (1, 1) (1, 1)).re * z₂.re = 0 := by
      have hre := congrArg Complex.re hpt_11
      conv_lhs at hre => rw [(hdiag_nn (0, 1)).2, (hdiag_nn (1, 1)).2]
      simpa [Complex.add_re, Complex.mul_re, Complex.star_def] using hre
    have hd00 : τ (0, 0) (0, 0) = 0 := by
      have h0 : (τ (0, 0) (0, 0)).re = 0 := by
        nlinarith [(hdiag_nn (0, 0)).1, (hdiag_nn (0, 1)).1, hz₁_re, hz₂_re, hre_00]
      rw [(hdiag_nn (0, 0)).2, h0, Complex.ofReal_zero]
    have hd01 : τ (0, 1) (0, 1) = 0 := by
      have h0 : (τ (0, 1) (0, 1)).re = 0 := by
        nlinarith [(hdiag_nn (0, 0)).1, (hdiag_nn (0, 1)).1, hz₁_re, hz₂_re, hre_00]
      rw [(hdiag_nn (0, 1)).2, h0, Complex.ofReal_zero]
    have hd11 : τ (1, 1) (1, 1) = 0 := by
      have h0 : (τ (1, 1) (1, 1)).re = 0 := by
        nlinarith [(hdiag_nn (0, 1)).1, (hdiag_nn (1, 1)).1, hz₁_re, hz₂_re, hre_11]
      rw [(hdiag_nn (1, 1)).2, h0, Complex.ofReal_zero]
    have hd10 : τ (1, 0) (1, 0) = 0 := by rw [h10_eq, h10_01, hd01]
    have hcol0 : ∀ q : Fin 2 × Fin 2, τ.mulVec (Pi.single q 1) = 0 := by
      intro q
      apply (posSemidef_dotProduct_mulVec_eq_zero_iff hτ_PPT.1 (Pi.single q 1)).mp
      have h1 : star (Pi.single q (1 : ℂ)) ⬝ᵥ τ.mulVec (Pi.single q 1) = τ q q := by
        rw [dotProduct, Finset.sum_eq_single q]
        · simp only [Pi.single_eq_same, Pi.star_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
          · intro h; exact absurd (Finset.mem_univ q) h
        · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [h1]
      rcases q with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · exact hd00
      · exact hd01
      · exact hd10
      · exact hd11
    ext p q
    have h := congrFun (hcol0 q) p
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q] at h
    · simpa using h
    · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
    · intro hm; exact absurd (Finset.mem_univ q) hm

private theorem isSeparable_twoByTwo_of_one_1D_kernel
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hPPT : IsPPT ρ)
    {φ₁ : Fin 2 × Fin 2 → ℂ} (hk₁ : ρ.mulVec φ₁ = 0) (hdet₁ : det2Vec φ₁ ≠ 0)
    (h1D₁ : ∀ z : Fin 2 × Fin 2 → ℂ, ρ.mulVec z = 0 → ∃ c : ℂ, z = c • φ₁)
    (hPT0 : ∀ z : Fin 2 × Fin 2 → ℂ, (partialTransposeB ρ).mulVec z = 0 → z = 0) :
    IsSeparable ρ := by
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0; apply hdet₁; simp [det2Vec, h0]
  let u : Fin 2 → ℂ := ![1, 0]
  have hu : u ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let w : Fin 2 → ℂ := ![-star (φ₁ (0, 1)), star (φ₁ (0, 0))]
  have hw : w ≠ 0 := by
    intro hw0
    have h01 : φ₁ (0, 1) = 0 := by
      have h := congrFun hw0 0
      dsimp [w] at h
      exact star_eq_zero.mp (neg_eq_zero.mp h)
    have h00 : φ₁ (0, 0) = 0 := by
      have h := congrFun hw0 1
      dsimp [w] at h
      exact star_eq_zero.mp h
    apply hdet₁
    simp [det2Vec, h00, h01]
  have horth_φ₁ : star φ₁ ⬝ᵥ vecTensor u w = 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Pi.star_apply, vecTensor_apply, u, w, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have horth₁ : ∀ z : Fin 2 × Fin 2 → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ vecTensor u w = 0 := by
    intro z hz
    obtain ⟨c, rfl⟩ := h1D₁ z hz
    rw [star_smul, smul_dotProduct, horth_φ₁, smul_zero]
  have horth₂ : ∀ z : Fin 2 × Fin 2 → ℂ,
      (partialTransposeB ρ).mulVec z = 0 → star z ⬝ᵥ vecTensor u (star w) = 0 := by
    intro z hz
    rw [hPT0 z hz, star_zero, zero_dotProduct]
  obtain ⟨ρ', hρ'_PPT, hsep_back, hk_pres₁, _, hnew⟩ :=
    ppt_product_rank_drop_step hPPT hu hw horth₁ horth₂
  apply hsep_back
  rcases hnew with ⟨x₁, hx₁_ne, hx₁_k, hx₁_orth⟩ | ⟨x₂, hx₂_ne, hx₂_k, _⟩
  · exact isSeparable_twoByTwo_of_two_orthog_kernel hρ'_PPT hφ₁_ne hx₁_ne
      (hx₁_orth φ₁ hk₁) (hk_pres₁ φ₁ hk₁) hx₁_k
  · have hPT'_PPT : IsPPT (partialTransposeB ρ') :=
      ⟨hρ'_PPT.2, by rw [partialTransposeB_partialTransposeB]; exact hρ'_PPT.1⟩
    rcases twoByTwo_ppt_kernel_trichotomy hρ'_PPT with
      hsep | hall0₁ | ⟨ψ₁, hkψ₁, hdetψ₁, h1Dψ₁⟩
    · exact hsep
    · exact absurd (hall0₁ φ₁ (hk_pres₁ φ₁ hk₁)) hφ₁_ne
    · rcases twoByTwo_ppt_kernel_trichotomy hPT'_PPT with
        hsep_pt | hall0₂ | ⟨ψ₂, hkψ₂, hdetψ₂, h1Dψ₂⟩
      · exact (isSeparable_partialTransposeB_iff ρ').mp hsep_pt
      · exact absurd (hall0₂ x₂ hx₂_k) hx₂_ne
      · have hψ₂_ne : ψ₂ ≠ 0 := fun h0 => hdetψ₂ (by simp [det2Vec, h0])
        exact isSeparable_twoByTwo_of_both_1D_kernels hρ'_PPT hkψ₁ hdetψ₁ h1Dψ₁
          hkψ₂ hψ₂_ne h1Dψ₂

private theorem isSeparable_twoByTwo_of_nonfull_rank
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hPPT : IsPPT ρ)
    (hker : (∃ x : Fin 2 × Fin 2 → ℂ, x ≠ 0 ∧ ρ.mulVec x = 0) ∨
      (∃ y : Fin 2 × Fin 2 → ℂ, y ≠ 0 ∧ (partialTransposeB ρ).mulVec y = 0)) :
    IsSeparable ρ := by
  have hPT_PPT : IsPPT (partialTransposeB ρ) :=
    ⟨hPPT.2, by rw [partialTransposeB_partialTransposeB]; exact hPPT.1⟩
  rcases twoByTwo_ppt_kernel_trichotomy hPPT with
    hsep | hall0₁ | ⟨φ₁, hk₁, hdet₁, h1D₁⟩
  · exact hsep
  · rcases twoByTwo_ppt_kernel_trichotomy hPT_PPT with
      hsep_pt | hall0₂ | ⟨φ₂, hk₂, hdet₂, h1D₂⟩
    · exact (isSeparable_partialTransposeB_iff ρ).mp hsep_pt
    · rcases hker with ⟨x, hx_ne, hkx⟩ | ⟨y, hy_ne, hky⟩
      · exact absurd (hall0₁ x hkx) hx_ne
      · exact absurd (hall0₂ y hky) hy_ne
    · have hall0_ptpt : ∀ z : Fin 2 × Fin 2 → ℂ,
          (partialTransposeB (partialTransposeB ρ)).mulVec z = 0 → z = 0 := by
        rw [partialTransposeB_partialTransposeB]; exact hall0₁
      exact (isSeparable_partialTransposeB_iff ρ).mp
        (isSeparable_twoByTwo_of_one_1D_kernel hPT_PPT hk₂ hdet₂ h1D₂ hall0_ptpt)
  · rcases twoByTwo_ppt_kernel_trichotomy hPT_PPT with
      hsep_pt | hall0₂ | ⟨φ₂, hk₂, hdet₂, h1D₂⟩
    · exact (isSeparable_partialTransposeB_iff ρ).mp hsep_pt
    · exact isSeparable_twoByTwo_of_one_1D_kernel hPPT hk₁ hdet₁ h1D₁ hall0₂
    · have hφ₂_ne : φ₂ ≠ 0 := fun h0 => hdet₂ (by simp [det2Vec, h0])
      exact isSeparable_twoByTwo_of_both_1D_kernels hPPT hk₁ hdet₁ h1D₁ hk₂ hφ₂_ne h1D₂

/-- **Unconditional Peres–Horodecki Two-Qubit (`2 ⊗ 2`) PPT Separability Theorem**:
every positive-partial-transpose (`IsPPT`) operator on `ℂ² ⊗ ℂ²` is separable (`IsSeparable ρ`). -/
theorem isSeparable_of_isPPT_twoByTwo
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hPPT : IsPPT ρ) :
    IsSeparable ρ := by
  by_cases hker₁ : ∃ x : Fin 2 × Fin 2 → ℂ, x ≠ 0 ∧ ρ.mulVec x = 0
  · exact isSeparable_twoByTwo_of_nonfull_rank hPPT (Or.inl hker₁)
  · by_cases hker₂ : ∃ y : Fin 2 × Fin 2 → ℂ, y ≠ 0 ∧ (partialTransposeB ρ).mulVec y = 0
    · exact isSeparable_twoByTwo_of_nonfull_rank hPPT (Or.inr hker₂)
    · have hall₁ : ∀ z : Fin 2 × Fin 2 → ℂ, ρ.mulVec z = 0 → z = 0 := by
        intro z hz; by_contra hne; exact hker₁ ⟨z, hne, hz⟩
      have hall₂ : ∀ z : Fin 2 × Fin 2 → ℂ, (partialTransposeB ρ).mulVec z = 0 → z = 0 := by
        intro z hz; by_contra hne; exact hker₂ ⟨z, hne, hz⟩
      let u : Fin 2 → ℂ := ![1, 0]
      have hu : u ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      have horth₁ : ∀ z : Fin 2 × Fin 2 → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ vecTensor u u = 0 := by
        intro z hz; rw [hall₁ z hz, star_zero, zero_dotProduct]
      have horth₂ : ∀ z : Fin 2 × Fin 2 → ℂ,
          (partialTransposeB ρ).mulVec z = 0 → star z ⬝ᵥ vecTensor u (star u) = 0 := by
        intro z hz; rw [hall₂ z hz, star_zero, zero_dotProduct]
      obtain ⟨ρ', hρ'_PPT, hsep_back, _, _, hnew⟩ :=
        ppt_product_rank_drop_step hPPT hu hu horth₁ horth₂
      apply hsep_back
      apply isSeparable_twoByTwo_of_nonfull_rank hρ'_PPT
      rcases hnew with ⟨x₁, hx₁_ne, hx₁_k, _⟩ | ⟨x₂, hx₂_ne, hx₂_k, _⟩
      · exact Or.inl ⟨x₁, hx₁_ne, hx₁_k⟩
      · exact Or.inr ⟨x₂, hx₂_ne, hx₂_k⟩

/-- **Unconditional Størmer Two-Qubit (`M_2(ℂ) → M_2(ℂ)`) Positive-Map Decomposability Theorem**:
every `1`-positive linear map `Φ : M_2(ℂ) →ₗ[ℂ] M_2(ℂ)` is decomposable (`IsDecomposableMap Φ`). -/
theorem isDecomposableMap_of_isPositive_fin2_fin2
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : IsKPositive 1 Φ) :
    IsDecomposableMap Φ :=
  (forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (le_refl 1)).mpr
    (fun _ hPPT => isSeparable_of_isPPT_twoByTwo hPPT) Φ hΦ

/-! ### Section 3: Unconditional product-kernel separability & Schmidt-number-`≤ 2` theorems (`2 ⊗ 3`, `3 ⊗ 3`, `2 ⊗ 4`, `3 ⊗ 4`) -/

private theorem psd_add_ker_left {α : Type*} [Fintype α]
    {K D : Matrix α α ℂ} (hK : K.PosSemidef) (hD : D.PosSemidef)
    {z : α → ℂ} (hz : (K + D).mulVec z = 0) :
    K.mulVec z = 0 := by
  apply (posSemidef_dotProduct_mulVec_eq_zero_iff hK z).mp
  have hsum : star z ⬝ᵥ K.mulVec z + star z ⬝ᵥ D.mulVec z = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hz, dotProduct_zero]
  have hK_nn := Complex.nonneg_iff.mp (hK.dotProduct_mulVec_nonneg z)
  have hD_nn := Complex.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg z)
  have hre : (star z ⬝ᵥ K.mulVec z).re + (star z ⬝ᵥ D.mulVec z).re = 0 := by
    simpa [Complex.add_re] using congrArg Complex.re hsum
  have hk0 : (star z ⬝ᵥ K.mulVec z).re = 0 := by linarith [hK_nn.1, hD_nn.1, hre]
  exact Complex.ext (by simp [hk0]) (by simp [← hK_nn.2])

private theorem twoBySucc_ppt_product_kernel_compress {d : ℕ}
    {ρ : Matrix (Fin 2 × Fin (d + 1)) (Fin 2 × Fin (d + 1)) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {w : Fin (d + 1) → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0) :
    ∃ (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
      (L₀ : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ),
      IsPPT L₀ ∧
      (IsSeparable L₀ → IsSeparable ρ) ∧
      ∀ (u₂ : Fin 2 → ℂ) (w₂ : Fin (d + 1) → ℂ),
        star w ⬝ᵥ w₂ = 0 →
        ρ.mulVec (vecTensor u₂ w₂) = 0 →
        let y₂ : Fin d → ℂ := fun j => (Uᴴ.mulVec w₂) j.castSucc
        (w₂ ≠ 0 → y₂ ≠ 0) ∧ L₀.mulVec (vecTensor u₂ y₂) = 0 := by
  obtain ⟨D, hDSep, hKPPT, hKker⟩ := twoByN_ppt_product_kernel_peel hPPT hu w hker
  let K : Matrix (Fin 2 × Fin (d + 1)) (Fin 2 × Fin (d + 1)) ℂ := ρ - D
  have hKD : K + D = ρ := by dsimp [K]; abel
  have hD_psd : D.PosSemidef := inSchmidtCone_posSemidef hDSep
  obtain ⟨U, nw, hnw_pos, hUR, hUL, hU_last, _⟩ := exists_unitary_mulVec_single_last hw
  have hnw_inv_ne : ((nw⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hnw_pos))
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let E : Matrix (Fin (d + 1)) (Fin d) ℂ :=
    embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))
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
    let e_il : Fin 2 × Fin (d + 1) → ℂ :=
      vecTensor (Pi.single i 1) (Pi.single (Fin.last d) 1)
    have hL0 : L.mulVec e_il = 0 := hL_last (Pi.single i 1)
    have hquad0 : star e_il ⬝ᵥ L.mulVec e_il = 0 := by rw [hL0, dotProduct_zero]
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
  refine ⟨U, L₀, hL₀PPT, ?_, ?_⟩
  · intro hSep₀
    have hLSep : IsSeparable L := by
      rw [← hL_from_L₀]
      exact inSchmidtCone_localCongruence I₂ E hSep₀
    have hKSep : IsSeparable K := by
      have hback : localCongruence I₂ U L = K :=
        localCongruence_left_inv (Matrix.one_mul I₂) hUR K
      rw [← hback]
      exact inSchmidtCone_localCongruence I₂ U hLSep
    rw [← hKD]
    exact inSchmidtCone_add hKSep hDSep
  · intro u₂ w₂ horth_w hker₂
    let y₂ : Fin d → ℂ := fun j => (Uᴴ.mulVec w₂) j.castSucc
    have hlast0 : (Uᴴ.mulVec w₂) (Fin.last d) = 0 := by
      have h1 : (Uᴴ.mulVec w₂) (Fin.last d) =
          star (U.mulVec (Pi.single (Fin.last d) 1)) ⬝ᵥ w₂ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply,
          Pi.star_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (Fin.last d)]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ (Fin.last d)) h
      rw [h1, hU_last, star_smul, smul_dotProduct, horth_w, smul_zero]
    have hEy₂ : E.mulVec y₂ = Uᴴ.mulVec w₂ := by
      ext b
      refine Fin.lastCases ?_ (fun j => ?_) b
      · rw [hlast0]
        simp [Matrix.mulVec, dotProduct, E, embedMatrix, Fin.castSucc_ne_last]
      · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp [E, embedMatrix, y₂]
        · intro j' _ hj'
          have hne : j'.castSucc ≠ j.castSucc := fun h => hj' (Fin.castSucc_inj.mp h)
          simp [E, embedMatrix, hne]
        · intro h; exact absurd (Finset.mem_univ j) h
    have hK_ker₂ : K.mulVec (vecTensor u₂ w₂) = 0 :=
      psd_add_ker_left hKPPT.1 hD_psd (hKD.symm ▸ hker₂)
    refine ⟨?_, ?_⟩
    · intro hw₂_ne hy₂_zero
      apply hw₂_ne
      have hUh0 : Uᴴ.mulVec w₂ = 0 := by
        dsimp [y₂] at hEy₂
        rw [← hEy₂, hy₂_zero, Matrix.mulVec_zero]
      calc
        w₂ = (U * Uᴴ).mulVec w₂ := by rw [hUR, Matrix.one_mulVec]
        _ = U.mulVec (Uᴴ.mulVec w₂) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hUh0, Matrix.mulVec_zero]
    · change (localCongruence I₂ Eᴴ (localCongruence I₂ Uᴴ K)).mulVec (vecTensor u₂ y₂) = 0
      dsimp [I₂, localCongruence]
      simp only [← Matrix.mulVec_mulVec, kroneckerMap_conjTranspose,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
      rw [kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hEy₂,
        kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, Matrix.mulVec_mulVec w₂ U Uᴴ, hUR,
        Matrix.one_mulVec, hK_ker₂, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **Unconditional Product-Kernel Qubit–Qutrit (`2 ⊗ 3`) PPT Separability**:
every `2 ⊗ 3` PPT operator `ρ` having a nonzero product vector `u ⊗ w` (`u ≠ 0`, `w ≠ 0`) in
`ker ρ` or `ker ρ^{T_B}` is separable (`IsSeparable ρ`), proved without importing Woronowicz. -/
theorem isSeparable_twoByThree_of_product_kernel
    {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {w : Fin 3 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    IsSeparable ρ := by
  have hdirect : ∀ {σ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ},
      IsPPT σ → ∀ {w' : Fin 3 → ℂ}, w' ≠ 0 →
      σ.mulVec (vecTensor u w') = 0 → IsSeparable σ := by
    intro σ hσ w' hw' hk
    obtain ⟨_, L₀, hL₀_PPT, hback, _⟩ := twoBySucc_ppt_product_kernel_compress hσ hu hw' hk
    exact hback (isSeparable_of_isPPT_twoByTwo hL₀_PPT)
  rcases hker with hk | hk_pt
  · exact hdirect hPPT hw hk
  · have hPT_PPT : IsPPT (partialTransposeB ρ) :=
      ⟨hPPT.2, by rw [partialTransposeB_partialTransposeB]; exact hPPT.1⟩
    exact (isSeparable_partialTransposeB_iff ρ).mp (hdirect hPT_PPT hw hk_pt)

/-- **Unconditional Product-Kernel Qubit–Ququart (`2 ⊗ 4`) PPT Separability**:
every `2 ⊗ 4` PPT operator `ρ` whose kernel contains two nonzero product vectors `u₁ ⊗ w₁` and
`u₂ ⊗ w₂` with orthogonal Bob factors (`star w₁ ⬝ᵥ w₂ = 0`) is separable (`IsSeparable ρ`). -/
theorem isSeparable_twoByFour_of_two_orthog_product_kernels
    {ρ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u₁ u₂ : Fin 2 → ℂ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    {w₁ w₂ : Fin 4 → ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (horth : star w₁ ⬝ᵥ w₂ = 0)
    (hk₁ : ρ.mulVec (vecTensor u₁ w₁) = 0)
    (hk₂ : ρ.mulVec (vecTensor u₂ w₂) = 0) :
    IsSeparable ρ := by
  obtain ⟨_, L₀, hL₀_PPT, hback, htrans⟩ :=
    twoBySucc_ppt_product_kernel_compress hPPT hu₁ hw₁ hk₁
  obtain ⟨hy₂_ne, hy₂_ker⟩ := htrans u₂ w₂ horth hk₂
  exact hback (isSeparable_twoByThree_of_product_kernel hL₀_PPT hu₂ (hy₂_ne hw₂) (Or.inl hy₂_ker))

private theorem exists_orthog_single_fin3 (u : Fin 3 → ℂ) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ star v ⬝ᵥ u = 0 := by
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h01.1]
  · refine ⟨![-star (u 1), star (u 0), 0], ?_, ?_⟩
    · intro h
      apply h01
      have h1 : u 1 = 0 := star_eq_zero.mp (neg_eq_zero.mp (congrFun h 0))
      have h0 : u 0 = 0 := star_eq_zero.mp (congrFun h 1)
      exact ⟨h0, h1⟩
    · simp [dotProduct, Fin.sum_univ_three]
      ring

private theorem exists_orthog_fin3_of_two (u₁ u₂ : Fin 3 → ℂ) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ star v ⬝ᵥ u₁ = 0 ∧ star v ⬝ᵥ u₂ = 0 := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  let c : Fin 3 → ℂ :=
    ![star (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1),
      star (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2),
      star (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)]
  by_cases hc : c ≠ 0
  · refine ⟨c, hc, ?_, ?_⟩
    · simp [c, dotProduct, Fin.sum_univ_three]
      ring
    · simp [c, dotProduct, Fin.sum_univ_three]
      ring
  · have hc0 : c = 0 := not_not.mp hc
    have hm0 : u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 = 0 := star_eq_zero.mp (congrFun hc0 0)
    have hm1 : u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 = 0 := star_eq_zero.mp (congrFun hc0 1)
    have hm2 : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := star_eq_zero.mp (congrFun hc0 2)
    by_cases hu₁ : u₁ = 0
    · obtain ⟨v, hv_ne, hv₂⟩ := exists_orthog_single_fin3 u₂
      refine ⟨v, hv_ne, ?_, hv₂⟩
      rw [hu₁, dotProduct_zero]
    · obtain ⟨v, hv_ne, hv₁⟩ := exists_orthog_single_fin3 u₁
      refine ⟨v, hv_ne, hv₁, ?_⟩
      have hex : ∃ k : Fin 3, u₁ k ≠ 0 := by
        by_contra hall; apply hu₁; ext k; by_contra hk; exact hall ⟨k, hk⟩
      rcases hex with ⟨k, hk⟩
      have hmul : u₁ k * (star v ⬝ᵥ u₂) = 0 := by
        have hv₁_exp : star (v 0) * u₁ 0 + star (v 1) * u₁ 1 + star (v 2) * u₁ 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hv₁
        simp only [dotProduct, Fin.sum_univ_three]
        rcases hfin3 k with rfl | rfl | rfl
        · linear_combination u₂ 0 * hv₁_exp + star (v 1) * hm2 - star (v 2) * hm1
        · linear_combination u₂ 1 * hv₁_exp - star (v 0) * hm2 + star (v 2) * hm0
        · linear_combination u₂ 2 * hv₁_exp + star (v 0) * hm1 - star (v 1) * hm0
      exact (mul_eq_zero.mp hmul).resolve_left hk

private theorem fin3_alice_slice_inSchmidtCone_two {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} (hPPT : IsPPT ρ)
    {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    ∃ (W : Matrix (Fin 3) (Fin 2) ℂ)
      (ρ₂ : Matrix (Fin 2 × n) (Fin 2 × n) ℂ),
      IsPPT ρ₂ ∧
      (IsSeparable ρ₂ → InSchmidtCone 2 ρ) ∧
      ∀ (u : Fin 3 → ℂ) (w : n → ℂ),
        star v ⬝ᵥ u = 0 →
        ρ.mulVec (vecTensor u w) = 0 →
        let u' : Fin 2 → ℂ := Wᴴ.mulVec u
        (u ≠ 0 → u' ≠ 0) ∧ ρ₂.mulVec (vecTensor u' w) = 0 := by
  obtain ⟨U_A, nv, hnv_pos, hUA_R, _, hUA_last, hUA_proj⟩ :=
    exists_unitary_mulVec_single_last hv
  let E₂₃ : Matrix (Fin 3) (Fin 2) ℂ := embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
  let W : Matrix (Fin 3) (Fin 2) ℂ := U_A * E₂₃
  let P : Matrix (Fin 3) (Fin 3) ℂ := W * Wᴴ
  let q : Fin 3 → ℂ := U_A.mulVec (Pi.single (Fin.last 2) 1)
  have hE_compl : E₂₃ * E₂₃ᴴ + Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) = 1 := by
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp [E₂₃, embedMatrix, Fin.last]
  have h1_sub_P : (1 : Matrix (Fin 3) (Fin 3) ℂ) - P = pureProj q := by
    have hq_proj : U_A * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * U_Aᴴ = pureProj q := by
      have hsingle : Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) =
          pureProj (Pi.single (Fin.last 2) (1 : ℂ)) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pureProj_apply, Fin.last]
      rw [hsingle, mul_pureProj_mul_conjTranspose]
    have hsum : P + pureProj q = 1 := by
      dsimp [P, W]
      rw [Matrix.conjTranspose_mul, ← hq_proj]
      calc
        U_A * E₂₃ * (E₂₃ᴴ * U_Aᴴ) +
            U_A * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * U_Aᴴ
            = U_A * (E₂₃ * E₂₃ᴴ + Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ)) * U_Aᴴ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hE_compl, Matrix.mul_one, hUA_R]
    rw [← hsum, add_sub_cancel_left]
  let Iₙ : Matrix n n ℂ := 1
  let ρ₂ : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := localCongruence Wᴴ Iₙ ρ
  have hρ₂_PPT : IsPPT ρ₂ := isPPT_localCongruence Wᴴ Iₙ hPPT
  refine ⟨W, ρ₂, hρ₂_PPT, ?_, ?_⟩
  · intro hSep₂
    have hproj_eq : localCongruence P Iₙ ρ = localCongruence W Iₙ ρ₂ := by
      dsimp [ρ₂, P, localCongruence]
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
      exact inSchmidtCone_localCongruence W Iₙ hSep₂
    have hrank1 : HasOperatorRankAtMost 1 ((1 : Matrix (Fin 3) (Fin 3) ℂ) - P) := by
      rw [h1_sub_P]
      exact hasOperatorRankAtMost_pureProj q
    exact inSchmidtCone_of_localProjectionA hPPT.1 hrank1 hproj_cone
  · intro u w horth_u hker_u
    let u' : Fin 2 → ℂ := Wᴴ.mulVec u
    have hqu : star q ⬝ᵥ u = 0 := by
      change star (U_A.mulVec (Pi.single (Fin.last 2) 1)) ⬝ᵥ u = 0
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

/-- **Unconditional Product-Kernel Two-Qutrit (`3 ⊗ 3`) PPT Theorem**:
every `3 ⊗ 3` PPT operator `ρ` having a nonzero product vector `u ⊗ w` (`u ≠ 0`, `w ≠ 0`) in
`ker ρ` or `ker ρ^{T_B}` (including every `3 ⊗ 3` UPB state) has Schmidt number at most `2`
(`InSchmidtCone 2 ρ`), proved unconditionally without importing Woronowicz. -/
theorem inSchmidtCone_two_of_isPPT_fin3_fin3_of_product_kernel
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ)
    {u w : Fin 3 → ℂ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 2 ρ := by
  have hdirect : ∀ {w' : Fin 3 → ℂ}, w' ≠ 0 →
      ρ.mulVec (vecTensor u w') = 0 → InSchmidtCone 2 ρ := by
    intro w' hw' hk
    obtain ⟨v, hv_ne, hvu, _⟩ := exists_orthog_fin3_of_two u u
    obtain ⟨_, ρ₂, hρ₂_PPT, hback, htrans⟩ := fin3_alice_slice_inSchmidtCone_two hPPT hv_ne
    obtain ⟨hu'_ne, hu'_ker⟩ := htrans u w' hvu hk
    exact hback (isSeparable_twoByThree_of_product_kernel hρ₂_PPT (hu'_ne hu) hw' (Or.inl hu'_ker))
  rcases hker with hk | hk_pt
  · exact hdirect hw hk
  · have hPT_PPT : IsPPT (partialTransposeB ρ) :=
      ⟨hPPT.2, by rw [partialTransposeB_partialTransposeB]; exact hPPT.1⟩
    have hk' : ρ.mulVec (vecTensor u (star w)) = 0 := by
      have h := partialTransposeB_mulVec_conj_product_zero hPT_PPT u w hk_pt
      rwa [partialTransposeB_partialTransposeB] at h
    exact hdirect (star_ne_zero.mpr hw) hk'

/-- **Unconditional Two-Orthogonal-Product-Kernel Qutrit–Ququart (`3 ⊗ 4`) PPT Theorem**:
every `3 ⊗ 4` PPT operator `ρ` whose kernel contains two nonzero product vectors `u₁ ⊗ w₁` and
`u₂ ⊗ w₂` with orthogonal Bob factors (`star w₁ ⬝ᵥ w₂ = 0`) lies unconditionally in
`InSchmidtCone 2`. -/
theorem inSchmidtCone_two_of_isPPT_fin3_fin4_of_two_orthog_product_kernels
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u₁ u₂ : Fin 3 → ℂ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    {w₁ w₂ : Fin 4 → ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (horth : star w₁ ⬝ᵥ w₂ = 0)
    (hk₁ : ρ.mulVec (vecTensor u₁ w₁) = 0)
    (hk₂ : ρ.mulVec (vecTensor u₂ w₂) = 0) :
    InSchmidtCone 2 ρ := by
  obtain ⟨v, hv_ne, hv₁, hv₂⟩ := exists_orthog_fin3_of_two u₁ u₂
  obtain ⟨_, ρ₂, hρ₂_PPT, hback, htrans⟩ := fin3_alice_slice_inSchmidtCone_two hPPT hv_ne
  obtain ⟨hu₁'_ne, hk₁'⟩ := htrans u₁ w₁ hv₁ hk₁
  obtain ⟨hu₂'_ne, hk₂'⟩ := htrans u₂ w₂ hv₂ hk₂
  exact hback
    (isSeparable_twoByFour_of_two_orthog_product_kernels hρ₂_PPT
      (hu₁'_ne hu₁) (hu₂'_ne hu₂) hw₁ hw₂ horth hk₁' hk₂')

private theorem not_four_orthog_nonzero_fin3
    (x : Fin 4 → Fin 3 → ℂ) (hx : ∀ k : Fin 4, x k ≠ 0)
    (horth : ∀ i j : Fin 4, i ≠ j → star (x i) ⬝ᵥ x j = 0) : False := by
  let s : Fin 4 → ℝ := fun k => ∑ a : Fin 3, Complex.normSq (x k a)
  have hs_pos : ∀ k : Fin 4, 0 < s k := by
    intro k
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _) ?_
    intro h0; apply hx k; ext a
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp h0.symm a
        (Finset.mem_univ a))
  let r : Fin 4 → ℝ := fun k => Real.sqrt (s k)
  have hr_pos : ∀ k : Fin 4, 0 < r k := fun k => Real.sqrt_pos.mpr (hs_pos k)
  let q : Fin 4 → Fin 3 → ℂ := fun k => (((r k)⁻¹ : ℝ) : ℂ) • x k
  have hq_dot : ∀ i j : Fin 4, star (q i) ⬝ᵥ q j = if i = j then 1 else 0 := by
    intro i j
    change star ((((r i)⁻¹ : ℝ) : ℂ) • x i) ⬝ᵥ ((((r j)⁻¹ : ℝ) : ℂ) • x j) = _
    rw [star_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hx_dot : star (x i) ⬝ᵥ x i = (s i : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, s]
        norm_cast
      rw [hx_dot, Complex.star_def, Complex.conj_ofReal]
      have h1 : (r i)⁻¹ * ((r i)⁻¹ * s i) = 1 := by
        have hrsq : r i * r i = s i := Real.mul_self_sqrt (le_of_lt (hs_pos i))
        rw [← hrsq]
        field_simp [ne_of_gt (hr_pos i)]
      exact_mod_cast h1
    · simp only [hij, ↓reduceIte, horth i j hij, mul_zero]
  let V : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of fun a k => q k a
  have hVV_L : Vᴴ * V = 1 := by
    ext i j
    have h := hq_dot i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, V, Matrix.one_apply] using h
  let P : Matrix (Fin 3) (Fin 3) ℂ := V * Vᴴ
  have hP_herm : Pᴴ = P := by
    dsimp [P]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP_idem : P * P = P := by
    dsimp [P]
    calc
      (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hVV_L, Matrix.mul_one]
  have hP_tr : P.trace = 4 := by
    dsimp [P]
    rw [Matrix.trace_mul_comm, hVV_L]
    simp [Matrix.trace]
  have hP_diag_le : ∀ a : Fin 3, (P a a).re ≤ 1 := by
    intro a
    let w : Fin 3 → ℂ := (1 - P).mulVec (Pi.single a 1)
    have hnn : 0 ≤ (star w ⬝ᵥ w).re := by
      have h1 : star w ⬝ᵥ w = ∑ b : Fin 3, ((Complex.normSq (w b) : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [h1]
      have hre : (∑ b : Fin 3, ((Complex.normSq (w b) : ℝ) : ℂ)).re =
          ∑ b : Fin 3, Complex.normSq (w b) := by
        simp [Fin.sum_univ_three]
      rw [hre]
      exact Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
    have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem, sub_self,
        sub_zero]
    have hdot_eq : star w ⬝ᵥ w = 1 - P a a := by
      have h1 : star w ⬝ᵥ w =
          star (Pi.single a (1 : ℂ)) ⬝ᵥ ((1 - P)ᴴ * (1 - P)).mulVec (Pi.single a 1) := by
        dsimp [w]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_three, Pi.star_apply, star_add, star_mul']
        ring
      rw [h1, hQ]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      fin_cases a <;> simp [Matrix.sub_apply]
    rw [hdot_eq, Complex.sub_re, Complex.one_re] at hnn
    linarith
  have htr_re : (P.trace).re = (P 0 0).re + (P 1 1).re + (P 2 2).re := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have htr_4 : (P.trace).re = 4 := by rw [hP_tr]; norm_num
  linarith [hP_diag_le 0, hP_diag_le 1, hP_diag_le 2, htr_re, htr_4]

/-- **Unconditional Four-Orthogonal-Product-Kernel & Orthogonal-UPB Qutrit–Ququart (`3 ⊗ 4`)
PPT Theorem**:
every `3 ⊗ 4` PPT operator `ρ` whose kernel contains any `4` pairwise-orthogonal nonzero product
vectors `{x_k ⊗ y_k}_{k : Fin 4}` (in particular, every `3 ⊗ 4` orthogonal-UPB state, since every
`3 ⊗ 4` UPB has at least `3 + 4 - 1 = 6 ≥ 4` tiles) lies unconditionally in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_of_isPPT_fin3_fin4_of_four_orthog_product_kernels
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (x : Fin 4 → Fin 3 → ℂ) (y : Fin 4 → Fin 4 → ℂ)
    (hx : ∀ k : Fin 4, x k ≠ 0) (hy : ∀ k : Fin 4, y k ≠ 0)
    (horth : ∀ i j : Fin 4, i ≠ j →
      star (vecTensor (x i) (y i)) ⬝ᵥ vecTensor (x j) (y j) = 0)
    (hker : ∀ k : Fin 4, ρ.mulVec (vecTensor (x k) (y k)) = 0) :
    InSchmidtCone 2 ρ := by
  have hex_pair : ∃ i j : Fin 4, i ≠ j ∧ star (x i) ⬝ᵥ x j ≠ 0 := by
    by_contra hall
    refine not_four_orthog_nonzero_fin3 x hx fun i j hij => ?_
    by_contra hne
    exact hall ⟨i, j, hij, hne⟩
  rcases hex_pair with ⟨i, j, hij, hx_ij⟩
  have hy_ij : star (y i) ⬝ᵥ y j = 0 := by
    have hprod := horth i j hij
    rw [star_vecTensor_dotProduct_vecTensor] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hx_ij
  exact inSchmidtCone_two_of_isPPT_fin3_fin4_of_two_orthog_product_kernels hPPT
    (hx i) (hx j) (hy i) (hy j) hy_ij (hker i) (hker j)

end TruthMines.QuquartPPTSchmidtNumber
