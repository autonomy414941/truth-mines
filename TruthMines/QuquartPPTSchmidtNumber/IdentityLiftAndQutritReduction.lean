import TruthMines.QuquartPPTSchmidtNumber.CoCPAndRankThreeElimination

/-!
# Unconditional `3 ⊗ 4` Non-Factoring Constant-Rank-`3` Elimination and `I_n` Stiefel/Co-CP Theorems

Advances both **Yang–Leung–Tang Question 3.9** (`QutritQuquartPPTSchmidtNumberThree`, `3 ⊗ 4`) and
the single remaining **`I_4`-anchored Schur-lift branch** of **Open Quantum Problems E35**
(`ququartSN3_iff_qutritQuquartSN3_or_exists_identity_schurLift`, `4 ⊗ 4`):

1. **Complete Positivity of `1`-Positive `M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` Maps with Embedded Conjugate
   Annihilation (`isCompletelyPositive_fin2_fin3_of_apply_pureProj_mulVec_star_eq_zero`)**:
   if a `1`-positive linear map `κ' : M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` satisfies
   `∀ u : Fin 2 → ℂ, (κ' (pureProj u)).mulVec (star (E₂₃.mulVec u)) = 0`, homogeneous degree-`(2, 1)`
   polarization and explicit rank-`1` product-vector realization of all skew/last-column coordinates
   `(ξ(0,1) - ξ(1,0), ξ(0,2), ξ(1,2)) ∈ ℂ³` force `choiMatrix κ'` to be positive semidefinite
   (`IsCompletelyPositive κ'`) — with **zero** reliance on Woronowicz's `2 ⊗ 3` theorem.
2. **Unconditional Complete Positivity of Non-Factoring Constant-Rank-`3` Lifts on `M_3(ℂ) → M_4(ℂ)`
   (`isCompletelyPositive_of_constant_rankThree_schurLift_fin3_of_coupling_ne_zero`)**:
   for any `2`-positive constant-rank-`3` lift
   `Φ = trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` whose
   last-row coupling matrix `R i a = D i (Fin.last 3) a.castSucc` is nonzero (`R ≠ 0`), `Φ` is
   **unconditionally completely positive** (`IsCompletelyPositive Φ`), whether `rank(R) = 2`
   (via 3D cross-product `GL_3(ℂ)` frame extension and Section 1) or `rank(R) = 1` (via bipartite
   Choi-swap rank-`1` peel-off and rank-`2` output reduction on `M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`).
   When `R = 0`, `Φ` factors directly as `codomainCongruenceMap E₃₄ Φ₃` for a `2`-positive map
   `Φ₃ : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`, collapsing `3 ⊗ 4` (modulo `3 ⊗ 3`) to the single `A = I_4` branch.
3. **Stiefel `2d × 2d` Matrix-PSD Equivalence & Gauge-Rotated Scalar Co-CP Peel-Off on `A = I_n`
   (`isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef`,
   `isDecomposableMap_choiIdentityLift_of_gaugeCommutatorPeeledMap`,
   `isDecomposableMap_choiIdentityLift_of_scalarCommutatorPeeledMap`)**:
   reformulates `2`-positivity of `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` as uniform
   positive semidefiniteness of the `2d × 2d` Stiefel compressed operators
   `grassmannSchurMatrix κ D V` (`Vᴴ * V = I_2`), and constructs an explicit pseudoinverse-free
   orthogonal gauge family `(c D_i - s K_i, s D_i + c K_i)` (`c² + s² = 1`) of `P + Q^{T_A}`
   co-CP subtractions specializing at `K = 0` (`s² = α ∈ [0, 1]`) to the commutator-difference map
   `C_κ(i, j) + α (D_i D_jᴴ - D_jᴴ D_i)`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped Matrix ComplexOrder

/-! ### Section 1: Complete positivity of `swapChoiMap` and `M_2(ℂ) → M_3(ℂ)` conjugate-annihilating maps -/

private theorem isCompletelyPositive_swapChoiMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hCP : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (swapChoiMap Ψ) := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef] at hCP ⊢
  rw [choiMatrix_swapChoiMap]
  refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
  let η : m × n → ℂ := fun p => ξ (p.2, p.1)
  have hEq : star ξ ⬝ᵥ (swapBipartiteMatrix (choiMatrix Ψ)).mulVec ξ =
      star η ⬝ᵥ (choiMatrix Ψ).mulVec η := by
    simp only [dotProduct, Matrix.mulVec, swapBipartiteMatrix, Fintype.sum_prod_type, η,
      Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    refine congrArg (star (ξ (a, i)) * ·) ?_
    rw [Finset.sum_comm]
  rw [hEq]
  exact hCP.dotProduct_mulVec_nonneg η

/-- Bipartite Choi swap preserves and reflects complete positivity (`IsCompletelyPositive`). -/
theorem isCompletelyPositive_swapChoiMap_iff {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositive (swapChoiMap Φ) ↔ IsCompletelyPositive Φ :=
  ⟨fun h => by simpa only [swapChoiMap_swapChoiMap] using isCompletelyPositive_swapChoiMap h,
   isCompletelyPositive_swapChoiMap⟩

/-- **Complete Positivity of `1`-Positive `M_2(ℂ) → M_3(ℂ)` Maps Annihilating Embedded Conjugate Vectors**:
if `κ' : M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` is `1`-positive and satisfies
`∀ u : Fin 2 → ℂ, (κ' (pureProj u)).mulVec (star (E₂₃.mulVec u)) = 0` where
`E₂₃ = embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)`, then `κ'` is **completely positive**
(proved via polynomial polarization and explicit product-vector realization, without Woronowicz). -/
theorem isCompletelyPositive_fin2_fin3_of_apply_pureProj_mulVec_star_eq_zero
    {κ' : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (hκ' : IsKPositive 1 κ')
    (hann : ∀ u : Fin 2 → ℂ,
      (κ' (pureProj u)).mulVec
        (star ((embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)).mulVec u)) = 0) :
    IsCompletelyPositive κ' := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
  let C := choiMatrix κ'
  have hCH : C.IsHermitian := isHermitian_choiMatrix_of_isKPositive (le_refl 1) hκ'
  have hE_mul : ∀ (u : Fin 2 → ℂ) (b : Fin 3),
      (embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)).mulVec u b =
        if b = 0 then u 0 else if b = 1 then u 1 else 0 := by
    intro u b
    fin_cases b <;>
      simp [embedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpoly : ∀ (a : Fin 3) (u₀ u₁ : ℂ),
      u₀ * star u₀ * star u₀ * C (0, a) (0, 0) +
        u₀ * star u₀ * star u₁ * (C (0, a) (0, 1) + C (0, a) (1, 0)) +
        u₀ * star u₁ * star u₁ * C (0, a) (1, 1) +
        u₁ * star u₀ * star u₀ * C (1, a) (0, 0) +
        u₁ * star u₀ * star u₁ * (C (1, a) (0, 1) + C (1, a) (1, 0)) +
        u₁ * star u₁ * star u₁ * C (1, a) (1, 1) = 0 := by
    intro a u₀ u₁
    let u : Fin 2 → ℂ := ![u₀, u₁]
    have h0 := congrFun (hann u) a
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    simp only [Pi.zero_apply, Pi.star_apply, hE_mul u, apply_eq_sum_choiMatrix κ' (pureProj u),
      Fin.sum_univ_two, pureProj_apply] at h0
    have hu0 : u 0 = u₀ := rfl
    have hu1 : u 1 = u₁ := rfl
    have hb01 : ¬ ((1 : Fin 3) = 0) := by decide
    have hb02 : ¬ ((2 : Fin 3) = 0) := by decide
    have hb12 : ¬ ((2 : Fin 3) = 1) := by decide
    simp only [ite_true, hb01, hb02, hb12, ite_false, star_zero, mul_zero, add_zero, hu0, hu1] at h0
    change _ = (0 : ℂ)
    linear_combination h0
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hCol : ∀ a : Fin 3,
      C (0, a) (0, 0) = 0 ∧ C (1, a) (1, 1) = 0 ∧
        C (0, a) (1, 1) = 0 ∧ C (1, a) (0, 0) = 0 ∧
        C (0, a) (1, 0) = -C (0, a) (0, 1) ∧
        C (1, a) (1, 0) = -C (1, a) (0, 1) := by
    intro a
    have e10 := hpoly a 1 0
    simp only [star_one, star_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero] at e10
    have e01 := hpoly a 0 1
    simp only [star_one, star_zero, mul_zero, zero_mul, mul_one, one_mul, zero_add] at e01
    have g1 := hpoly a 1 1
    rw [e10, e01] at g1
    simp only [star_one, mul_one, one_mul, mul_zero, zero_add, add_zero] at g1
    have gm1 := hpoly a 1 (-1)
    rw [e10, e01] at gm1
    simp only [star_one, star_neg, mul_zero, zero_add, add_zero] at gm1
    have hsum_A2B1 : C (0, a) (1, 1) + (C (1, a) (0, 1) + C (1, a) (1, 0)) = 0 := by
      linear_combination (1 / 2 : ℂ) * g1 + (1 / 2 : ℂ) * gm1
    have hsum_A1B0 : (C (0, a) (0, 1) + C (0, a) (1, 0)) + C (1, a) (0, 0) = 0 := by
      linear_combination (1 / 2 : ℂ) * g1 - (1 / 2 : ℂ) * gm1
    have gi := hpoly a 1 Complex.I
    rw [e10, e01] at gi
    simp only [star_one, hI, mul_zero, zero_add, add_zero] at gi
    have gmi := hpoly a 1 (-Complex.I)
    rw [e10, e01] at gmi
    simp only [star_one, star_neg, hI, neg_neg, mul_zero, zero_add, add_zero] at gmi
    have hdiff_A2B1 : -C (0, a) (1, 1) + (C (1, a) (0, 1) + C (1, a) (1, 0)) = 0 := by
      have hadd : Complex.I ^ 2 * C (0, a) (1, 1) -
          Complex.I ^ 2 * (C (1, a) (0, 1) + C (1, a) (1, 0)) = 0 := by
        linear_combination (1 / 2 : ℂ) * gi + (1 / 2 : ℂ) * gmi
      rw [Complex.I_sq] at hadd
      linear_combination hadd
    have hc011 : C (0, a) (1, 1) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsum_A2B1 - (1 / 2 : ℂ) * hdiff_A2B1
    have hB1 : C (1, a) (0, 1) + C (1, a) (1, 0) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsum_A2B1 + (1 / 2 : ℂ) * hdiff_A2B1
    have hdiff_A1B0 : (C (0, a) (0, 1) + C (0, a) (1, 0)) - C (1, a) (0, 0) = 0 := by
      have hsub : -Complex.I ^ 2 * (C (0, a) (0, 1) + C (0, a) (1, 0)) +
          Complex.I ^ 2 * C (1, a) (0, 0) = 0 := by
        linear_combination (Complex.I / 2) * gi - (Complex.I / 2) * gmi
      rw [Complex.I_sq] at hsub
      linear_combination hsub
    have hc100 : C (1, a) (0, 0) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsum_A1B0 - (1 / 2 : ℂ) * hdiff_A1B0
    have hA1 : C (0, a) (0, 1) + C (0, a) (1, 0) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsum_A1B0 + (1 / 2 : ℂ) * hdiff_A1B0
    refine ⟨e10, e01, hc011, hc100, ?_, ?_⟩
    · linear_combination hA1
    · linear_combination hB1
  have hC00 : ∀ p : Fin 2 × Fin 3, C p (0, 0) = 0 := by
    rintro ⟨i, a⟩; fin_cases i
    · exact (hCol a).1
    · exact (hCol a).2.2.2.1
  have hC11 : ∀ p : Fin 2 × Fin 3, C p (1, 1) = 0 := by
    rintro ⟨i, a⟩; fin_cases i
    · exact (hCol a).2.2.1
    · exact (hCol a).2.1
  have hC10 : ∀ p : Fin 2 × Fin 3, C p (1, 0) = -C p (0, 1) := by
    rintro ⟨i, a⟩; fin_cases i
    · exact (hCol a).2.2.2.2.1
    · exact (hCol a).2.2.2.2.2
  have hHer : ∀ p q : Fin 2 × Fin 3, C q p = star (C p q) := fun p q => by
    have h := congrFun (congrFun hCH q) p
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hR00 : ∀ q : Fin 2 × Fin 3, C (0, 0) q = 0 := fun q => by
    rw [hHer q (0, 0), hC00 q, star_zero]
  have hR11 : ∀ q : Fin 2 × Fin 3, C (1, 1) q = 0 := fun q => by
    rw [hHer q (1, 1), hC11 q, star_zero]
  have hR10 : ∀ q : Fin 2 × Fin 3, C (1, 0) q = -C (0, 1) q := fun q => by
    rw [hHer q (1, 0), hHer q (0, 1), hC10 q, star_neg]
  have hmulVec_reduced : ∀ (ξ : Fin 2 × Fin 3 → ℂ) (p : Fin 2 × Fin 3),
      C.mulVec ξ p =
        C p (0, 1) * (ξ (0, 1) - ξ (1, 0)) +
          C p (0, 2) * ξ (0, 2) + C p (1, 2) * ξ (1, 2) := by
    intro ξ p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, hC00 p, hC11 p, hC10 p]
    ring
  have hquad_eq : ∀ (ξ η : Fin 2 × Fin 3 → ℂ),
      η (0, 1) - η (1, 0) = ξ (0, 1) - ξ (1, 0) →
      η (0, 2) = ξ (0, 2) →
      η (1, 2) = ξ (1, 2) →
      star ξ ⬝ᵥ C.mulVec ξ = star η ⬝ᵥ C.mulVec η := by
    intro ξ η h01 h02 h12
    have hmv : ∀ p : Fin 2 × Fin 3, C.mulVec ξ p = C.mulVec η p := fun p => by
      rw [hmulVec_reduced ξ p, hmulVec_reduced η p, h01, h02, h12]
    have hmv00 : C.mulVec η (0, 0) = 0 := by
      rw [hmulVec_reduced, hR00, hR00, hR00]; ring
    have hmv11 : C.mulVec η (1, 1) = 0 := by
      rw [hmulVec_reduced, hR11, hR11, hR11]; ring
    have hmv10 : C.mulVec η (1, 0) = -C.mulVec η (0, 1) := by
      rw [hmulVec_reduced, hmulVec_reduced, hR10, hR10, hR10]; ring
    have hexp : ∀ ζ : Fin 2 × Fin 3 → ℂ,
        star ζ ⬝ᵥ C.mulVec η =
          star (ζ (0, 1) - ζ (1, 0)) * C.mulVec η (0, 1) +
            star (ζ (0, 2)) * C.mulVec η (0, 2) +
            star (ζ (1, 2)) * C.mulVec η (1, 2) := fun ζ => by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        Pi.star_apply, hmv00, hmv11, hmv10, star_sub]
      ring
    have hleft : star ξ ⬝ᵥ C.mulVec ξ = star ξ ⬝ᵥ C.mulVec η := by
      refine congrArg (star ξ ⬝ᵥ ·) (funext hmv)
    rw [hleft, hexp ξ, hexp η, h01, h02, h12]
  refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
  let α : ℂ := ξ (0, 1) - ξ (1, 0)
  let β₀ : ℂ := ξ (0, 2)
  let β₁ : ℂ := ξ (1, 2)
  by_cases hβ₀ : β₀ ≠ 0
  · let x : Fin 2 → ℂ := ![β₀, β₁]
    let y : Fin 3 → ℂ := ![0, α / β₀, 1]
    rw [hquad_eq ξ (vecTensor x y) (by
        simp [vecTensor, x, y, α, β₀, mul_div_cancel₀ _ hβ₀])
      (by simp [vecTensor, x, y, β₀])
      (by simp [vecTensor, x, y, β₁])]
    exact choiMatrix_dotProduct_nonneg_of_isKPositive hκ' (hasSchmidtRankAtMost_vecTensor x y)
  · push Not at hβ₀
    by_cases hβ₁ : β₁ ≠ 0
    · let x : Fin 2 → ℂ := ![0, β₁]
      let y : Fin 3 → ℂ := ![-(α / β₁), 0, 1]
      rw [hquad_eq ξ (vecTensor x y) (by
          simp [vecTensor, x, y, α, β₁, mul_div_cancel₀ _ hβ₁])
        (by simp [vecTensor, x, y, β₀, hβ₀])
        (by simp [vecTensor, x, y, β₁])]
      exact choiMatrix_dotProduct_nonneg_of_isKPositive hκ' (hasSchmidtRankAtMost_vecTensor x y)
    · push Not at hβ₁
      let x : Fin 2 → ℂ := ![1, 0]
      let y : Fin 3 → ℂ := ![0, α, 0]
      rw [hquad_eq ξ (vecTensor x y) (by simp [vecTensor, x, y, α])
        (by simp [vecTensor, x, y, β₀, hβ₀])
        (by simp [vecTensor, x, y, β₁, hβ₁])]
      exact choiMatrix_dotProduct_nonneg_of_isKPositive hκ' (hasSchmidtRankAtMost_vecTensor x y)

/-! ### Section 2: Unconditional elimination of non-factoring constant-rank-`3` lifts on `3 ⊗ 4` -/

private def cross3Vec (r₀ r₁ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![r₀ 1 * r₁ 2 - r₀ 2 * r₁ 1,
    r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2,
    r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0]

private theorem hasOperatorRankAtMost_two_of_posSemidef_mulVec_eq_zero
    {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) {z : Fin 3 → ℂ}
    (hz : z ≠ 0) (hmv : M.mulVec z = 0) :
    HasOperatorRankAtMost 2 M := by
  classical
  apply hasOperatorRankAtMost_of_posSemidef_card_pos_eigenvalues_le hM
  by_contra hnot_le2
  have hle3 : (Finset.univ.filter (fun b : Fin 3 => hM.1.eigenvalues b ≠ 0)).card ≤ 3 := by
    simpa [Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter (fun b : Fin 3 => hM.1.eigenvalues b ≠ 0)))
  have hcard3 : (Finset.univ.filter (fun b : Fin 3 => hM.1.eigenvalues b ≠ 0)).card = 3 := by
    omega
  have huniv : Finset.univ.filter (fun b : Fin 3 => hM.1.eigenvalues b ≠ 0) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard3)
  have hall_ne : ∀ b : Fin 3, hM.1.eigenvalues b ≠ 0 := fun b => by
    have hmem : b ∈ Finset.univ.filter (fun c : Fin 3 => hM.1.eigenvalues c ≠ 0) := by
      rw [huniv]; exact Finset.mem_univ b
    exact (Finset.mem_filter.mp hmem).2
  let U : Matrix (Fin 3) (Fin 3) ℂ := (hM.1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.1.eigenvectorUnitary.2
  have hUh_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.1.eigenvectorUnitary.2
  have hspec : M = U * Matrix.diagonal (fun a => (hM.1.eigenvalues a : ℂ)) * Uᴴ := by
    have hs := hM.1.spectral_theorem
    have hU : ((Unitary.conjStarAlgAut ℂ (Matrix (Fin 3) (Fin 3) ℂ)) hM.1.eigenvectorUnitary)
        (Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues)) =
        U * Matrix.diagonal (fun a => (hM.1.eigenvalues a : ℂ)) * Uᴴ := rfl
    exact hs.trans hU
  have hdiag0 : (Matrix.diagonal (fun a => (hM.1.eigenvalues a : ℂ))).mulVec (Uᴴ.mulVec z) = 0 := by
    have h1 : Uᴴ.mulVec (M.mulVec z) = 0 := by rw [hmv, Matrix.mulVec_zero]
    rw [hspec] at h1
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUh_mul, Matrix.one_mul] using h1
  have hUz0 : Uᴴ.mulVec z = 0 := by
    ext b
    have hb := congrFun hdiag0 b
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hb
    have hneC : (hM.1.eigenvalues b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hall_ne b)
    exact (mul_eq_zero.mp hb).resolve_left hneC
  apply hz
  calc
    z = (1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec z := (Matrix.one_mulVec z).symm
    _ = (U * Uᴴ).mulVec z := by rw [hU_mul]
    _ = U.mulVec (Uᴴ.mulVec z) := (Matrix.mulVec_mulVec z U Uᴴ).symm
    _ = 0 := by rw [hUz0, Matrix.mulVec_zero]

/-- **Unconditional Complete Positivity of Non-Factoring Constant-Rank-`3` Lifts on `M_3(ℂ) → M_4(ℂ)`**:
if `Φ = trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is
`2`-positive (`κ : M_2(ℂ) →ₗ[ℂ] M_4(ℂ)` `1`-positive, `∀ i, D i * rankThreeProj4 = D i`), maps
every nonzero pure state `pureProj v` to operator rank at most `3`, and has nonzero last-row
coupling `R = (fun i a => D i (Fin.last 3) a.castSucc) ≠ 0`, then `Φ` is **completely positive**
(`IsCompletelyPositive Φ`) — with **zero** reliance on Woronowicz's `2 ⊗ 3` theorem. -/
theorem isCompletelyPositive_of_constant_rankThree_schurLift_fin3_of_coupling_ne_zero
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hκ1 : IsKPositive 1 κ)
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ}
    (hDP : ∀ i : Fin 2, D i * rankThreeProj4 = D i)
    (hΦ2 : IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D))
    (hrank3 : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      HasOperatorRankAtMost 3
        ((trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D) (pureProj v)))
    (hR_ne : (fun (i : Fin 2) (a : Fin 3) => D i (Fin.last 3) a.castSucc) ≠ 0) :
    IsCompletelyPositive (trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D) := by
  classical
  let E₃₄ : Matrix (Fin 4) (Fin 3) ℂ := embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
  let E₂₃ : Matrix (Fin 3) (Fin 2) ℂ := embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
  let κ₃ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    codomainCongruenceMap E₃₄ᴴ κ
  let R : Matrix (Fin 2) (Fin 3) ℂ := fun i a => D i (Fin.last 3) a.castSucc
  let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
  obtain ⟨hκ_eq, hκ₃_1, _, hann, hswap⟩ :=
    rankThreeLift_kappa_factors_and_annihilates hκ1 hDP hrank3
  change κ = codomainCongruenceMap E₃₄ κ₃ at hκ_eq
  change IsKPositive 1 κ₃ at hκ₃_1
  change ∀ u : Fin 2 → ℂ, (κ₃ (pureProj u)).mulVec (star (Rᵀ.mulVec u)) = 0 at hann
  change swapChoiMap Φ (pureProj (Pi.single (Fin.last 3) (1 : ℂ))) =
    (E₂₃ * R) * (E₂₃ * R)ᴴ at hswap
  let w : Fin 3 → ℂ := cross3Vec (R 0) (R 1)
  by_cases hw_ne : w ≠ 0
  · let G : Matrix (Fin 3) (Fin 3) ℂ := fun a j =>
      if j = 0 then R 0 a else if j = 1 then R 1 a else star (w a)
    have hdetG : G.det =
        ((Complex.normSq (w 0) + Complex.normSq (w 1) + Complex.normSq (w 2) : ℝ) : ℂ) := by
      rw [Matrix.det_fin_three]
      have hns : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * star z := fun z =>
        (Complex.mul_conj z).symm
      push_cast
      rw [hns (w 0), hns (w 1), hns (w 2)]
      have h10 : ¬ ((1 : Fin 3) = 0) := by decide
      have h20 : ¬ ((2 : Fin 3) = 0) := by decide
      have h21 : ¬ ((2 : Fin 3) = 1) := by decide
      simp only [G, w, cross3Vec, ite_true, h10, h20, h21, ite_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hw_sum_pos : 0 < Complex.normSq (w 0) + Complex.normSq (w 1) + Complex.normSq (w 2) := by
      have hex : ∃ a : Fin 3, w a ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw_ne (funext hall)
      rcases hex with ⟨a, ha⟩
      have h0 : 0 ≤ Complex.normSq (w 0) := Complex.normSq_nonneg _
      have h1 : 0 ≤ Complex.normSq (w 1) := Complex.normSq_nonneg _
      have h2 : 0 ≤ Complex.normSq (w 2) := Complex.normSq_nonneg _
      fin_cases a
      · have hp : 0 < Complex.normSq (w 0) := Complex.normSq_pos.mpr ha; linarith
      · have hp : 0 < Complex.normSq (w 1) := Complex.normSq_pos.mpr ha; linarith
      · have hp : 0 < Complex.normSq (w 2) := Complex.normSq_pos.mpr ha; linarith
    have hG_unit : IsUnit G.det := by
      rw [isUnit_iff_ne_zero, hdetG]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hw_sum_pos)
    have hGt_unit : IsUnit Gᵀ.det := by
      rwa [Matrix.det_transpose]
    have hGE : ∀ u : Fin 2 → ℂ, G.mulVec (E₂₃.mulVec u) = Rᵀ.mulVec u := by
      intro u
      ext a
      fin_cases a <;>
        simp [G, E₂₃, embedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, mul_comm]
    let κ' : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      codomainCongruenceMap Gᵀ κ₃
    have hκ'_1 : IsKPositive 1 κ' := isKPositive_codomainCongruenceMap Gᵀ hκ₃_1
    have hκ'_ann : ∀ u : Fin 2 → ℂ,
        (κ' (pureProj u)).mulVec (star (E₂₃.mulVec u)) = 0 := by
      intro u
      change (Gᵀ * κ₃ (pureProj u) * (Gᵀ)ᴴ).mulVec (star (E₂₃.mulVec u)) = 0
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hGtH : (Gᵀ)ᴴ.mulVec (star (E₂₃.mulVec u)) = star (Rᵀ.mulVec u) := by
        rw [← hGE u]
        ext b
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
          Fin.sum_univ_three, Pi.star_apply, star_add, star_mul', mul_comm]
      rw [hGtH, hann u, Matrix.mulVec_zero]
    have hκ'_CP : IsCompletelyPositive κ' :=
      isCompletelyPositive_fin2_fin3_of_apply_pureProj_mulVec_star_eq_zero hκ'_1 hκ'_ann
    have hGt_inv : (Gᵀ)⁻¹ * Gᵀ = 1 := Matrix.nonsing_inv_mul Gᵀ hGt_unit
    have hκ₃_eq : codomainCongruenceMap (Gᵀ)⁻¹ κ' = κ₃ := by
      dsimp [κ']
      rw [codomainCongruenceMap_comp, hGt_inv, codomainCongruenceMap_one]
    have hκ₃_CP : IsCompletelyPositive κ₃ := by
      rw [← hκ₃_eq]
      exact isCompletelyPositive_codomainCongruenceMap (Gᵀ)⁻¹ hκ'_CP
    have hκ_CP : IsCompletelyPositive κ := by
      rw [hκ_eq]
      exact isCompletelyPositive_codomainCongruenceMap E₃₄ hκ₃_CP
    have hP3_psd : rankThreeProj4.PosSemidef := canonicalProj_posSemidef 4 3
    have hPinP3 : psdPseudoInv rankThreeProj4 = rankThreeProj4 :=
      psdPseudoInv_eq_self_of_isHermitian_idempotent (canonicalProj_isHermitian 4 3)
        (canonicalProj_mul_self 4 3)
    have hLift_CP : IsCompletelyPositive (choiRankLift rankThreeProj4 D) :=
      isCompletelyPositive_choiRankLift hP3_psd (fun i => by
        rw [hPinP3, hDP i, hDP i])
    exact isCompletelyPositive_add (isCompletelyPositive_trivialLift Fin.castSuccEmb hκ_CP) hLift_CP
  · push Not at hw_ne
    have hminor : ∀ a b : Fin 3, R 0 a * R 1 b = R 0 b * R 1 a := by
      intro a b
      have hw0 : R 0 1 * R 1 2 - R 0 2 * R 1 1 = 0 := congrFun hw_ne 0
      have hw1 : R 0 2 * R 1 0 - R 0 0 * R 1 2 = 0 := congrFun hw_ne 1
      have hw2 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 0 := congrFun hw_ne 2
      fin_cases a <;> fin_cases b
      · rfl
      · change R 0 0 * R 1 1 = R 0 1 * R 1 0; linear_combination hw2
      · change R 0 0 * R 1 2 = R 0 2 * R 1 0; linear_combination -hw1
      · change R 0 1 * R 1 0 = R 0 0 * R 1 1; linear_combination -hw2
      · rfl
      · change R 0 1 * R 1 2 = R 0 2 * R 1 1; linear_combination hw0
      · change R 0 2 * R 1 0 = R 0 0 * R 1 2; linear_combination hw1
      · change R 0 2 * R 1 1 = R 0 1 * R 1 2; linear_combination -hw0
      · rfl
    have hfactorR : ∃ (uR : Fin 2 → ℂ) (r : Fin 3 → ℂ),
        uR ≠ 0 ∧ r ≠ 0 ∧ ∀ (i : Fin 2) (a : Fin 3), R i a = uR i * r a := by
      by_cases hR0 : R 0 = 0
      · have hR1 : R 1 ≠ 0 := by
          intro hR1
          apply hR_ne
          ext i a
          fin_cases i
          · exact congrFun hR0 a
          · exact congrFun hR1 a
        refine ⟨![0, 1], R 1, ?_, hR1, ?_⟩
        · intro h; have h1 := congrFun h 1; norm_num at h1
        · intro i a; fin_cases i
          · simp [congrFun hR0 a]
          · simp
      · have hex0 : ∃ a₀ : Fin 3, R 0 a₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hR0 (funext hall)
        rcases hex0 with ⟨a₀, ha₀⟩
        refine ⟨![1, R 1 a₀ / R 0 a₀], R 0, ?_, hR0, ?_⟩
        · intro h; have h1 := congrFun h 0; norm_num at h1
        · intro i a; fin_cases i
          · simp
          · change R 1 a = (R 1 a₀ / R 0 a₀) * R 0 a
            have hm := hminor a₀ a
            calc
              R 1 a = (R 0 a₀ * R 1 a) / R 0 a₀ := by
                rw [mul_div_cancel_left₀ _ ha₀]
              _ = (R 0 a * R 1 a₀) / R 0 a₀ := by rw [hm]
              _ = (R 1 a₀ / R 0 a₀) * R 0 a := by ring
    rcases hfactorR with ⟨uR, r, huR_ne, hr_ne, hR_eq⟩
    let v₀ : Fin 3 → ℂ := E₂₃.mulVec uR
    have hv₀_apply : ∀ p : Fin 3, v₀ p = if p = 0 then uR 0 else if p = 1 then uR 1 else 0 := by
      intro p
      fin_cases p <;>
        simp [v₀, E₂₃, embedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      apply huR_ne
      ext i
      fin_cases i
      · have h0 := congrFun hv0 0; simpa [hv₀_apply] using h0
      · have h1 := congrFun hv0 1; simpa [hv₀_apply] using h1
    let cR : ℝ := ∑ a : Fin 3, Complex.normSq (r a)
    have hcR_pos : 0 < cR := by
      have hex : ∃ a : Fin 3, r a ≠ 0 := by
        by_contra hall; push Not at hall; exact hr_ne (funext hall)
      rcases hex with ⟨a, ha⟩
      have h0 : 0 ≤ Complex.normSq (r 0) := Complex.normSq_nonneg _
      have h1 : 0 ≤ Complex.normSq (r 1) := Complex.normSq_nonneg _
      have h2 : 0 ≤ Complex.normSq (r 2) := Complex.normSq_nonneg _
      dsimp [cR]
      rw [Fin.sum_univ_three]
      fin_cases a
      · have hp : 0 < Complex.normSq (r 0) := Complex.normSq_pos.mpr ha; linarith
      · have hp : 0 < Complex.normSq (r 1) := Complex.normSq_pos.mpr ha; linarith
      · have hp : 0 < Complex.normSq (r 2) := Complex.normSq_pos.mpr ha; linarith
    have hcR_eq : ((cR : ℝ) : ℂ) = ∑ a : Fin 3, r a * star (r a) := by
      dsimp [cR]
      push_cast
      refine Finset.sum_congr rfl fun a _ => (Complex.mul_conj (r a)).symm
    let e₃ : Fin 4 → ℂ := Pi.single (Fin.last 3) (1 : ℂ)
    have hpure_e₃ : pureProj e₃ = Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pureProj, e₃]
    have hA₀_eq : swapChoiMap Φ (Matrix.single (Fin.last 3) (Fin.last 3) 1) =
        ((cR : ℝ) : ℂ) • pureProj v₀ := by
      rw [← hpure_e₃, hswap, hcR_eq]
      ext p q
      have hER : ∀ (p' : Fin 3) (a : Fin 3), (E₂₃ * R) p' a = v₀ p' * r a := by
        intro p' a
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hR_eq, v₀, Matrix.mulVec, dotProduct]
        ring
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, pureProj_apply,
        smul_eq_mul, hER, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hA₀_rank2 : HasOperatorRankAtMost 2
        (swapChoiMap Φ (Matrix.single (Fin.last 3) (Fin.last 3) 1)) := by
      refine ⟨![((cR : ℝ) : ℂ) • v₀, 0], ![v₀, 0], fun p q => ?_⟩
      rw [hA₀_eq]
      simp [Fin.sum_univ_two, pureProj_apply, mul_assoc]
    have hswap2 : IsKPositive 2 (swapChoiMap Φ) := (isKPositive_swapChoiMap_iff 2 Φ).mpr hΦ2
    have hnot_mem : Fin.last 3 ∉ Set.range (Fin.castSuccEmb : Fin 3 ↪ Fin 4) := by
      rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
    have hcover : ∀ b : Fin 4, b ≠ Fin.last 3 →
        b ∈ Set.range (Fin.castSuccEmb : Fin 3 ↪ Fin 4) := by
      intro b hb
      exact ⟨b.castPred hb, by simp [Fin.castSucc_castPred]⟩
    rcases choi_peelOff_kPositive_exact_of_hasOperatorRankAtMost (le_refl 2) hswap2
        (Fin.last 3) Fin.castSuccEmb hnot_mem hcover hA₀_rank2 with
      ⟨hΨ_CP, _, hΘ2, hswap_decomp⟩
    let Ψ_CP := choiPeelMap (swapChoiMap Φ) (Fin.last 3)
    let Θ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      congruenceMap E₃₄ (swapChoiMap Φ - Ψ_CP)
    change IsCompletelyPositive Ψ_CP at hΨ_CP
    change IsKPositive 2 Θ at hΘ2
    change swapChoiMap Φ = Ψ_CP + trivialLift Fin.castSuccEmb Θ at hswap_decomp
    let Θ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ := swapChoiMap Θ
    have hΘ'2 : IsKPositive 2 Θ' := (isKPositive_swapChoiMap_iff 2 Θ).mpr hΘ2
    let e₂ : Fin 3 → ℂ := Pi.single (Fin.last 2) (1 : ℂ)
    have he₂_ne : e₂ ≠ 0 := fun h => by
      have h1 := congrFun h (Fin.last 2); simp [e₂] at h1
    have hpure_e₂ : pureProj e₂ = Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pureProj, e₂]
    let z : Fin 3 → ℂ := star r
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hr_ne
      ext a
      have ha := congrFun hz0 a
      have hst := congrArg star ha
      simpa [z] using hst
    have hM_psd : (Θ' (pureProj e₂)).PosSemidef :=
      apply_pureProj_posSemidef_of_isKPositive (by decide : 1 ≤ 2) hΘ'2 e₂
    let A₀ : Matrix (Fin 3) (Fin 3) ℂ := swapChoiMap Φ (Matrix.single (Fin.last 3) (Fin.last 3) 1)
    have hA₀_her : A₀.IsHermitian :=
      (apply_single_self_posSemidef_of_isKPositive (by decide : 1 ≤ 2) hswap2 (Fin.last 3)).1
    have hs_pos : 0 < ∑ q : Fin 3, Complex.normSq (v₀ q) := by
      have hex : ∃ q : Fin 3, v₀ q ≠ 0 := by
        by_contra hall; push Not at hall; exact hv₀_ne (funext hall)
      rcases hex with ⟨q, hq⟩
      have h0 : 0 ≤ Complex.normSq (v₀ 0) := Complex.normSq_nonneg _
      have h1 : 0 ≤ Complex.normSq (v₀ 1) := Complex.normSq_nonneg _
      have h2 : 0 ≤ Complex.normSq (v₀ 2) := Complex.normSq_nonneg _
      rw [Fin.sum_univ_three]
      fin_cases q
      · have hp : 0 < Complex.normSq (v₀ 0) := Complex.normSq_pos.mpr hq; linarith
      · have hp : 0 < Complex.normSq (v₀ 1) := Complex.normSq_pos.mpr hq; linarith
      · have hp : 0 < Complex.normSq (v₀ 2) := Complex.normSq_pos.mpr hq; linarith
    let sC : ℂ := ((∑ q : Fin 3, Complex.normSq (v₀ q) : ℝ) : ℂ)
    have hsC_ne : sC ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hsC_eq : star v₀ ⬝ᵥ v₀ = sC := by
      dsimp [sC, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm]
      exact Complex.mul_conj (v₀ q)
    have hA₀_mulVec : A₀.mulVec v₀ = (((cR : ℝ) : ℂ) * sC) • v₀ := by
      dsimp only [A₀]
      rw [hA₀_eq, Matrix.smul_mulVec, pureProj_mulVec, hsC_eq, smul_smul]
    have hRow2 : ∀ (a : Fin 3) (q : Fin 3),
        swapChoiMap Φ (Matrix.single a.castSucc (Fin.last 3) 1) (Fin.last 2) q =
          star (r a) * star (v₀ q) := by
      intro a q
      have hcs : swapChoiMap Φ (Matrix.single a.castSucc (Fin.last 3) 1) (Fin.last 2) q =
          Φ (Matrix.single (Fin.last 2) q 1) a.castSucc (Fin.last 3) := by
        rw [← choiMatrix_apply (swapChoiMap Φ) (a.castSucc, Fin.last 2) (Fin.last 3, q),
          choiMatrix_swapChoiMap, swapBipartiteMatrix, choiMatrix_apply]
      rw [hcs]
      have htr_last : ∀ q' : Fin 3,
          trivialLift (Fin.castSuccEmb : Fin 2 ↪ Fin 3) κ
            (Matrix.single (Fin.last 2) q' (1 : ℂ)) = 0 := by
        intro q'
        have hzero : (E₂₃ᴴ * Matrix.single (Fin.last 2) q' (1 : ℂ) * E₂₃ᴴᴴ) = 0 := by
          ext i j
          fin_cases i <;> fin_cases j <;> fin_cases q' <;>
            simp [E₂₃, embedMatrix, Matrix.mul_apply, Fin.sum_univ_three]
        change κ (E₂₃ᴴ * Matrix.single (Fin.last 2) q' (1 : ℂ) * E₂₃ᴴᴴ) = 0
        rw [hzero, map_zero]
      have hΦ_last : Φ (Matrix.single (Fin.last 2) q 1) a.castSucc (Fin.last 3) =
          choiMatrix (choiRankLift rankThreeProj4 D) (Fin.last 2, a.castSucc) (q, Fin.last 3) := by
        change (trivialLift Fin.castSuccEmb κ (Matrix.single (Fin.last 2) q 1) +
            choiRankLift rankThreeProj4 D (Matrix.single (Fin.last 2) q 1))
            a.castSucc (Fin.last 3) = _
        rw [Matrix.add_apply, htr_last q, Matrix.zero_apply, zero_add, choiMatrix_apply]
      rw [hΦ_last, choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply]
      refine Fin.lastCases ?_ (fun q' => ?_) q
      · simp only [Fin.lastCases_last]
        have hp30 : rankThreeProj4 a.castSucc (Fin.last 3) = 0 := by fin_cases a <;> rfl
        have hv20 : v₀ (Fin.last 2) = 0 := by
          change v₀ 2 = 0
          simp [hv₀_apply]
        rw [hp30, hv20, star_zero, mul_zero]
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.conjTranspose_apply]
        change star (R q' a) = star (r a) * star (v₀ q'.castSucc)
        rw [hR_eq q' a, star_mul']
        fin_cases q'
        · change star (uR 0) * star (r a) = star (r a) * star (v₀ 0)
          rw [hv₀_apply 0]; simp [mul_comm]
        · change star (uR 1) * star (r a) = star (r a) * star (v₀ 1)
          rw [hv₀_apply 1]
          have h10 : ¬ ((1 : Fin 3) = 0) := by decide
          simp [h10, mul_comm]
    have hΘ'_entry : ∀ a b : Fin 3,
        Θ' (pureProj e₂) a b =
          (if a = b then (1 : ℂ) else 0) -
            star (r a) * r b * (star v₀ ⬝ᵥ (psdPseudoInv A₀).mulVec v₀) := by
      intro a b
      rw [hpure_e₂, ← choiMatrix_apply Θ' (Fin.last 2, a) (Fin.last 2, b),
        choiMatrix_swapChoiMap, swapBipartiteMatrix, choiMatrix_apply]
      have hEab : E₃₄ * Matrix.single a b (1 : ℂ) * E₃₄ᴴ = Matrix.single a.castSucc b.castSucc 1 := by
        ext x y
        simp only [E₃₄, embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.single_apply]
        simp only [Fin.castSuccEmb_apply]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · by_cases hax : a.castSucc = x <;> by_cases hby : b.castSucc = y <;>
              simp [hax, hby]
          · intro l _ hl
            have hal : ¬ (a = l) := hl.symm
            simp [hal]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          have hbk : ¬ (b = k) := hk.symm
          simp [hbk]
        · intro h; exact absurd (Finset.mem_univ _) h
      change (swapChoiMap Φ (E₃₄ * Matrix.single a b 1 * E₃₄ᴴ) -
          Ψ_CP (E₃₄ * Matrix.single a b 1 * E₃₄ᴴ)) (Fin.last 2) (Fin.last 2) = _
      rw [hEab, Matrix.sub_apply]
      have hΦ_diag : swapChoiMap Φ (Matrix.single a.castSucc b.castSucc 1)
          (Fin.last 2) (Fin.last 2) = if a = b then (1 : ℂ) else 0 := by
        rw [← choiMatrix_apply _ (a.castSucc, Fin.last 2) (b.castSucc, Fin.last 2),
          choiMatrix_swapChoiMap, swapBipartiteMatrix, choiMatrix_apply]
        have htr : trivialLift (Fin.castSuccEmb : Fin 2 ↪ Fin 3) κ
            (Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ)) = 0 := by
          have hzero : (E₂₃ᴴ * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * E₂₃ᴴᴴ) = 0 := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [E₂₃, embedMatrix, Matrix.mul_apply, Fin.sum_univ_three]
          change κ (E₂₃ᴴ * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * E₂₃ᴴᴴ) = 0
          rw [hzero, map_zero]
        change (trivialLift Fin.castSuccEmb κ (Matrix.single (Fin.last 2) (Fin.last 2) 1) +
            choiRankLift rankThreeProj4 D (Matrix.single (Fin.last 2) (Fin.last 2) 1))
            a.castSucc b.castSucc = _
        rw [Matrix.add_apply, htr, Matrix.zero_apply, zero_add,
          ← choiMatrix_apply _ (Fin.last 2, a.castSucc) (Fin.last 2, b.castSucc),
          choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply]
        simp only [Fin.lastCases_last]
        fin_cases a <;> fin_cases b <;> rfl
      have hΨ_val : Ψ_CP (Matrix.single a.castSucc b.castSucc 1) (Fin.last 2) (Fin.last 2) =
          star (r a) * r b * (star v₀ ⬝ᵥ (psdPseudoInv A₀).mulVec v₀) := by
        have hpeel : Ψ_CP (Matrix.single a.castSucc b.castSucc 1) =
            swapChoiMap Φ (Matrix.single a.castSucc (Fin.last 3) 1) *
              psdPseudoInv A₀ *
              swapChoiMap Φ (Matrix.single (Fin.last 3) b.castSucc 1) := by
          exact choiPeelMap_single (swapChoiMap Φ) (Fin.last 3) a.castSucc b.castSucc
        have hcol_adj : swapChoiMap Φ (Matrix.single (Fin.last 3) b.castSucc 1) =
            (swapChoiMap Φ (Matrix.single b.castSucc (Fin.last 3) 1))ᴴ :=
          (apply_single_conjTranspose_of_isKPositive (by decide : 1 ≤ 2) hswap2
            b.castSucc (Fin.last 3)).symm
        let Pinv : Matrix (Fin 3) (Fin 3) ℂ := psdPseudoInv A₀
        change Ψ_CP (Matrix.single a.castSucc b.castSucc 1) (Fin.last 2) (Fin.last 2) =
          star (r a) * r b * (star v₀ ⬝ᵥ Pinv.mulVec v₀)
        rw [hpeel, hcol_adj]
        change (swapChoiMap Φ (Matrix.single a.castSucc (Fin.last 3) 1) * Pinv *
            (swapChoiMap Φ (Matrix.single b.castSucc (Fin.last 3) 1))ᴴ)
            (Fin.last 2) (Fin.last 2) =
          star (r a) * r b * (star v₀ ⬝ᵥ Pinv.mulVec v₀)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hRow2, star_mul', star_star,
          dotProduct, Matrix.mulVec, Pi.star_apply]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        ring
      rw [hΦ_diag, hΨ_val]
    have hpinv_quad : ((cR : ℝ) : ℂ) * (star v₀ ⬝ᵥ (psdPseudoInv A₀).mulVec v₀) = 1 := by
      have hself : A₀ * psdPseudoInv A₀ * A₀ = A₀ := self_mul_psdPseudoInv_mul_self hA₀_her
      have h1 : star v₀ ⬝ᵥ (A₀ * psdPseudoInv A₀ * A₀).mulVec v₀ = star v₀ ⬝ᵥ A₀.mulVec v₀ :=
        congrArg (star v₀ ⬝ᵥ ·) (congrFun (congrArg Matrix.mulVec hself) v₀)
      have hrhs : star v₀ ⬝ᵥ A₀.mulVec v₀ = ((cR : ℝ) : ℂ) * sC * sC := by
        rw [hA₀_mulVec, dotProduct_smul, hsC_eq, smul_eq_mul, mul_assoc]
      have hlhs : star v₀ ⬝ᵥ (A₀ * psdPseudoInv A₀ * A₀).mulVec v₀ =
          (((cR : ℝ) : ℂ) * sC) * (((cR : ℝ) : ℂ) * sC) *
            (star v₀ ⬝ᵥ (psdPseudoInv A₀).mulVec v₀) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA₀_mulVec,
          Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul]
        rw [← star_mulVec_dotProduct_of_isHermitian hA₀_her, hA₀_mulVec, star_smul, smul_dotProduct]
        have hcR_st : star (((cR : ℝ) : ℂ) * sC) = ((cR : ℝ) : ℂ) * sC := by
          dsimp [sC]
          simp
        rw [hcR_st]
        simp only [smul_eq_mul]
        ring
      rw [hlhs, hrhs] at h1
      have hcR_ne : ((cR : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcR_pos)
      have hcs2_ne : (((cR : ℝ) : ℂ) * sC * sC) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hcR_ne hsC_ne) hsC_ne
      apply mul_right_cancel₀ hcs2_ne
      calc
        ((cR : ℝ) : ℂ) * (star v₀ ⬝ᵥ (psdPseudoInv A₀).mulVec v₀) * (((cR : ℝ) : ℂ) * sC * sC)
            = (((cR : ℝ) : ℂ) * sC) * (((cR : ℝ) : ℂ) * sC) *
                (star v₀ ⬝ᵥ (psdPseudoInv A₀).mulVec v₀) := by ring
        _ = ((cR : ℝ) : ℂ) * sC * sC := h1
        _ = 1 * (((cR : ℝ) : ℂ) * sC * sC) := (one_mul _).symm
    have hquad_z0 : star z ⬝ᵥ (Θ' (pureProj e₂)).mulVec z = 0 := by
      let μ : ℂ := star v₀ ⬝ᵥ (psdPseudoInv A₀).mulVec v₀
      have hΘ'_μ : ∀ a b : Fin 3,
          Θ' (pureProj e₂) a b = (if a = b then (1 : ℂ) else 0) - star (r a) * r b * μ :=
        hΘ'_entry
      have hμ : ((cR : ℝ) : ℂ) * μ = 1 := hpinv_quad
      simp only [dotProduct, Matrix.mulVec, hΘ'_μ, z, Pi.star_apply, star_star]
      have h1 : (∑ a : Fin 3, r a * ∑ b : Fin 3, (if a = b then (1 : ℂ) else 0) * star (r b)) =
          ((cR : ℝ) : ℂ) := by
        rw [hcR_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ a : Fin 3, r a * ∑ b : Fin 3,
          (star (r a) * r b * μ) * star (r b)) =
          ((cR : ℝ) : ℂ) * (((cR : ℝ) : ℂ) * μ) := by
        rw [hcR_eq]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by ring
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [h1, h2, hμ, mul_one, sub_self]
    have hmv_z0 : (Θ' (pureProj e₂)).mulVec z = 0 :=
      (posSemidef_dotProduct_mulVec_eq_zero_iff hM_psd z).mp hquad_z0
    have hΘ'_rank2 : HasOperatorRankAtMost 2 (Θ' (pureProj e₂)) :=
      hasOperatorRankAtMost_two_of_posSemidef_mulVec_eq_zero hM_psd hz_ne hmv_z0
    have hΘ'_CP : IsCompletelyPositive Θ' :=
      isCompletelyPositive_of_isTwoPositive_fin3_rankAtMost_two hΘ'2 he₂_ne hΘ'_rank2
    have hΘ_CP : IsCompletelyPositive Θ := (isCompletelyPositive_swapChoiMap_iff Θ).mp hΘ'_CP
    have hswap_CP : IsCompletelyPositive (swapChoiMap Φ) := by
      rw [hswap_decomp]
      exact isCompletelyPositive_add hΨ_CP (isCompletelyPositive_trivialLift Fin.castSuccEmb hΘ_CP)
    exact (isCompletelyPositive_swapChoiMap_iff Φ).mp hswap_CP

/-- **Exact `M_3(ℂ) → M_3(ℂ)` Factorization of Zero-Coupling Constant-Rank-`3` Lifts on `3 ⊗ 4`**:
when the last-row coupling `R i a = D i (Fin.last 3) a.castSucc` vanishes (`R = 0`), any
constant-rank-`3` lift `Φ = trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D` on
`M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` factors completely through `E₃₄ = embedMatrix Fin.castSuccEmb` as
`Φ = codomainCongruenceMap E₃₄ (codomainCongruenceMap E₃₄ᴴ Φ)`. -/
theorem factors_through_fin3_of_constant_rankThree_schurLift_fin3_of_coupling_eq_zero
    {κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hκ1 : IsKPositive 1 κ)
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ}
    (hDP : ∀ i : Fin 2, D i * rankThreeProj4 = D i)
    (hrank3 : ∀ v : Fin 3 → ℂ, v ≠ 0 →
      HasOperatorRankAtMost 3
        ((trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D) (pureProj v)))
    (hR0 : (fun (i : Fin 2) (a : Fin 3) => D i (Fin.last 3) a.castSucc) = 0) :
    let E₃₄ : Matrix (Fin 4) (Fin 3) ℂ := embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
    let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
    Φ = codomainCongruenceMap E₃₄ (codomainCongruenceMap E₃₄ᴴ Φ) := by
  intro E₃₄ Φ
  obtain ⟨hκ_eq, _, _, _, _⟩ := rankThreeLift_kappa_factors_and_annihilates hκ1 hDP hrank3
  change κ = codomainCongruenceMap E₃₄ (codomainCongruenceMap E₃₄ᴴ κ) at hκ_eq
  have hP3 : E₃₄ * E₃₄ᴴ = rankThreeProj4 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [E₃₄, embedMatrix, rankThreeProj4, canonicalProj, Matrix.mul_apply,
        Fin.sum_univ_three]
  have hD_col : ∀ (i : Fin 2) (a : Fin 4), D i a (Fin.last 3) = 0 := by
    intro i a
    have h := congrFun (congrFun (hDP i) a) (Fin.last 3)
    rw [← h, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc0 : rankThreeProj4 c (Fin.last 3) = 0 := by fin_cases c <;> rfl
    rw [hc0, mul_zero]
  have hD_row : ∀ (i : Fin 2) (b : Fin 4), D i (Fin.last 3) b = 0 := by
    intro i b
    fin_cases b
    · exact congrFun (congrFun hR0 i) 0
    · exact congrFun (congrFun hR0 i) 1
    · exact congrFun (congrFun hR0 i) 2
    · exact hD_col i (Fin.last 3)
  have hP3D : ∀ i : Fin 2, rankThreeProj4 * D i = D i := by
    intro i
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    have hr3 : D i 3 b = 0 := hD_row i b
    fin_cases a <;> dsimp only <;>
      simp [rankThreeProj4, canonicalProj, hr3]
  rw [codomainCongruenceMap_comp, hP3]
  have hP3H : rankThreeProj4ᴴ = rankThreeProj4 := canonicalProj_isHermitian 4 3
  have hP3_sq : rankThreeProj4 * rankThreeProj4 = rankThreeProj4 := canonicalProj_mul_self 4 3
  have hP3E : rankThreeProj4 * E₃₄ = E₃₄ := by
    rw [← hP3, Matrix.mul_assoc, embedMatrix_conjTranspose_mul_self, Matrix.mul_one]
  have hEP3 : E₃₄ᴴ * rankThreeProj4 = E₃₄ᴴ := by
    rw [← hP3, ← Matrix.mul_assoc, embedMatrix_conjTranspose_mul_self, Matrix.one_mul]
  have hDhP3 : ∀ i : Fin 2, (D i)ᴴ * rankThreeProj4 = (D i)ᴴ := fun i => by
    calc
      (D i)ᴴ * rankThreeProj4 = (rankThreeProj4 * D i)ᴴ := by
        rw [Matrix.conjTranspose_mul, hP3H]
      _ = (D i)ᴴ := by rw [hP3D i]
  have hP3Dh : ∀ i : Fin 2, rankThreeProj4 * (D i)ᴴ = (D i)ᴴ := fun i => by
    calc
      rankThreeProj4 * (D i)ᴴ = (D i * rankThreeProj4)ᴴ := by
        rw [Matrix.conjTranspose_mul, hP3H]
      _ = (D i)ᴴ := by rw [hDP i]
  apply LinearMap.ext
  intro X
  change Φ X = rankThreeProj4 * Φ X * rankThreeProj4ᴴ
  rw [hP3H]
  let E₂₃ : Matrix (Fin 3) (Fin 2) ℂ := embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
  have htriv_proj : rankThreeProj4 * trivialLift Fin.castSuccEmb κ X * rankThreeProj4 =
      trivialLift Fin.castSuccEmb κ X := by
    let Y : Matrix (Fin 2) (Fin 2) ℂ := E₂₃ᴴ * X * E₂₃ᴴᴴ
    change rankThreeProj4 * κ Y * rankThreeProj4 = κ Y
    rw [hκ_eq]
    change rankThreeProj4 * (E₃₄ * codomainCongruenceMap E₃₄ᴴ κ Y * E₃₄ᴴ) * rankThreeProj4 =
      E₃₄ * codomainCongruenceMap E₃₄ᴴ κ Y * E₃₄ᴴ
    calc
      rankThreeProj4 * (E₃₄ * codomainCongruenceMap E₃₄ᴴ κ Y * E₃₄ᴴ) * rankThreeProj4
          = (rankThreeProj4 * E₃₄) * codomainCongruenceMap E₃₄ᴴ κ Y * (E₃₄ᴴ * rankThreeProj4) := by
            simp only [Matrix.mul_assoc]
      _ = E₃₄ * codomainCongruenceMap E₃₄ᴴ κ Y * E₃₄ᴴ := by rw [hP3E, hEP3]
  have hlift_proj : rankThreeProj4 * choiRankLift rankThreeProj4 D X * rankThreeProj4 =
      choiRankLift rankThreeProj4 D X := by
    have hblk_proj : ∀ i j : Fin 3,
        let B : Matrix (Fin 4) (Fin 4) ℂ :=
          Fin.lastCases
            (Fin.lastCases rankThreeProj4 (fun j' => (D j')ᴴ) j)
            (fun i' => Fin.lastCases (D i')
              (fun j' => D i' * psdPseudoInv rankThreeProj4 * (D j')ᴴ) j) i
        rankThreeProj4 * B * rankThreeProj4 = B := by
      intro i j B
      dsimp only [B]
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.lastCases_last]; rw [hP3_sq, hP3_sq]
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; rw [hP3Dh j', hDhP3 j']
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; rw [hP3D i', hDP i']
        · simp only [Fin.lastCases_castSucc]
          calc
            rankThreeProj4 * (D i' * psdPseudoInv rankThreeProj4 * (D j')ᴴ) * rankThreeProj4
                = (rankThreeProj4 * D i') * psdPseudoInv rankThreeProj4 *
                    ((D j')ᴴ * rankThreeProj4) := by simp only [Matrix.mul_assoc]
            _ = D i' * psdPseudoInv rankThreeProj4 * (D j')ᴴ := by rw [hP3D i', hDhP3 j']
    have hCL_eq : choiRankLift rankThreeProj4 D X =
        ∑ i : Fin 3, ∑ j : Fin 3, X i j •
          Fin.lastCases
            (Fin.lastCases rankThreeProj4 (fun j' => (D j')ᴴ) j)
            (fun i' => Fin.lastCases (D i')
              (fun j' => D i' * psdPseudoInv rankThreeProj4 * (D j')ᴴ) j) i := by
      ext a b
      rw [apply_eq_sum_choiMatrix, choiRankLift, choiMatrix_mapOfChoi]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      fin_cases i <;> fin_cases j <;> rfl
    rw [hCL_eq]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hblk_proj i j]
  change (trivialLift Fin.castSuccEmb κ X + choiRankLift rankThreeProj4 D X) =
    rankThreeProj4 * (trivialLift Fin.castSuccEmb κ X + choiRankLift rankThreeProj4 D X) *
      rankThreeProj4
  rw [Matrix.mul_add, Matrix.add_mul, htriv_proj, hlift_proj]

/-- **Elimination of the Constant-Rank-`3` Branch for `3 ⊗ 4` Modulo `M_3(ℂ) → M_3(ℂ)` `2`-Positivity**
(without Woronowicz's `2 ⊗ 3` theorem directly, and completely unconditionally when `R ≠ 0`):
if every `2`-positive linear map `M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` is decomposable (Yang–Leung–Tang 2016),
then no `2`-positive indecomposable constant-rank-`3` Schur lift `M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` exists. -/
theorem not_exists_constant_rankThree_schurLift_fin3_of_qutritTwoPositiveDecomposable
    (h33 : ∀ Ψ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      IsKPositive 2 Ψ → IsDecomposableMap Ψ) :
    ¬ ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
        (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
        IsKPositive 1 κ ∧ ¬ IsDecomposableMap κ ∧
          (∀ i : Fin 2, D i * rankThreeProj4 = D i) ∧
          let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
          IsKPositive 2 Φ ∧ ¬ IsDecomposableMap Φ ∧
            ∀ v : Fin 3 → ℂ, v ≠ 0 → HasOperatorRankAtMost 3 (Φ (pureProj v)) := by
  rintro ⟨κ, D, hκ1, _, hDP, hΦ2, hΦ_nd, hrank3⟩
  let R : Matrix (Fin 2) (Fin 3) ℂ := fun i a => D i (Fin.last 3) a.castSucc
  by_cases hR : R ≠ 0
  · exact hΦ_nd (isDecomposableMap_of_isCompletelyPositive
      (isCompletelyPositive_of_constant_rankThree_schurLift_fin3_of_coupling_ne_zero
        hκ1 hDP hΦ2 hrank3 hR))
  · push Not at hR
    let E₃₄ : Matrix (Fin 4) (Fin 3) ℂ := embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
    let Φ := trivialLift Fin.castSuccEmb κ + choiRankLift rankThreeProj4 D
    have hfac : Φ = codomainCongruenceMap E₃₄ (codomainCongruenceMap E₃₄ᴴ Φ) :=
      factors_through_fin3_of_constant_rankThree_schurLift_fin3_of_coupling_eq_zero
        hκ1 hDP hrank3 hR
    have hΦ₃_2 : IsKPositive 2 (codomainCongruenceMap E₃₄ᴴ Φ) :=
      isKPositive_codomainCongruenceMap E₃₄ᴴ hΦ2
    have hΦ₃_dec : IsDecomposableMap (codomainCongruenceMap E₃₄ᴴ Φ) := h33 _ hΦ₃_2
    apply hΦ_nd
    change IsDecomposableMap Φ
    rw [hfac]
    exact isDecomposableMap_codomainCongruenceMap E₃₄ hΦ₃_dec

/-! ### Section 3: Stiefel `2d × 2d` matrix-PSD equivalence and gauge-rotated co-CP peel-off on `A = I_n` -/

/-- Compressed `2d × 2d` Stiefel/Grassmannian Schur operator on `ℂ^d ⊗ ℂ²` associated to an
`I_n`-anchored lift `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` and a `2`-frame
`V : Matrix n (Fin 2) ℂ`: block `(i, j)` (`2 × 2`) equals
`Vᴴ * (κ (E_{i,j}) + D_i * (1 - V * Vᴴ) * D_jᴴ) * V`. -/
def grassmannSchurMatrix {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ)
    (V : Matrix n (Fin 2) ℂ) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  fun p q =>
    (Vᴴ * (κ (Matrix.single p.1 q.1 (1 : ℂ)) +
      D p.1 * ((1 : Matrix n n ℂ) - V * Vᴴ) * (D q.1)ᴴ) * V) p.2 q.2

/-- **Stiefel `2d × 2d` Matrix-PSD Characterization of `2`-Positivity for `I_{r+2}`-Anchored Lifts**:
for any `1`-positive linear map `κ : M_d(ℂ) →ₗ[ℂ] M_{r+2}(ℂ)` and coupling blocks
`D : Fin d → M_{r+2}(ℂ)`, the `I_{r+2}`-anchored lift
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is `2`-positive if and only if for every
isometric `2`-frame `V : Matrix (Fin (r + 2)) (Fin 2) ℂ` (`Vᴴ * V = 1`), the `2d × 2d` operator
`grassmannSchurMatrix κ D V` is positive semidefinite. -/
theorem isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef {d r : ℕ}
    {κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ}
    (hκ : IsKPositive 1 κ)
    (D : Fin d → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) :
    IsKPositive 2 (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix _ _ ℂ) D) ↔
      ∀ V : Matrix (Fin (r + 2)) (Fin 2) ℂ, Vᴴ * V = 1 →
        (grassmannSchurMatrix κ D V).PosSemidef := by
  rw [isTwoPositive_choiIdentityLift_iff_orthonormal hκ D]
  have hframe : ∀ (e₁ e₂ : Fin (r + 2) → ℂ),
      let V : Matrix (Fin (r + 2)) (Fin 2) ℂ := Matrix.of fun b s => if s = 0 then e₁ b else e₂ b
      (star e₁ ⬝ᵥ e₁ = 1 ∧ star e₂ ⬝ᵥ e₂ = 1 ∧ star e₁ ⬝ᵥ e₂ = 0) ↔ Vᴴ * V = 1 := by
    intro e₁ e₂ V
    constructor
    · rintro ⟨h11, h22, h12⟩
      ext s t
      rw [Matrix.mul_apply]
      fin_cases s <;> fin_cases t
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h11
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h12
      · have h21 : star e₂ ⬝ᵥ e₁ = 0 := by
          have hst := congrArg star h12
          simpa [dotProduct, star_sum, star_mul', mul_comm] using hst
        simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h21
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h22
    · intro hV
      have h00 := congrFun (congrFun hV 0) 0
      have h11 := congrFun (congrFun hV 1) 1
      have h01 := congrFun (congrFun hV 0) 1
      rw [Matrix.mul_apply, Matrix.one_apply] at h00 h11 h01
      refine ⟨?_, ?_, ?_⟩
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h00
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h11
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h01
  have hquad : ∀ (V : Matrix (Fin (r + 2)) (Fin 2) ℂ), Vᴴ * V = 1 →
      ∀ (ξ : Fin d × Fin 2 → ℂ),
      let e₁ : Fin (r + 2) → ℂ := fun b => V b 0
      let e₂ : Fin (r + 2) → ℂ := fun b => V b 1
      let u₁ : Fin d → ℂ := fun i => ξ (i, 0)
      let u₂ : Fin d → ℂ := fun i => ξ (i, 1)
      let ψ := vecTensor u₁ e₁ + vecTensor u₂ e₂
      let y := choiCouplingVec D ψ
      star ξ ⬝ᵥ (grassmannSchurMatrix κ D V).mulVec ξ =
        star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ +
          ((∑ b : Fin (r + 2),
            Complex.normSq ((y - (star e₁ ⬝ᵥ y) • e₁ - (star e₂ ⬝ᵥ y) • e₂) b) : ℝ) : ℂ) := by
    intro V hV ξ e₁ e₂ u₁ u₂ ψ y
    let Pperp : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ := 1 - V * Vᴴ
    have hPperp_her : Pperpᴴ = Pperp := by
      dsimp [Pperp]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have hPperp_sq : Pperp * Pperp = Pperp := by
      dsimp [Pperp]
      have hVVV : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
        calc
          V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ := by rw [hV]
          _ = V * Vᴴ := by rw [Matrix.mul_one]
      calc
        ((1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) - V * Vᴴ) * (1 - V * Vᴴ)
            = (1 - V * Vᴴ) - (1 - V * Vᴴ) * (V * Vᴴ) := by
              rw [Matrix.mul_sub, Matrix.mul_one]
        _ = (1 - V * Vᴴ) - (V * Vᴴ - V * Vᴴ * (V * Vᴴ)) := by
              rw [Matrix.sub_mul, Matrix.one_mul]
        _ = 1 - V * Vᴴ := by rw [hVVV, sub_self, sub_zero]
    let LV : Matrix (Fin d × Fin (r + 2)) (Fin d × Fin 2) ℂ :=
      kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) V
    let TD : Matrix (Fin (r + 2)) (Fin d × Fin 2) ℂ :=
      Matrix.of fun c q => (Pperp * (D q.1)ᴴ * V) c q.2
    have hLV_ξ : LV.mulVec ξ = ψ := by
      ext ⟨j, b⟩
      simp only [LV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp [ψ, vecTensor, u₁, u₂, e₁, e₂, mul_comm]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hTD_ξ : TD.mulVec ξ = Pperp.mulVec y := by
      ext c
      have h1 : TD.mulVec ξ c = ∑ j : Fin d, ((Pperp * (D j)ᴴ * V).mulVec (fun s => ξ (j, s))) c := by
        simp [TD, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [h1]
      have h2 : Pperp.mulVec y c =
          ∑ j : Fin d, (Pperp * (D j)ᴴ).mulVec (fun b => ψ (j, b)) c := by
        dsimp [y, choiCouplingVec]
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_mulVec]
      rw [h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv : V.mulVec (fun s => ξ (j, s)) = fun b => ψ (j, b) := by
        ext b
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ψ, vecTensor, u₁, u₂, e₁, e₂, mul_comm]
      rw [← Matrix.mulVec_mulVec, hv]
    have hGS_decomp : grassmannSchurMatrix κ D V =
        LVᴴ * choiMatrix κ * LV + TDᴴ * TD := by
      ext ⟨i, s⟩ ⟨j, t⟩
      simp only [grassmannSchurMatrix, Matrix.add_apply]
      have h1 : (Vᴴ * (κ (Matrix.single i j 1) + D i * Pperp * (D j)ᴴ) * V) s t =
          (Vᴴ * κ (Matrix.single i j 1) * V) s t + (Vᴴ * (D i * Pperp * (D j)ᴴ) * V) s t := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      change (Vᴴ * (κ (Matrix.single i j 1) + D i * Pperp * (D j)ᴴ) * V) s t = _
      rw [h1]
      congr 1
      · simp only [LV, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, Matrix.one_apply, choiMatrix_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, one_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hTD_prod : (TDᴴ * TD) (i, s) (j, t) =
            (Vᴴ * (D i * (Pperpᴴ * Pperp) * (D j)ᴴ) * V) s t := by
          have hsub : (TDᴴ * TD) (i, s) (j, t) =
              (((Pperp * (D i)ᴴ * V)ᴴ * (Pperp * (D j)ᴴ * V)) s t) := by
            rw [Matrix.mul_apply, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [TD, Matrix.conjTranspose_apply, Matrix.of_apply]
          rw [hsub]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          have hassoc : Vᴴ * ((D i * Pperpᴴ) * (Pperp * (D j)ᴴ * V)) =
              Vᴴ * (D i * (Pperpᴴ * Pperp) * (D j)ᴴ) * V := by
            simp only [Matrix.mul_assoc]
          rw [← hassoc]
          simp only [Matrix.mul_assoc]
        rw [hTD_prod, hPperp_her, hPperp_sq]
    have hPperp_y : ∀ c : Fin (r + 2),
        Pperp.mulVec y c = (y - (star e₁ ⬝ᵥ y) • e₁ - (star e₂ ⬝ᵥ y) • e₂) c := by
      intro c
      have h1 : Pperp.mulVec y c = y c - (V * Vᴴ).mulVec y c := by
        dsimp [Pperp]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      rw [h1]
      have h2 : (V * Vᴴ).mulVec y c = (star e₁ ⬝ᵥ y) * e₁ c + (star e₂ ⬝ᵥ y) * e₂ c := by
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Pi.star_apply, e₁, e₂]
        ring
      rw [h2]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have star_dot_conj_mulVec : ∀ {α β : Type} [Fintype α] [Fintype β]
        (M : Matrix α β ℂ) (w : β → ℂ) (v : α → ℂ),
        star w ⬝ᵥ Mᴴ.mulVec v = star (M.mulVec w) ⬝ᵥ v := by
      intro α β _ _ M w v
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [hGS_decomp, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        star_dot_conj_mulVec LV ξ ((choiMatrix κ * LV).mulVec ξ),
        ← Matrix.mulVec_mulVec, hLV_ξ]
    · rw [← Matrix.mulVec_mulVec, star_dot_conj_mulVec TD ξ (TD.mulVec ξ), hTD_ξ]
      have hstar_self : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
        rw [mul_comm]
        exact Complex.mul_conj z
      rw [dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Pi.star_apply, hPperp_y c, hstar_self]
  constructor
  · intro horth V hV
    let e₁ : Fin (r + 2) → ℂ := fun b => V b 0
    let e₂ : Fin (r + 2) → ℂ := fun b => V b 1
    have hV_eq : Matrix.of (fun b (s : Fin 2) => if s = 0 then e₁ b else e₂ b) = V := by
      ext b s; fin_cases s <;> rfl
    obtain ⟨h11, h22, h12⟩ := (hframe e₁ e₂).mpr (by rwa [hV_eq])
    refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
    rw [hquad V hV ξ]
    have hre := horth e₁ e₂ h11 h22 h12 (fun i => ξ (i, 0)) (fun i => ξ (i, 1))
    have hCH : (choiMatrix κ).IsHermitian :=
      isHermitian_choiMatrix_of_isKPositive (le_refl 1) hκ
    let ψ := vecTensor (fun i => ξ (i, 0)) e₁ + vecTensor (fun i => ξ (i, 1)) e₂
    have him0 : (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ).im = 0 := by
      have hst : star (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ) = star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ := by
        calc
          star (star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ)
              = star ((choiMatrix κ).mulVec ψ) ⬝ᵥ ψ := by
                simp [dotProduct, star_sum, mul_comm]
          _ = star ψ ⬝ᵥ (choiMatrix κ).mulVec ψ :=
                star_mulVec_dotProduct_of_isHermitian hCH ψ ψ
      exact Complex.conj_eq_iff_im.mp hst
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    exact ⟨hre, him0.symm⟩
  · intro hGS e₁ e₂ h11 h22 h12 u₁ u₂
    let V : Matrix (Fin (r + 2)) (Fin 2) ℂ := Matrix.of fun b s => if s = 0 then e₁ b else e₂ b
    have hV : Vᴴ * V = 1 := (hframe e₁ e₂).mp ⟨h11, h22, h12⟩
    let ξ : Fin d × Fin 2 → ℂ := fun p => if p.2 = 0 then u₁ p.1 else u₂ p.1
    have hnn := (hGS V hV).dotProduct_mulVec_nonneg ξ
    have hq := hquad V hV ξ
    have he₁_eq : (fun b => V b 0) = e₁ := rfl
    have he₂_eq : (fun b => V b 1) = e₂ := rfl
    have hu₁_eq : (fun i => ξ (i, 0)) = u₁ := rfl
    have hu₂_eq : (fun i => ξ (i, 1)) = u₂ := rfl
    rw [hq, he₁_eq, he₂_eq, hu₁_eq, hu₂_eq] at hnn
    have hre := (Complex.le_def.mp hnn).1
    simpa only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] using hre

/-- Reduced `d × d` linear map obtained by pseudoinverse-free orthogonal gauge co-CP peeling
`A_i = c • D_i - s • K_i`, `B_iᴴ = s • D_i + c • K_i` (`c, s ∈ ℝ`, `c² + s² = 1`) from
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D`. -/
def gaugeCommutatorPeeledMap {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D K : Fin d → Matrix n n ℂ)
    (c s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
  mapOfChoi <| Matrix.of fun p q : Fin d × n =>
    (κ (Matrix.single p.1 q.1 (1 : ℂ)) + D p.1 * (D q.1)ᴴ -
      (((c : ℂ) • D p.1 - (s : ℂ) • K p.1) * ((c : ℂ) • D q.1 - (s : ℂ) • K q.1)ᴴ) -
      (((s : ℂ) • (D q.1)ᴴ + (c : ℂ) • (K q.1)ᴴ) *
        ((s : ℂ) • (D p.1)ᴴ + (c : ℂ) • (K p.1)ᴴ)ᴴ)) p.2 q.2

/-- Special case `K = 0`, `s² = α ∈ [0, 1]` of `gaugeCommutatorPeeledMap`: $(i, j)$ Choi block equals
`κ(E_{i,j}) + α (D_i D_jᴴ - D_jᴴ D_i)`. -/
def scalarCommutatorPeeledMap {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ)
    (α : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ :=
  mapOfChoi <| Matrix.of fun p q : Fin d × n =>
    (κ (Matrix.single p.1 q.1 (1 : ℂ)) +
      (α : ℂ) • (D p.1 * (D q.1)ᴴ - (D q.1)ᴴ * D p.1)) p.2 q.2

/-- **Pseudoinverse-Free Gauge-Rotated Co-CP Peel-Off Theorem on `A = I_n`**:
for any `c, s : ℝ` with `c ^ 2 + s ^ 2 = 1` and any gauge blocks `K : Fin d → M_n(ℂ)`, if
`gaugeCommutatorPeeledMap κ D K c s` is decomposable, then
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is **decomposable**. -/
theorem isDecomposableMap_choiIdentityLift_of_gaugeCommutatorPeeledMap
    {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D K : Fin d → Matrix n n ℂ)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hdec : IsDecomposableMap (gaugeCommutatorPeeledMap κ D K c s)) :
    IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D) := by
  let E_d : Matrix (Fin (d + 1)) (Fin d) ℂ := embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hC₀⟩ :=
    (isDecomposableMap_iff_exists_posSemidef (gaugeCommutatorPeeledMap κ D K c s)).mp hdec
  let L₁ : Matrix (Fin (d + 1) × n) n ℂ := Matrix.of fun p x =>
    (Fin.lastCases (motive := fun _ => Matrix n n ℂ) ((c : ℂ) • (1 : Matrix n n ℂ))
      (fun i => (c : ℂ) • D i - (s : ℂ) • K i) p.1) p.2 x
  let L₂ : Matrix (Fin (d + 1) × n) n ℂ := Matrix.of fun p x =>
    (Fin.lastCases (motive := fun _ => Matrix n n ℂ) ((s : ℂ) • (1 : Matrix n n ℂ))
      (fun i => (s : ℂ) • (D i)ᴴ + (c : ℂ) • (K i)ᴴ) p.1) p.2 x
  let P_lift : Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ := L₁ * L₁ᴴ
  let Q_lift : Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ := L₂ * L₂ᴴ
  let P : Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ :=
    localCongruence E_d (1 : Matrix n n ℂ) P₀ + P_lift
  let Q : Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ :=
    localCongruence E_d (1 : Matrix n n ℂ) Q₀ + Q_lift
  have hP_psd : P.PosSemidef :=
    (localCongruence_posSemidef E_d 1 hP₀).add (Matrix.posSemidef_self_mul_conjTranspose L₁)
  have hQ_psd : Q.PosSemidef :=
    (localCongruence_posSemidef E_d 1 hQ₀).add (Matrix.posSemidef_self_mul_conjTranspose L₂)
  rw [isDecomposableMap_iff_exists_posSemidef]
  refine ⟨P, Q, hP_psd, hQ_psd, ?_⟩
  have hPin1 : psdPseudoInv (1 : Matrix n n ℂ) = 1 :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent Matrix.isHermitian_one (Matrix.mul_one 1)
  have hloc_gen : ∀ (M : Matrix (Fin d × n) (Fin d × n) ℂ)
      (p₁ : Fin (d + 1)) (p₂ : n) (q₁ : Fin (d + 1)) (q₂ : n),
      localCongruence E_d (1 : Matrix n n ℂ) M (p₁, p₂) (q₁, q₂) =
        Fin.lastCases 0 (fun p' => Fin.lastCases 0 (fun q' => M (p', p₂) (q', q₂)) q₁) p₁ := by
    intro M p₁ p₂ q₁ q₂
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
          · intro y _ hy
            have hby : ¬ (q₂ = y) := hy.symm
            simp [hby]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          have hne : ¬ (k.castSucc = q'.castSucc) := fun h => hk (Fin.castSucc_inj.mp h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hPT_loc : partialTransposeA (localCongruence E_d (1 : Matrix n n ℂ) Q₀) =
      localCongruence E_d (1 : Matrix n n ℂ) (partialTransposeA Q₀) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change localCongruence E_d (1 : Matrix n n ℂ) Q₀ (j, a) (i, b) =
      localCongruence E_d (1 : Matrix n n ℂ) (partialTransposeA Q₀) (i, a) (j, b)
    rw [hloc_gen Q₀ j a i b, hloc_gen (partialTransposeA Q₀) i a j b]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;>
      refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      simp [partialTransposeA]
  have hloc_add : localCongruence E_d (1 : Matrix n n ℂ) P₀ +
      localCongruence E_d (1 : Matrix n n ℂ) (partialTransposeA Q₀) =
      localCongruence E_d (1 : Matrix n n ℂ) (choiMatrix (gaugeCommutatorPeeledMap κ D K c s)) := by
    rw [hC₀]
    ext p q
    simp only [localCongruence, Matrix.add_apply, Matrix.mul_apply, add_mul, mul_add,
      Finset.sum_add_distrib]
  have hcsC : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by
    exact_mod_cast hcs
  have hst_c : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hst_s : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
  dsimp only [P, Q]
  have hPTA_add : partialTransposeA (localCongruence E_d (1 : Matrix n n ℂ) Q₀ + Q_lift) =
      partialTransposeA (localCongruence E_d (1 : Matrix n n ℂ) Q₀) + partialTransposeA Q_lift := by
    ext p q
    simp [partialTransposeA]
  rw [hPTA_add, hPT_loc]
  have rearrange : (localCongruence E_d (1 : Matrix n n ℂ) P₀ + P_lift) +
      (localCongruence E_d (1 : Matrix n n ℂ) (partialTransposeA Q₀) + partialTransposeA Q_lift) =
      (localCongruence E_d (1 : Matrix n n ℂ) P₀ +
        localCongruence E_d (1 : Matrix n n ℂ) (partialTransposeA Q₀)) +
        (P_lift + partialTransposeA Q_lift) := by
    abel
  rw [rearrange, hloc_add]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [choiMatrix_add, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    hloc_gen (choiMatrix (gaugeCommutatorPeeledMap κ D K c s)) i a j b]
  have htriv_entry : choiMatrix (trivialLift Fin.castSuccEmb κ) (i, a) (j, b) =
      Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' => κ (Matrix.single i' j' 1) a b) j) i := by
    rw [choiMatrix_apply]
    have hE_single : ∀ (p q : Fin (d + 1)),
        E_dᴴ * Matrix.single p q (1 : ℂ) * E_dᴴᴴ =
          Matrix.of fun x y : Fin d => if x.castSucc = p ∧ y.castSucc = q then 1 else 0 := by
      intro p q
      ext x y
      simp only [E_d, embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply, Matrix.of_apply, Matrix.conjTranspose_conjTranspose]
      simp only [Fin.castSuccEmb_apply]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · by_cases hxp : x.castSucc = p <;> by_cases hyq : y.castSucc = q <;> simp [hxp, hyq]
        · intro l _ hl
          have hpl : ¬ (p = l) := hl.symm
          simp [hpl]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hqk : ¬ (q = k) := hk.symm
        simp [hqk]
      · intro h; exact absurd (Finset.mem_univ _) h
    change κ (E_dᴴ * Matrix.single i j (1 : ℂ) * E_dᴴᴴ) a b = _
    rw [hE_single i j]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have h0 : (Matrix.of fun x y : Fin d =>
          if x.castSucc = Fin.last d ∧ y.castSucc = j then (1 : ℂ) else 0) =
          (0 : Matrix (Fin d) (Fin d) ℂ) := by
        ext x y; simp [Fin.castSucc_ne_last]
      rw [h0, map_zero, Matrix.zero_apply, Fin.lastCases_last]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · have h0 : (Matrix.of fun x y : Fin d =>
            if x.castSucc = i'.castSucc ∧ y.castSucc = Fin.last d then (1 : ℂ) else 0) =
            (0 : Matrix (Fin d) (Fin d) ℂ) := by
          ext x y; simp [Fin.castSucc_ne_last]
        rw [h0, map_zero, Matrix.zero_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
      · have h1 : (Matrix.of fun x y : Fin d =>
            if x.castSucc = i'.castSucc ∧ y.castSucc = j'.castSucc then (1 : ℂ) else 0) =
            Matrix.single i' j' (1 : ℂ) := by
          ext x y
          simp [Matrix.single_apply, Fin.castSucc_inj, eq_comm]
        rw [h1, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  rw [htriv_entry]
  unfold choiRankLift gaugeCommutatorPeeledMap
  rw [choiMatrix_mapOfChoi, hPin1]
  have hPTA_Qlift : partialTransposeA Q_lift (i, a) (j, b) = (L₂ * L₂ᴴ) (j, a) (i, b) := by
    simp [partialTransposeA, Q_lift]
  rw [hPTA_Qlift]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- (last, last)
      simp only [Fin.lastCases_last, Matrix.of_apply, Matrix.mul_one, zero_add, P_lift,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [L₁, L₂, Matrix.of_apply, Fin.lastCases_last, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, star_mul', hst_c, hst_s]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; simp only [↓reduceIte, star_one]; linear_combination -hcsC
          · have hba : ¬ (b = a) := fun h => hab h.symm
            simp [hab, hba]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- (last, j'.castSucc)
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.of_apply, zero_add, P_lift,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [L₁, L₂, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, star_sub, star_mul', hst_c, hst_s]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, star_one]
          calc
            star (D j' b a) = ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) * star (D j' b a) := by
              rw [hcsC, one_mul]
            _ = _ := by ring
        · intro x _ hx; have hbx : ¬ (b = x) := hx.symm; simp [hbx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- (i'.castSucc, last)
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.of_apply, zero_add, P_lift,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [L₁, L₂, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, star_add, star_mul', hst_c, hst_s,
        star_star]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, star_one]
          calc
            D i' a b = ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) * D i' a b := by rw [hcsC, one_mul]
            _ = _ := by ring
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; have hbx : ¬ (b = x) := hx.symm; simp [hbx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- (i'.castSucc, j'.castSucc)
      simp only [Fin.lastCases_castSucc, choiMatrix_mapOfChoi, Matrix.of_apply, Matrix.mul_one,
        P_lift]
      have hP_blk : (L₁ * L₁ᴴ) (i'.castSucc, a) (j'.castSucc, b) =
          (((c : ℂ) • D i' - (s : ℂ) • K i') * ((c : ℂ) • D j' - (s : ℂ) • K j')ᴴ) a b := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [L₁, Matrix.conjTranspose_apply]
      have hQ_blk : (L₂ * L₂ᴴ) (j'.castSucc, a) (i'.castSucc, b) =
          (((s : ℂ) • (D j')ᴴ + (c : ℂ) • (K j')ᴴ) *
            ((s : ℂ) • (D i')ᴴ + (c : ℂ) • (K i')ᴴ)ᴴ) a b := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [L₂, Matrix.conjTranspose_apply]
      rw [hP_blk, hQ_blk, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply]
      ring

/-- **Scalar Commutator Co-CP Peel-Off Corollary (`α ∈ [0, 1]`)**:
for any `α : ℝ` with `0 ≤ α` and `α ≤ 1`, if `scalarCommutatorPeeledMap κ D α`
(whose `(i, j)` Choi block is `κ(E_{i,j}) + α (D_i D_jᴴ - D_jᴴ D_i)`) is decomposable, then
`trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` is **decomposable**. -/
theorem isDecomposableMap_choiIdentityLift_of_scalarCommutatorPeeledMap
    {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdec : IsDecomposableMap (scalarCommutatorPeeledMap κ D α)) :
    IsDecomposableMap (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D) := by
  let c : ℝ := Real.sqrt (1 - α)
  let s : ℝ := Real.sqrt α
  have hc2 : c ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = α := Real.sq_sqrt hα0
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
  apply isDecomposableMap_choiIdentityLift_of_gaugeCommutatorPeeledMap κ D (fun _ => 0) hcs
  have hEq : gaugeCommutatorPeeledMap κ D (fun _ => 0) c s = scalarCommutatorPeeledMap κ D α := by
    unfold gaugeCommutatorPeeledMap scalarCommutatorPeeledMap
    congr 1
    ext p q
    simp only [Matrix.of_apply, smul_zero, sub_zero, add_zero, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hstc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    have hsts : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
    have hc2C : (c : ℂ) * (c : ℂ) = 1 - (α : ℂ) := by
      have h1 : ((c ^ 2 : ℝ) : ℂ) = ((1 - α : ℝ) : ℂ) := by rw [hc2]
      simpa [sq] using h1
    have hs2C : (s : ℂ) * (s : ℂ) = (α : ℂ) := by
      have h1 : ((s ^ 2 : ℝ) : ℂ) = (α : ℂ) := by rw [hs2]
      simpa [sq] using h1
    rw [hstc, hsts, hc2C, hs2C]
    ring
  rwa [hEq]

end TruthMines.QuquartPPTSchmidtNumber
