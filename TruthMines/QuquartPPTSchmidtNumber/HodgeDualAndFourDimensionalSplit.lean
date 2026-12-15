import TruthMines.QuquartPPTSchmidtNumber.WoronowiczAndQutritDecomposability

/-!
# Single-Product-Kernel Settlements (`2 ⊗ 4`, `3 ⊗ 4`) and Choi-Swapped `I_3` Equivalence for Question 3.9

Proves unconditional single-product-kernel separability on `2 ⊗ 4`
(`isSeparable_twoByFour_of_product_kernel`), unconditional single-product-kernel `InSchmidtCone 2`
on `3 ⊗ 4` (`inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel`, covering all orthogonal and
non-orthogonal `3 ⊗ 4` UPB states), and the Choi-swapped `I_3` `St(2, 3)` Schur-lift equivalence
(`exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift`) for
Yang–Leung–Tang Question 3.9.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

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

end TruthMines.QuquartPPTSchmidtNumber
