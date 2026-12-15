import TruthMines.QuquartPPTSchmidtNumber.KrylovLowRankAndSchurGraph

/-!
# Homogeneous `5`-D Hyperplane Cone Duality, Full `GL` Schur-Graph Gauge Group, Unconditional Scalar-Plus-Rank-One Settlement, and `4 ⊗ 4` (`E35`) Rank-`≤ 5` & Hodge-Dual Block Structure

Links the `1`-dimensional complement constraint of
`exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift` (`M_4(ℂ) →ₗ[ℂ]
M_3(ℂ)`), the `3 ⊗ 3 ↪ 4 ⊗ 3` Schur-graph dilation `schurGraphDilate`, and the `Gr(2, 4)` full-map
complete-positivity block structure (`hodgeDual_fullMap_twoFrame_compressions_isCompletelyPositive`):

1. **Exact Homogeneous `5`-D Hyperplane Schur-Graph `HasSchmidtRankAtMost 2` & Question 3.9 Bridge**:
   - `hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane` &
     `inSchmidtCone_two_schurGraphDilate_of_hyperplane_sum`:
     any vector `ψ ∈ ℂ^d ⊗ ℂ³` supported on `ℂ^d ⊗ uᗮ` (`u ≠ 0`) and orthogonal to the coupling
     functional `∑ i, star ((D i).mulVec u) ⬝ᵥ ψ_i = 0` maps under `schurGraphMatrix D` into
     `ℂ^{d+1} ⊗ uᗮ` and hence has Schmidt rank at most `2`; consequently any sum of rank-one
     projections along such hyperplanes dilates into `InSchmidtCone 2`.
   - `choiMatrix_nonneg_on_qutrit_coupling_hyperplane` &
     `not_qutritQuquartSN3_of_forall_hyperplane_nonneg_isDecomposable`:
     eliminates the quadratic `+ |⟨Z u, ψ⟩|²` term from the `St(2, 3)` `I_3`-Schur inequality,
     proving that `choiMatrix κ'` is unconditionally nonnegative on the `≥ 5`-dimensional complex
     hyperplane `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ` for *every* `u ∈ ℂ³ \ {0}`.
2. **Full Local `GL_{d+1}(ℂ) × GL_n(ℂ)` Gauge Equivalence Group of `schurGraphDilate`**:
   - `inSchmidtCone_schurGraphDilate_add_scalar_iff`:
     shifting each coupling matrix `D_i ↦ D_i + α_i • 1` acts by an invertible local Alice shear in
     `GL_{d+1}(ℂ) ⊗ {I_n}`, preserving `InSchmidtCone k` in both directions (allowing canonical
     traceless `𝔰𝔩_n(ℂ)` or zero-eigenvalue gauge fixing).
   - `schurGraphDilate_bobSimilarity` & `inSchmidtCone_schurGraphDilate_bobSimilarity_iff`:
     invertible local Bob congruence `1 ⊗ B` transforms `D_i` by simultaneous similarity
     `D_i ↦ B_invᴴ * D_i * Bᴴ` while preserving `IsPPT` on `ρ` and `InSchmidtCone k` on
     `schurGraphDilate`.
3. **Complete Unconditional Woronowicz–Gram Settlement of All Scalar-Plus-Rank-One-Functional
   Couplings `D'_i = α_i • 1 + ζ_i w_0ᴴ` Across All `3 ⊗ 3` Entangled PPT States**:
   - `inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace` &
     `isDecomposableMap_of_swapped_qutrit_identityLift_orthog_eigenspace`:
     combining scalar-shift gauge invariance, `3 ⊗ 2` Woronowicz separability
     (`isSeparable_of_isPPT_threeByTwo`), and unitary Gram freedom
     (`exists_unitary_of_sum_pureProj_eq`) proves unconditionally that **for every `3 ⊗ 3` `IsPPT`
     operator `ρ` (including all entangled UPB and edge states of arbitrary birank)** and every
     coupling family acting as scalars `α_i` on a `2`-plane `w_0ᗮ ⊂ ℂ³` (`D'_i = α_i I_3 + ζ_i w_0ᴴ`),
     `InSchmidtCone 2 (schurGraphDilate D' ρ)` holds and the lifted `2`-positive map
     `Ψ : M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` (together with `κ'`) is unconditionally decomposable.
4. **Unconditional `4 ⊗ 4` (`E35`) Rank-`≤ 5` Krylov Product-Kernel & Lee Case-2 `InSchmidtCone 3`
   Settlement**:
   - `exists_product_kernel_of_hasOperatorRankAtMost_fin4_five`,
     `inSchmidtCone_three_of_isPPT_fin4_fin4_of_product_kernel`, and
     `inSchmidtCone_three_of_isPPT_fin4_fin4_of_rank_or_ptRank_le_five`:
     every `4 ⊗ 4` `IsPPT` operator admitting a nonzero product vector in `ker ρ ∪ ker ρ^{T_B}` —
     and hence unconditionally **every `4 ⊗ 4` `IsPPT` operator with `rank(ρ) ≤ 5` or
     `rank(ρ^{T_B}) ≤ 5` (including all birank-`(5, 5)` two-ququart edge PPT states)** — lies in
     `InSchmidtCone 3`.
5. **`Gr(2, 4)` Full-Map CP Local-Graph Positivity & Block-Unitary Decomposability Equivalence
   (`E35`)**:
   - `hodgeDual_fullMap_localGraph_choi_posSemidef` &
     `isDecomposableMap_iff_hodgeDual_unitary_codomain`:
     for any `[V | W] ∈ U(4)`, both `8 × 8` diagonal Choi blocks `C_{Vᴴ Φ V} ⪰ 0` and
     `C_{Wᴴ Φ W} ⪰ 0` and every local-Bob graph compression `C_{(V + W K)ᴴ Φ (V + W K)} ⪰ 0`
     (`K ∈ M_2(ℂ)`) are positive semidefinite while `Φ` is decomposable iff its `[V | W]`-rotated
     block map is decomposable.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Homogeneous `5`-D hyperplane Schur-graph `HasSchmidtRankAtMost 2` & Question 3.9 bridge -/

private theorem exists_twoFrame_compl_of_ne_zero {u : Fin 3 → ℂ} (hu : u ≠ 0) :
    ∃ (V : Matrix (Fin 3) (Fin 2) ℂ) (q : Fin 3 → ℂ) (c : ℝ),
      0 < c ∧
      Vᴴ * V = 1 ∧
      V * Vᴴ + pureProj q = 1 ∧
      q = (c : ℂ) • u ∧
      ∀ y : Fin 3 → ℂ, star u ⬝ᵥ y = 0 → V.mulVec (Vᴴ.mulVec y) = y := by
  obtain ⟨U_B, nu, hnu_pos, hUB_R, hUB_L, hUB_last, _⟩ :=
    exists_unitary_mulVec_single_last (d := 2) hu
  let E₂₃ : Matrix (Fin 3) (Fin 2) ℂ := embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
  let V : Matrix (Fin 3) (Fin 2) ℂ := U_B * E₂₃
  let q : Fin 3 → ℂ := U_B.mulVec (Pi.single (Fin.last 2) (1 : ℂ))
  have hV_iso : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul]
    calc
      (E₂₃ᴴ * U_Bᴴ) * (U_B * E₂₃) = E₂₃ᴴ * (U_Bᴴ * U_B) * E₂₃ := by simp only [Matrix.mul_assoc]
      _ = E₂₃ᴴ * E₂₃ := by rw [hUB_L, Matrix.mul_one]
      _ = 1 := conjTranspose_embedMatrix_mul_self Fin.castSuccEmb
  have hE_compl : E₂₃ * E₂₃ᴴ + Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) = 1 := by
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [E₂₃, embedMatrix, Fin.last]
  have hVV_compl : V * Vᴴ + pureProj q = 1 := by
    have hq_proj : U_B * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * U_Bᴴ = pureProj q := by
      have hsingle : Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) =
          pureProj (Pi.single (Fin.last 2) (1 : ℂ)) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pureProj_apply, Fin.last]
      rw [hsingle, mul_pureProj_mul_conjTranspose]
    dsimp [V]
    rw [Matrix.conjTranspose_mul, ← hq_proj]
    calc
      U_B * E₂₃ * (E₂₃ᴴ * U_Bᴴ) + U_B * Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ) * U_Bᴴ
          = U_B * (E₂₃ * E₂₃ᴴ + Matrix.single (Fin.last 2) (Fin.last 2) (1 : ℂ)) * U_Bᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE_compl, Matrix.mul_one, hUB_R]
  refine ⟨V, q, nu⁻¹, inv_pos.mpr hnu_pos, hV_iso, hVV_compl, hUB_last, fun y hy => ?_⟩
  have hqy : star q ⬝ᵥ y = 0 := by
    change star (U_B.mulVec (Pi.single (Fin.last 2) (1 : ℂ))) ⬝ᵥ y = 0
    rw [hUB_last, star_smul, smul_dotProduct, hy, smul_zero]
  have hpy : (pureProj q).mulVec y = 0 := by
    rw [pureProj_mulVec, hqy, zero_smul]
  have hsum_y := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.mulVec y) hVV_compl
  rw [Matrix.add_mulVec, Matrix.one_mulVec, hpy, add_zero, ← Matrix.mulVec_mulVec] at hsum_y
  exact hsum_y

/-- **Homogeneous Hyperplane Schur-Graph Schmidt-Rank-`≤ 2` Lemma**:
for any `D : Fin d → M_3(ℂ)`, nonzero normal `u ∈ ℂ³ \ {0}`, and `ψ : Fin d × Fin 3 → ℂ`, if every
Alice slice `ψ_i` is orthogonal to `u` (`ψ ∈ ℂ^d ⊗ uᗮ`) and `u` is orthogonal to the coupling
output `∑ i, (D i)ᴴ.mulVec ψ_i`, then `(schurGraphMatrix D).mulVec ψ` lies in `ℂ^{d+1} ⊗ uᗮ` and
therefore has Schmidt rank at most `2`. -/
theorem hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane {d : ℕ}
    (D : Fin d → Matrix (Fin 3) (Fin 3) ℂ)
    {u : Fin 3 → ℂ} (hu : u ≠ 0)
    (ψ : Fin d × Fin 3 → ℂ)
    (hslice : ∀ i : Fin d, star u ⬝ᵥ (fun b => ψ (i, b)) = 0)
    (hcoupl : star u ⬝ᵥ (∑ i : Fin d, (D i)ᴴ.mulVec (fun b => ψ (i, b))) = 0) :
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec ψ) := by
  obtain ⟨V, _, _, _, _, _, _, hV_proj⟩ := exists_twoFrame_compl_of_ne_zero hu
  let φ : Fin (d + 1) × Fin 3 → ℂ := (schurGraphMatrix D).mulVec ψ
  have hφ_orth : ∀ p : Fin (d + 1), star u ⬝ᵥ (fun c => φ (p, c)) = 0 := by
    intro p
    refine Fin.lastCases ?_ (fun i => ?_) p
    · have hlast : (fun c : Fin 3 => φ (Fin.last d, c)) =
          -(∑ i : Fin d, (D i)ᴴ.mulVec (fun b => ψ (i, b))) := by
        ext c
        simp only [φ, schurGraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.lastCases_last, Fintype.sum_prod_type, Pi.neg_apply, Finset.sum_apply,
          neg_mul, Finset.sum_neg_distrib]
      rw [hlast, dotProduct_neg, hcoupl, neg_zero]
    · have hcast : (fun c : Fin 3 => φ (i.castSucc, c)) = fun b => ψ (i, b) := by
        ext c
        simp only [φ, schurGraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.lastCases_castSucc, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hcast]
      exact hslice i
  let I_A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 1
  let ξ : Fin (d + 1) × Fin 2 → ℂ := (kroneckerMap I_A Vᴴ).mulVec φ
  have hKV_ξ : (kroneckerMap I_A V).mulVec ξ = φ := by
    have hmul : (kroneckerMap I_A V).mulVec ξ = (kroneckerMap I_A (V * Vᴴ)).mulVec φ := by
      dsimp [ξ]
      rw [Matrix.mulVec_mulVec, kroneckerMap_mul, Matrix.one_mul]
    rw [hmul]
    ext ⟨p, c⟩
    have hrow : ((kroneckerMap I_A (V * Vᴴ)).mulVec φ) (p, c) =
        ((V * Vᴴ).mulVec (fun b => φ (p, b))) c := by
      simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, I_A, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hp'; simp [hp'.symm]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hrow, ← Matrix.mulVec_mulVec, hV_proj (fun b => φ (p, b)) (hφ_orth p)]
  change HasSchmidtRankAtMost 2 φ
  rw [← hKV_ξ]
  exact hasSchmidtRankAtMost_kroneckerMap_mulVec I_A V (hasSchmidtRankAtMost_two_right_fin2 ξ)

/-- **Homogeneous Hyperplane Cone Decomposition Theorem for `schurGraphDilate`**:
if `ρ = ∑ r : Fin t, pureProj (ψ r)` where every summand `ψ r` belongs to `(ℂ^d ⊗ (u r)ᗮ) ∩ (Z (u r))ᗮ`
for some nonzero `u r ∈ ℂ³ \ {0}`, then `schurGraphDilate D ρ` lies in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_hyperplane_sum {d t : ℕ}
    (D : Fin d → Matrix (Fin 3) (Fin 3) ℂ)
    {ρ : Matrix (Fin d × Fin 3) (Fin d × Fin 3) ℂ}
    (ψ : Fin t → Fin d × Fin 3 → ℂ)
    (u : Fin t → Fin 3 → ℂ)
    (hu : ∀ r : Fin t, u r ≠ 0)
    (hslice : ∀ (r : Fin t) (i : Fin d), star (u r) ⬝ᵥ (fun b => ψ r (i, b)) = 0)
    (hcoupl : ∀ r : Fin t,
      star (u r) ⬝ᵥ (∑ i : Fin d, (D i)ᴴ.mulVec (fun b => ψ r (i, b))) = 0)
    (hsum : ∑ r : Fin t, pureProj (ψ r) = ρ) :
    InSchmidtCone 2 (schurGraphDilate D ρ) := by
  let G := schurGraphMatrix D
  have hGsum : ∑ r : Fin t, pureProj (G.mulVec (ψ r)) = schurGraphDilate D ρ := by
    unfold schurGraphDilate
    rw [← hsum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => (mul_pureProj_mul_conjTranspose G (ψ r)).symm
  exact ⟨t, fun r => G.mulVec (ψ r),
    fun r => hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane D (hu r) (ψ r)
      (hslice r) (hcoupl r),
    hGsum.symm⟩

/-- **Homogeneous `5`-D Hyperplane Choi Nonnegativity for `St(2, 3)` `I_3`-Schur Lifts**:
whenever `(grassmannSchurMatrix κ' D' V).PosSemidef` holds for every `V ∈ St(2, 3)`, for *every*
nonzero vector `u ∈ ℂ³ \ {0}` the Choi matrix `choiMatrix κ'` is nonnegative on the `≥ 5`-dimensional
complex subspace `{ψ ∈ ℂ³ ⊗ ℂ³ | (∀ i, u ⊥ ψ_i) ∧ u ⊥ ∑ i, (D'_i)ᴴ ψ_i}`. -/
theorem choiMatrix_nonneg_on_qutrit_coupling_hyperplane
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hGS : ∀ V : Matrix (Fin 3) (Fin 2) ℂ, Vᴴ * V = 1 →
      (grassmannSchurMatrix κ' D' V).PosSemidef)
    {u : Fin 3 → ℂ} (hu : u ≠ 0)
    (ψ : Fin 3 × Fin 3 → ℂ)
    (hslice : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0)
    (hcoupl : star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0) :
    0 ≤ (star ψ ⬝ᵥ (choiMatrix κ').mulVec ψ).re := by
  obtain ⟨V, q, c, _, hV_iso, hVV_compl, hq_eq, hV_proj⟩ := exists_twoFrame_compl_of_ne_zero hu
  let ξ : Fin 3 → Fin 2 → ℂ := fun i => Vᴴ.mulVec (fun b => ψ (i, b))
  let ξFlat : Fin 3 × Fin 2 → ℂ := fun p => ξ p.1 p.2
  have hslice_V : ∀ i : Fin 3, V.mulVec (ξ i) = fun b => ψ (i, b) :=
    fun i => hV_proj (fun b' => ψ (i, b')) (hslice i)
  have hψ_eq : (fun p : Fin 3 × Fin 3 => (V.mulVec (ξ p.1)) p.2) = ψ := by
    ext ⟨i, b⟩
    exact congrFun (hslice_V i) b
  have hquad := grassmannSchurMatrix_quadForm_eq_choi_add_complement_normSq κ' D' hV_iso ξ
  dsimp only at hquad
  simp only [hslice_V] at hquad
  have h1_sub : (1 : Matrix (Fin 3) (Fin 3) ℂ) - V * Vᴴ = pureProj q := by
    rw [← hVV_compl, add_sub_cancel_left]
  have hη_zero : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - V * Vᴴ).mulVec
      (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 := by
    rw [h1_sub, pureProj_mulVec, hq_eq, star_smul, smul_dotProduct, hcoupl, smul_zero, zero_smul]
  rw [hη_zero] at hquad
  simp only [Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero, add_zero] at hquad
  rw [← hquad]
  exact (hGS V hV_iso).re_dotProduct_nonneg ξFlat

/-- **Question 3.9 Reduction to Homogeneous `5`-D Hyperplane Decomposability on `M_3(ℂ)`**:
if every `1`-positive map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` admitting `D' : Fin 3 → M_3(ℂ)` such that
`choiMatrix κ'` is nonnegative on `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ` for every `u ∈ ℂ³ \ {0}` is decomposable,
then every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable and every `3 ⊗ 4`
`IsPPT` operator lies in `InSchmidtCone 2`. -/
theorem forall_fin3_fin4_isPPT_inSchmidtCone_two_of_hyperplane_nonneg
    (hHyp : ∀ (κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
      (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
      IsKPositive 1 κ' →
      (∀ (u : Fin 3 → ℂ), u ≠ 0 → ∀ (ψ : Fin 3 × Fin 3 → ℂ),
        (∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0) →
        star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 →
        0 ≤ (star ψ ⬝ᵥ (choiMatrix κ').mulVec ψ).re) →
      IsDecomposableMap κ') :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  have hmaps : ∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ := by
    intro Φ hΦ2
    by_contra hnd
    obtain ⟨κ', D', hκ1, hκ_nd, hGS, _, _⟩ :=
      exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift.mp
        ⟨Φ, hΦ2, hnd⟩
    exact hκ_nd (hHyp κ' D' hκ1 fun _ hu ψ hs hc =>
      choiMatrix_nonneg_on_qutrit_coupling_hyperplane hGS hu ψ hs hc)
  exact ⟨hmaps,
    (forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (m := Fin 3)
      (n := Fin 4) (by decide : 1 ≤ 2)).mp hmaps⟩

/-! ### Section 2: Full local `GL_{d+1}(ℂ) × GL_n(ℂ)` gauge equivalence group of `schurGraphDilate` -/

/-- **Scalar-Shift Local Alice Shear Identity for `schurGraphDilate`**:
shifting each coupling block `D_i ↦ D_i + α_i • 1` acts on `schurGraphDilate D ρ` by an explicit
local Alice lower-triangular shear matrix `S_A(α) ⊗ I_n`. -/
theorem schurGraphDilate_add_scalar_eq_localCongruence {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (α : Fin d → ℂ)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    let S_A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      Matrix.of fun p₁ p₂ =>
        Fin.lastCases
          (Fin.lastCases (1 : ℂ) (fun j => -star (α j)) p₂)
          (fun i => Fin.lastCases (0 : ℂ) (fun j => if i = j then (1 : ℂ) else 0) p₂) p₁
    schurGraphDilate (fun i => D i + α i • (1 : Matrix n n ℂ)) ρ =
      localCongruence S_A (1 : Matrix n n ℂ) (schurGraphDilate D ρ) := by
  intro S_A
  have hGS : schurGraphMatrix (fun i => D i + α i • (1 : Matrix n n ℂ)) =
      kroneckerMap S_A (1 : Matrix n n ℂ) * schurGraphMatrix D := by
    ext ⟨p₁, c₁⟩ ⟨q₁, c₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) p₁
    · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        kroneckerMap_apply, S_A, Matrix.one_apply, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, neg_add_rev]
      have htop : (∑ j : Fin d, ∑ c : n,
          -star (α j) * (if c₁ = c then (1 : ℂ) else 0) *
            (if j = q₁ ∧ c = c₂ then (1 : ℂ) else 0)) =
          -(star (α q₁) * (if c₁ = c₂ then (1 : ℂ) else 0)) := by
        rw [Finset.sum_eq_single q₁]
        · rw [Finset.sum_eq_single c₁]
          · by_cases hcc : c₁ = c₂ <;> simp [hcc]
          · intro c _ hc; simp [hc.symm]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun c _ => by simp [hj]
        · intro h; exact absurd (Finset.mem_univ q₁) h
      have hbot : (∑ c : n, (1 : ℂ) * (if c₁ = c then (1 : ℂ) else 0) * -(D q₁)ᴴ c c₂) =
          -(D q₁)ᴴ c₁ c₂ := by
        rw [Finset.sum_eq_single c₁]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      rw [htop, hbot]
    · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        kroneckerMap_apply, S_A, Matrix.one_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single c₁]
        · by_cases hiq : i = q₁ <;> by_cases hcc : c₁ = c₂ <;> simp [hiq, hcc]
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun c _ => ?_
        have hij : ¬ (i = j) := Ne.symm hj
        simp [hij]
      · intro h; exact absurd (Finset.mem_univ i) h
  unfold schurGraphDilate localCongruence
  rw [hGS, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Scalar-Shift Gauge Invariance of `InSchmidtCone k` on `schurGraphDilate`**:
for every scalar tuple `α : Fin d → ℂ`, shifting `D_i ↦ D_i + α_i • 1` preserves `InSchmidtCone k`
on `schurGraphDilate` in both directions. -/
theorem inSchmidtCone_schurGraphDilate_add_scalar_iff {d k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (α : Fin d → ℂ)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    InSchmidtCone k (schurGraphDilate (fun i => D i + α i • (1 : Matrix n n ℂ)) ρ) ↔
      InSchmidtCone k (schurGraphDilate D ρ) := by
  constructor
  · intro h
    have hrev : D = fun i => (D i + α i • (1 : Matrix n n ℂ)) + (-α i) • (1 : Matrix n n ℂ) := by
      ext i a b
      simp [Matrix.add_apply, Matrix.smul_apply]
    rw [hrev, schurGraphDilate_add_scalar_eq_localCongruence]
    exact inSchmidtCone_localCongruence _ _ h
  · intro h
    rw [schurGraphDilate_add_scalar_eq_localCongruence]
    exact inSchmidtCone_localCongruence _ _ h

/-- **Local Bob Simultaneous-Similarity Equivariance of `schurGraphDilate`**:
for any `B, B_inv : M_n(ℂ)` with `B_inv * B = 1`, applying `localCongruence 1 B` to
`schurGraphDilate D ρ` equals `schurGraphDilate (fun i => B_invᴴ * D i * Bᴴ) (localCongruence 1 B ρ)`. -/
theorem schurGraphDilate_bobSimilarity {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ)
    {B B_inv : Matrix n n ℂ} (hBL : B_inv * B = 1)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B (schurGraphDilate D ρ) =
      schurGraphDilate (fun i => B_invᴴ * D i * Bᴴ)
        (localCongruence (1 : Matrix (Fin d) (Fin d) ℂ) B ρ) := by
  let D_sim : Fin d → Matrix n n ℂ := fun i => B_invᴴ * D i * Bᴴ
  have hintertwine :
      kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B * schurGraphMatrix D =
        schurGraphMatrix D_sim * kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) B := by
    ext ⟨p₁, c₁⟩ ⟨q₁, c₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ (fun i => ?_) p₁
    · rw [Finset.sum_eq_single (Fin.last d)]
      · rw [Finset.sum_eq_single q₁]
        · have hDsim_adj : (D_sim q₁)ᴴ * B = B * (D q₁)ᴴ := by
            dsimp [D_sim]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_conjTranspose]
            calc
              (B * ((D q₁)ᴴ * B_inv)) * B = B * (D q₁)ᴴ * (B_inv * B) := by
                simp only [Matrix.mul_assoc]
              _ = B * (D q₁)ᴴ := by rw [hBL, Matrix.mul_one]
          have hL : (∑ c : n, kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B
              (Fin.last d, c₁) (Fin.last d, c) * schurGraphMatrix D (Fin.last d, c) (q₁, c₂)) =
              -((B * (D q₁)ᴴ) c₁ c₂) := by
            simp only [kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, schurGraphMatrix,
              Matrix.of_apply, Fin.lastCases_last, mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply]
          have hR : (∑ c : n, schurGraphMatrix D_sim (Fin.last d, c₁) (q₁, c) *
              kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) B (q₁, c) (q₁, c₂)) =
              -(((D_sim q₁)ᴴ * B) c₁ c₂) := by
            simp only [kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, schurGraphMatrix,
              Matrix.of_apply, Fin.lastCases_last, neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply]
          rw [hL, hR, hDsim_adj]
        · intro j _ hj
          refine Finset.sum_eq_zero fun c _ => by simp [kroneckerMap_apply, hj]
        · intro h; exact absurd (Finset.mem_univ q₁) h
      · intro p₂ _ hp₂
        refine Finset.sum_eq_zero fun c _ => by simp [kroneckerMap_apply, hp₂.symm]
      · intro h; exact absurd (Finset.mem_univ (Fin.last d)) h
    · rw [Finset.sum_eq_single i.castSucc]
      · rw [Finset.sum_eq_single q₁]
        · by_cases hiq : i = q₁
          · subst hiq
            rw [Finset.sum_eq_single c₂]
            · rw [Finset.sum_eq_single c₁]
              · simp [schurGraphMatrix, kroneckerMap_apply]
              · intro c _ hc; simp [schurGraphMatrix, hc.symm]
              · intro h; exact absurd (Finset.mem_univ c₁) h
            · intro c _ hc; simp [schurGraphMatrix, hc]
            · intro h; exact absurd (Finset.mem_univ c₂) h
          · have hL0 : (∑ c : n, kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B
                (i.castSucc, c₁) (i.castSucc, c) *
                  schurGraphMatrix D (i.castSucc, c) (q₁, c₂)) = 0 :=
              Finset.sum_eq_zero fun c _ => by simp [schurGraphMatrix, hiq]
            have hR0 : (∑ c : n, schurGraphMatrix D_sim (i.castSucc, c₁) (q₁, c) *
                kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) B (q₁, c) (q₁, c₂)) = 0 :=
              Finset.sum_eq_zero fun c _ => by simp [schurGraphMatrix, hiq]
            rw [hL0, hR0]
        · intro j _ hj
          refine Finset.sum_eq_zero fun c _ => by simp [kroneckerMap_apply, hj]
        · intro h; exact absurd (Finset.mem_univ q₁) h
      · intro p₂ _ hp₂
        refine Finset.sum_eq_zero fun c _ => by simp [kroneckerMap_apply, hp₂.symm]
      · intro h; exact absurd (Finset.mem_univ i.castSucc) h
  unfold localCongruence schurGraphDilate
  let I_d1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 1
  let I_d : Matrix (Fin d) (Fin d) ℂ := 1
  change kroneckerMap I_d1 B * (schurGraphMatrix D * ρ * (schurGraphMatrix D)ᴴ) *
      (kroneckerMap I_d1 B)ᴴ =
    schurGraphMatrix D_sim * (kroneckerMap I_d B * ρ * (kroneckerMap I_d B)ᴴ) *
      (schurGraphMatrix D_sim)ᴴ
  have h1 : kroneckerMap I_d1 B * (schurGraphMatrix D * ρ * (schurGraphMatrix D)ᴴ) *
      (kroneckerMap I_d1 B)ᴴ =
      (kroneckerMap I_d1 B * schurGraphMatrix D) * ρ *
        (kroneckerMap I_d1 B * schurGraphMatrix D)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h2 : schurGraphMatrix D_sim * (kroneckerMap I_d B * ρ * (kroneckerMap I_d B)ᴴ) *
      (schurGraphMatrix D_sim)ᴴ =
      (schurGraphMatrix D_sim * kroneckerMap I_d B) * ρ *
        (schurGraphMatrix D_sim * kroneckerMap I_d B)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, hintertwine]

/-- **Two-Way Simultaneous-Similarity Gauge Invariance of `InSchmidtCone k` on `schurGraphDilate`**:
for any invertible `B, B_inv : M_n(ℂ)` (`B * B_inv = 1` and `B_inv * B = 1`), `InSchmidtCone k`
is preserved under `(D_i, ρ) ↦ (B_invᴴ * D_i * Bᴴ, localCongruence 1 B ρ)`. -/
theorem inSchmidtCone_schurGraphDilate_bobSimilarity_iff {d k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ)
    {B B_inv : Matrix n n ℂ} (hBL : B_inv * B = 1)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    InSchmidtCone k
      (schurGraphDilate (fun i => B_invᴴ * D i * Bᴴ)
        (localCongruence (1 : Matrix (Fin d) (Fin d) ℂ) B ρ)) ↔
      InSchmidtCone k (schurGraphDilate D ρ) := by
  rw [← schurGraphDilate_bobSimilarity D hBL ρ]
  constructor
  · intro h
    have hback : localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B_inv
        (localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B (schurGraphDilate D ρ)) =
        schurGraphDilate D ρ := by
      unfold localCongruence
      have hK : kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B_inv *
          kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B = 1 := by
        rw [kroneckerMap_mul, Matrix.one_mul, hBL, kroneckerMap_one]
      have hKh : (kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B)ᴴ *
          (kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) B_inv)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hK, Matrix.conjTranspose_one]
      calc
        kroneckerMap 1 B_inv *
            (kroneckerMap 1 B * schurGraphDilate D ρ * (kroneckerMap 1 B)ᴴ) *
            (kroneckerMap 1 B_inv)ᴴ
            = (kroneckerMap 1 B_inv * kroneckerMap 1 B) * schurGraphDilate D ρ *
                ((kroneckerMap 1 B)ᴴ * (kroneckerMap 1 B_inv)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = schurGraphDilate D ρ := by rw [hK, hKh, Matrix.one_mul, Matrix.mul_one]
    rw [← hback]
    exact inSchmidtCone_localCongruence _ _ h
  · intro h
    exact inSchmidtCone_localCongruence _ _ h

/-! ### Section 3: Complete unconditional Woronowicz–Gram settlement of all scalar-plus-rank-one-functional couplings `D'_i = α_i • 1 + ζ_i w_0ᴴ` across all `3 ⊗ 3` entangled PPT states -/

private theorem exists_orthog_fin2 (ξ : Fin 2 → ℂ) :
    ∃ η : Fin 2 → ℂ, η ≠ 0 ∧ star η ⬝ᵥ ξ = 0 := by
  by_cases h0 : ξ 0 = 0 ∧ ξ 1 = 0
  · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    simp [dotProduct, Fin.sum_univ_two, h0.1, h0.2]
  · refine ⟨![-star (ξ 1), star (ξ 0)], ?_, ?_⟩
    · intro h
      apply h0
      have h1 : -star (ξ 1) = 0 := congrFun h 0
      have h2 : star (ξ 0) = 0 := congrFun h 1
      exact ⟨star_eq_zero.mp h2, star_eq_zero.mp (neg_eq_zero.mp h1)⟩
    · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_neg, star_star]
      ring

/-- **Unconditional Woronowicz–Gram Settlement of Orthogonal-Plane Eigenspace Couplings on `3 ⊗ 3`**:
for *every* `3 ⊗ 3` `IsPPT` operator `ρ` (including all entangled UPB and edge PPT states of any
birank) and *every* coupling family `D' : Fin 3 → M_3(ℂ)` acting as scalars `α_i` on a `2`-plane
`w_0ᗮ ⊂ ℂ³` (`w_0 ≠ 0`, i.e., `D'_i = α_i I_3 + ζ_i w_0ᴴ`), `schurGraphDilate D' ρ` lies
unconditionally in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    {w₀ : Fin 3 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 3 → ℂ)
    (heig : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D' i).mulVec u = α i • u)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    InSchmidtCone 2 (schurGraphDilate D' ρ) := by
  let D₀ : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i => D' i + (-α i) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hD₀_ker : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D₀ i).mulVec u = 0 := by
    intro i u hu
    dsimp [D₀]
    rw [Matrix.add_mulVec, heig i u hu, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul,
      add_neg_cancel]
  suffices h0 : InSchmidtCone 2 (schurGraphDilate D₀ ρ) by
    exact (inSchmidtCone_schurGraphDilate_add_scalar_iff D' (fun i => -α i) ρ).mp h0
  obtain ⟨V, q, c, hc_pos, hV_iso, hVV_compl, hq_eq, _⟩ := exists_twoFrame_compl_of_ne_zero hw₀
  let I₃ : Matrix (Fin 3) (Fin 3) ℂ := 1
  let P_B : Matrix (Fin 3) (Fin 3) ℂ := V * Vᴴ
  -- Compress `ρ` onto `ℂ³ ⊗ range(V) ≅ Fin 3 × Fin 2` and apply unconditional `3 ⊗ 2` Woronowicz!
  let ρ₃₂ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ := localCongruence I₃ Vᴴ ρ
  have hρ₃₂_PPT : IsPPT ρ₃₂ := isPPT_localCongruence I₃ Vᴴ hPPT
  have hρ₃₂_sep : IsSeparable ρ₃₂ := isSeparable_of_isPPT_threeByTwo hρ₃₂_PPT
  rcases hρ₃₂_sep with ⟨t₂, φ₂, hφ₂_SR1, hφ₂_sum⟩
  choose uA wB hφ₂_eq using fun r => (hasSchmidtRankAtMost_one_iff (φ₂ r)).mp (hφ₂_SR1 r)
  let cVec : Fin t₂ → Fin 3 × Fin 3 → ℂ := fun r => vecTensor (uA r) (V.mulVec (wB r))
  have hcVec_sum : ∑ r : Fin t₂, pureProj (cVec r) = localCongruence I₃ P_B ρ := by
    have hproj_eq : localCongruence I₃ P_B ρ = localCongruence I₃ V ρ₃₂ := by
      dsimp [ρ₃₂, P_B, localCongruence]
      have hK1 : kroneckerMap I₃ V * kroneckerMap I₃ Vᴴ = kroneckerMap I₃ (V * Vᴴ) := by
        rw [kroneckerMap_mul, Matrix.mul_one]
      have hK2 : (kroneckerMap I₃ Vᴴ)ᴴ * (kroneckerMap I₃ V)ᴴ = (kroneckerMap I₃ (V * Vᴴ))ᴴ := by
        rw [← Matrix.conjTranspose_mul, hK1]
      calc
        kroneckerMap I₃ (V * Vᴴ) * ρ * (kroneckerMap I₃ (V * Vᴴ))ᴴ
            = (kroneckerMap I₃ V * kroneckerMap I₃ Vᴴ) * ρ *
                ((kroneckerMap I₃ Vᴴ)ᴴ * (kroneckerMap I₃ V)ᴴ) := by rw [hK1, hK2]
        _ = kroneckerMap I₃ V * (kroneckerMap I₃ Vᴴ * ρ * (kroneckerMap I₃ Vᴴ)ᴴ) *
              (kroneckerMap I₃ V)ᴴ := by simp only [Matrix.mul_assoc]
    rw [hproj_eq]
    dsimp [localCongruence]
    rw [hφ₂_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine (Finset.sum_congr rfl fun r _ => ?_).symm
    rw [mul_pureProj_mul_conjTranspose, hφ₂_eq r, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec]
  -- Lift back to `ρ = ∑ j : Fin N, pureProj (xMix j)` via unitary Gram freedom!
  obtain ⟨t₁, x₁, hx₁_sum⟩ := (posSemidef_iff_exists_sum_pureProj ρ).mp hPPT.1
  let N := t₁ + t₂
  let xPad : Fin N → Fin 3 × Fin 3 → ℂ := Fin.append x₁ (fun _ => 0)
  let cPad : Fin N → Fin 3 × Fin 3 → ℂ := Fin.append (fun _ : Fin t₁ => 0) cVec
  let uAPad : Fin N → Fin 3 → ℂ := Fin.append (fun _ : Fin t₁ => 0) uA
  let wBPad : Fin N → Fin 2 → ℂ := Fin.append (fun _ : Fin t₁ => 0) wB
  have hcPad_eq : ∀ j : Fin N, cPad j = vecTensor (uAPad j) (V.mulVec (wBPad j)) := by
    intro j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · ext ⟨a, b⟩
      simp [cPad, uAPad, Fin.append_left, vecTensor_apply]
    · simp [cPad, uAPad, wBPad, cVec, Fin.append_right]
  let yPad : Fin N → Fin 3 × Fin 3 → ℂ := fun j => (kroneckerMap I₃ P_B).mulVec (xPad j)
  have hxPad_sum : ∑ j : Fin N, pureProj (xPad j) = ρ := by
    dsimp [N, xPad]
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hx₁_sum]
  have hyc_eq : ∑ j : Fin N, pureProj (yPad j) = ∑ j : Fin N, pureProj (cPad j) := by
    have hL : ∑ j : Fin N, pureProj (yPad j) = localCongruence I₃ P_B ρ := by
      unfold localCongruence
      rw [← hxPad_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ =>
        (mul_pureProj_mul_conjTranspose (kroneckerMap I₃ P_B) (xPad j)).symm
    have hR : ∑ j : Fin N, pureProj (cPad j) = localCongruence I₃ P_B ρ := by
      dsimp [N, cPad]
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hcVec_sum]
    rw [hL, hR]
  obtain ⟨U, _, hUL, hUmap⟩ := exists_unitary_of_sum_pureProj_eq yPad cPad hyc_eq
  let xMix : Fin N → Fin 3 × Fin 3 → ℂ := fun r => ∑ j : Fin N, U r j • xPad j
  have hxMix_sum : ∑ r : Fin N, pureProj (xMix r) = ρ := by
    dsimp [xMix]
    rw [sum_pureProj_unitary_mix U hUL xPad, hxPad_sum]
  have hxMix_split : ∀ r : Fin N,
      xMix r = vecTensor (uAPad r) (V.mulVec (wBPad r)) +
        (kroneckerMap I₃ (pureProj q)).mulVec (xMix r) := by
    intro r
    have hP_part : (kroneckerMap I₃ P_B).mulVec (xMix r) = cPad r := by
      dsimp [xMix]
      rw [Matrix.mulVec_sum]
      calc
        (∑ j : Fin N, (kroneckerMap I₃ P_B).mulVec (U r j • xPad j))
            = ∑ j : Fin N, U r j • yPad j :=
              Finset.sum_congr rfl fun j _ => Matrix.mulVec_smul _ _ _
        _ = cPad r := (hUmap r).symm
    rw [← hcPad_eq r, ← hP_part]
    have hK : kroneckerMap I₃ P_B + kroneckerMap I₃ (pureProj q) = 1 := by
      calc
        kroneckerMap I₃ P_B + kroneckerMap I₃ (pureProj q)
            = kroneckerMap I₃ (P_B + pureProj q) := by
              ext a b; simp only [Matrix.add_apply, kroneckerMap_apply]; ring
        _ = kroneckerMap 1 1 := by rw [hVV_compl]
        _ = 1 := kroneckerMap_one
    have hv := congrArg (fun M => M.mulVec (xMix r)) hK
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
    exact hv.symm
  -- Choose `η r ∈ ℂ² \ {0}` orthogonal to `wBPad r`, and `uVec r := V.mulVec (η r) ∈ w₀ᗮ \ {0}`!
  choose η hη_ne hη_orth using fun r : Fin N => exists_orthog_fin2 (wBPad r)
  let uVec : Fin N → Fin 3 → ℂ := fun r => V.mulVec (η r)
  have hVh_q : Vᴴ.mulVec q = 0 := by
    have hqq : star q ⬝ᵥ q = 1 := by
      have htr : (pureProj q).trace = 1 := by
        have ht := congrArg Matrix.trace hVV_compl
        rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at ht
        have htrVV : (V * Vᴴ).trace = 2 := by
          rw [Matrix.trace_mul_comm, hV_iso, Matrix.trace_one, Fintype.card_fin]
          norm_num
        linear_combination ht - htrVV
      simpa [Matrix.trace, pureProj_apply, dotProduct, mul_comm] using htr
    have h1 : Vᴴ.mulVec ((V * Vᴴ + pureProj q).mulVec q) = Vᴴ.mulVec ((1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec q) := by
      rw [hVV_compl]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec, pureProj_mulVec, hqq, one_smul] at h1
    ext idx
    have hi := congrFun h1 idx
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have huVec_ne : ∀ r : Fin N, uVec r ≠ 0 := by
    intro r h0
    apply hη_ne r
    have h1 := congrArg Vᴴ.mulVec h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec] at h1
    exact h1
  have huVec_w₀ : ∀ r : Fin N, star w₀ ⬝ᵥ uVec r = 0 := by
    intro r
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    have hqu : star q ⬝ᵥ uVec r = 0 := by
      have hadj : star q ⬝ᵥ V.mulVec (η r) = star (Vᴴ.mulVec q) ⬝ᵥ η r := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      dsimp [uVec]
      rw [hadj, hVh_q, star_zero, zero_dotProduct]
    rw [hq_eq, star_smul, smul_dotProduct, smul_eq_mul] at hqu
    exact star_ne_zero.mpr hc_ne |> (mul_eq_zero.mp hqu).resolve_left
  refine inSchmidtCone_two_schurGraphDilate_of_hyperplane_sum D₀ xMix uVec huVec_ne ?_ ?_ hxMix_sum
  · intro r i
    have hslice_eq : (fun b : Fin 3 => xMix r (i, b)) =
        uAPad r i • V.mulVec (wBPad r) +
          (star q ⬝ᵥ fun b => xMix r (i, b)) • q := by
      ext b
      have hsp := congrFun (hxMix_split r) (i, b)
      rw [Pi.add_apply] at hsp
      have h2 : ((kroneckerMap I₃ (pureProj q)).mulVec (xMix r)) (i, b) =
          ((star q ⬝ᵥ fun b' => xMix r (i, b')) • q) b := by
        simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, I₃, Matrix.one_apply,
          Fintype.sum_prod_type, pureProj_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, Pi.star_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by ring
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun b' _ => by simp [hi'.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsp, h2]
      simp [vecTensor_apply, Pi.add_apply, Pi.smul_apply]
    rw [hslice_eq, dotProduct_add, dotProduct_smul, dotProduct_smul]
    have hadj_V : ∀ y : Fin 3 → ℂ,
        star (V.mulVec (η r)) ⬝ᵥ y = star (η r) ⬝ᵥ Vᴴ.mulVec y := by
      intro y
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hdot1 : star (uVec r) ⬝ᵥ V.mulVec (wBPad r) = 0 := by
      dsimp [uVec]
      rw [hadj_V, Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec, hη_orth r]
    have hdot2 : star (uVec r) ⬝ᵥ q = 0 := by
      dsimp [uVec]
      rw [hadj_V, hVh_q, dotProduct_zero]
    rw [hdot1, hdot2, smul_zero, smul_zero, add_zero]
  · intro r
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hadj : star (uVec r) ⬝ᵥ (D₀ i)ᴴ.mulVec (fun b => xMix r (i, b)) =
        star ((D₀ i).mulVec (uVec r)) ⬝ᵥ (fun b => xMix r (i, b)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hadj, hD₀_ker i (uVec r) (huVec_w₀ r), star_zero, zero_dotProduct]

/-- **Explicit Scalar-Plus-Rank-One-Functional Schur-Graph Settlement (`D'_i = α_i I_3 + ζ_i w_0ᴴ`)**:
for every `3 ⊗ 3` `IsPPT` operator `ρ`, nonzero `w₀ ∈ ℂ³ \ {0}`, scalar tuple `α : Fin 3 → ℂ`,
and vector family `ζ : Fin 3 → Fin 3 → ℂ`, the explicit coupling
`D'_i a b = α_i δ_{a,b} + ζ_i a * star (w₀ b)` satisfies
`InSchmidtCone 2 (schurGraphDilate D' ρ)` unconditionally. -/
theorem inSchmidtCone_two_schurGraphDilate_of_scalar_add_rankOne
    {w₀ : Fin 3 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 3 → ℂ) (ζ : Fin 3 → Fin 3 → ℂ)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    let D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
      fun i => α i • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        Matrix.of fun a b => ζ i a * star (w₀ b)
    InSchmidtCone 2 (schurGraphDilate D' ρ) := by
  intro D'
  refine inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace D' hw₀ α (fun i u hu => ?_) hPPT
  dsimp [D']
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hr1 : (Matrix.of fun a b : Fin 3 => ζ i a * star (w₀ b)).mulVec u = 0 := by
    ext a
    have hdot : (∑ b : Fin 3, ζ i a * star (w₀ b) * u b) = ζ i a * (star w₀ ⬝ᵥ u) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [hdot, hu, mul_zero]
  change α i • u + (Matrix.of fun a b : Fin 3 => ζ i a * star (w₀ b)).mulVec u = α i • u
  rw [hr1, add_zero]

/-- **Unconditional Dual Decomposability of `St(2, 3)` `I_3`-Schur Lifts with Orthogonal-Plane
Eigenspace Couplings**:
every `1`-positive two-qutrit map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` admitting a coupling family
`D' : Fin 3 → M_3(ℂ)` such that `(grassmannSchurMatrix κ' D' V).PosSemidef` holds for all
`V ∈ St(2, 3)` and `D'_i u = α_i • u` on `w_0ᗮ` (`w_0 ≠ 0`) is unconditionally decomposable, as is
the full `2`-positive lift `trivialLift Fin.castSuccEmb κ' + choiRankLift 1 D' : M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem isDecomposableMap_of_swapped_qutrit_identityLift_orthog_eigenspace
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hκ1 : IsKPositive 1 κ')
    (hGS : ∀ V : Matrix (Fin 3) (Fin 2) ℂ, Vᴴ * V = 1 →
      (grassmannSchurMatrix κ' D' V).PosSemidef)
    {w₀ : Fin 3 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 3 → ℂ)
    (heig : ∀ (i : Fin 3) (u : Fin 3 → ℂ), star w₀ ⬝ᵥ u = 0 → (D' i).mulVec u = α i • u) :
    IsDecomposableMap κ' ∧
      IsDecomposableMap
        (trivialLift Fin.castSuccEmb κ' + choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  have hκ_dec : IsDecomposableMap κ' :=
    isDecomposableMap_of_forall_isPPT_schurGraphDilate_inSchmidtCone_two hκ1 hGS
      (fun _ hPPT => inSchmidtCone_two_schurGraphDilate_of_orthog_eigenspace D' hw₀ α heig hPPT)
  have hPin1 : psdPseudoInv (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent Matrix.isHermitian_one (Matrix.mul_one 1)
  have hone_psd : (1 : Matrix (Fin 3) (Fin 3) ℂ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hCP : IsCompletelyPositive (choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
    isCompletelyPositive_choiRankLift hone_psd fun i => by
      rw [hPin1, Matrix.mul_one, Matrix.mul_one]
  exact ⟨hκ_dec, isDecomposableMap_add
    ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb κ').mpr hκ_dec)
    (isDecomposableMap_of_isCompletelyPositive hCP)⟩

/-! ### Section 4: Unconditional `4 ⊗ 4` (`E35`) rank-`≤ 5` Krylov product-kernel & Lee Case-2 `InSchmidtCone 3` settlement -/

/-- **Krylov Product-Kernel Existence Theorem on `Fin 4 × Fin 4` (Operator Rank `≤ 5`)**:
every two-ququart matrix `ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ` satisfying
`HasOperatorRankAtMost 5 ρ` admits a nonzero product vector `vecTensor x y` (`x ≠ 0`, `y ≠ 0`) in
`ker ρ`. -/
theorem exists_product_kernel_of_hasOperatorRankAtMost_fin4_five
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hrank : HasOperatorRankAtMost 5 ρ) :
    ∃ (x : Fin 4 → ℂ) (y : Fin 4 → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ρ.mulVec (vecTensor x y) = 0 := by
  rcases hrank with ⟨u, v, hρ_eq⟩
  let M₀ : Matrix (Fin 5) (Fin 4) ℂ := Matrix.of fun a j => star (v a (0, j))
  let M₁ : Matrix (Fin 5) (Fin 4) ℂ := Matrix.of fun a j => star (v a (1, j))
  let M₂ : Matrix (Fin 5) (Fin 4) ℂ := Matrix.of fun a j => star (v a (2, j))
  obtain ⟨x₃, y, hx₃_ne, hy_ne, hker⟩ :=
    exists_bilinear_zero_fin3_succ (by decide : 0 < 4) M₀ M₁ M₂
  let x : Fin 4 → ℂ := Fin.lastCases 0 x₃
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hx₃_ne
    ext i
    have hi := congrFun h0 i.castSucc
    simpa [x] using hi
  refine ⟨x, y, hx_ne, hy_ne, ?_⟩
  have horth : ∀ a : Fin 5,
      ∑ q : Fin 4 × Fin 4, star (v a q) * vecTensor x y q = 0 := by
    intro a
    have ha := congrFun hker a
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlast0 : (∑ j : Fin 4, star (v a (Fin.last 3, j)) * vecTensor x y (Fin.last 3, j)) = 0 := by
      have hx_last : x (Fin.last 3) = 0 := by dsimp [x]; exact Fin.lastCases_last
      refine Finset.sum_eq_zero fun j _ => by
        rw [vecTensor_apply, hx_last, zero_mul, mul_zero]
    rw [hlast0, add_zero, Fin.sum_univ_three]
    have hsplit : ∀ i : Fin 3,
        (∑ j : Fin 4, star (v a (i.castSucc, j)) * vecTensor x y (i.castSucc, j)) =
          x₃ i * ∑ j : Fin 4, star (v a (i.castSucc, j)) * y j := by
      intro i
      simp only [x, vecTensor_apply, Fin.lastCases_castSucc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [hsplit]
    rw [Pi.zero_apply] at ha
    rw [← ha]
    simp only [M₀, M₁, M₂, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1 <;> refine Finset.sum_congr rfl fun j _ => by dsimp; ring
    · refine Finset.sum_congr rfl fun j _ => by dsimp; ring
  ext p_idx
  rw [Matrix.mulVec, dotProduct]
  simp only [hρ_eq p_idx, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h1 : (∑ q : Fin 4 × Fin 4, u a p_idx * star (v a q) * vecTensor x y q) =
      u a p_idx * ∑ q : Fin 4 × Fin 4, star (v a q) * vecTensor x y q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [h1, horth a, mul_zero]

/-- **Unconditional Single-Product-Kernel Two-Ququart (`4 ⊗ 4`) `InSchmidtCone 3` Theorem**
(formalizing Case 2 of Soojoon Lee, `arXiv:2612.11228`, Theorem 1):
every `4 ⊗ 4` `IsPPT` operator admitting a nonzero product vector `u ⊗ w` in `ker ρ` or
`ker ρ^{T_B}` lies unconditionally in `InSchmidtCone 3`. -/
theorem inSchmidtCone_three_of_isPPT_fin4_fin4_of_product_kernel
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 4 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB ρ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 3 ρ := by
  have hdirect : ∀ {w' : Fin 4 → ℂ}, w' ≠ 0 →
      ρ.mulVec (vecTensor u w') = 0 → InSchmidtCone 3 ρ := by
    intro w' hw' hk
    obtain ⟨U_A, nu, hnu_pos, hUA_R, hUA_L, hUA_last, _⟩ :=
      exists_unitary_mulVec_single_last (d := 3) hu
    let E₂ : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of fun i a => if (a = 0 ∧ i = 2) ∨ (a = 1 ∧ i = 3) then (1 : ℂ) else 0
    let E₂' : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of fun i a => if (a = 0 ∧ i = 0) ∨ (a = 1 ∧ i = 1) then (1 : ℂ) else 0
    let W₂ : Matrix (Fin 4) (Fin 2) ℂ := U_A * E₂
    let W₂' : Matrix (Fin 4) (Fin 2) ℂ := U_A * E₂'
    let P : Matrix (Fin 4) (Fin 4) ℂ := W₂ * W₂ᴴ
    have hE_split : E₂ * E₂ᴴ + E₂' * E₂'ᴴ = 1 := by
      ext a b
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [E₂, E₂']
    have hP_compl : (1 : Matrix (Fin 4) (Fin 4) ℂ) - P = W₂' * W₂'ᴴ := by
      have hsum : P + W₂' * W₂'ᴴ = 1 := by
        dsimp [P, W₂, W₂']
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        calc
          U_A * E₂ * (E₂ᴴ * U_Aᴴ) + U_A * E₂' * (E₂'ᴴ * U_Aᴴ)
              = U_A * (E₂ * E₂ᴴ + E₂' * E₂'ᴴ) * U_Aᴴ := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hE_split, Matrix.mul_one, hUA_R]
      rw [← hsum, add_sub_cancel_left]
    have hQP : HasOperatorRankAtMost 2 ((1 : Matrix (Fin 4) (Fin 4) ℂ) - P) := by
      rw [hP_compl]
      exact ⟨fun a i => W₂' i a, fun a j => W₂' j a, fun i j => by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
    let u₂ : Fin 2 → ℂ := ![(0 : ℂ), (nu : ℂ)]
    have hnu_ne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnu_pos)
    have hu₂_ne : u₂ ≠ 0 := fun h0 => hnu_ne (by simpa [u₂] using congrFun h0 1)
    have hW₂_u₂ : W₂.mulVec u₂ = u := by
      have hE₂_u₂ : E₂.mulVec u₂ = (nu : ℂ) • Pi.single (Fin.last 3) (1 : ℂ) := by
        ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        fin_cases i <;> simp [E₂, u₂, Fin.last]
      dsimp [W₂]
      rw [← Matrix.mulVec_mulVec, hE₂_u₂, Matrix.mulVec_smul, hUA_last, smul_smul]
      have hnu_inv : (nu : ℂ) * ((nu⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (ne_of_gt hnu_pos)
      rw [hnu_inv, one_smul]
    let I₄ : Matrix (Fin 4) (Fin 4) ℂ := 1
    let ρ₂ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := localCongruence W₂ᴴ I₄ ρ
    have hρ₂_PPT : IsPPT ρ₂ := isPPT_localCongruence W₂ᴴ I₄ hPPT
    have hρ₂_ker : ρ₂.mulVec (vecTensor u₂ w') = 0 := by
      dsimp [ρ₂, localCongruence]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kroneckerMap_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hW₂_u₂, hk, Matrix.mulVec_zero]
    have hρ₂_sep : IsSeparable ρ₂ :=
      isSeparable_twoByFour_of_product_kernel hρ₂_PPT hu₂_ne hw' (Or.inl hρ₂_ker)
    have hproj_eq : localCongruence P I₄ ρ = localCongruence W₂ I₄ ρ₂ := by
      dsimp [ρ₂, P, localCongruence]
      have hK1 : kroneckerMap W₂ I₄ * kroneckerMap W₂ᴴ I₄ = kroneckerMap (W₂ * W₂ᴴ) I₄ := by
        rw [kroneckerMap_mul, Matrix.mul_one]
      have hK2 : (kroneckerMap W₂ᴴ I₄)ᴴ * (kroneckerMap W₂ I₄)ᴴ =
          (kroneckerMap (W₂ * W₂ᴴ) I₄)ᴴ := by
        rw [← Matrix.conjTranspose_mul, hK1]
      calc
        kroneckerMap (W₂ * W₂ᴴ) I₄ * ρ * (kroneckerMap (W₂ * W₂ᴴ) I₄)ᴴ
            = (kroneckerMap W₂ I₄ * kroneckerMap W₂ᴴ I₄) * ρ *
                ((kroneckerMap W₂ᴴ I₄)ᴴ * (kroneckerMap W₂ I₄)ᴴ) := by rw [hK1, hK2]
        _ = kroneckerMap W₂ I₄ * (kroneckerMap W₂ᴴ I₄ * ρ * (kroneckerMap W₂ᴴ I₄)ᴴ) *
              (kroneckerMap W₂ I₄)ᴴ := by simp only [Matrix.mul_assoc]
    have hproj_cone : InSchmidtCone 1 (localCongruence P I₄ ρ) := by
      rw [hproj_eq]
      exact inSchmidtCone_localCongruence W₂ I₄ hρ₂_sep
    exact inSchmidtCone_of_localProjectionA hPPT.1 hQP hproj_cone
  rcases hker with hk | hk_pt
  · exact hdirect hw hk
  · have hPT_PPT : IsPPT (partialTransposeB ρ) :=
      ⟨hPPT.2, by rw [partialTransposeB_partialTransposeB]; exact hPPT.1⟩
    have hk' : ρ.mulVec (vecTensor u (star w)) = 0 := by
      have h := partialTransposeB_mulVec_conj_product_zero hPT_PPT u w hk_pt
      rwa [partialTransposeB_partialTransposeB] at h
    exact hdirect (star_ne_zero.mpr hw) hk'

/-- **Unconditional Birank-`(5, 5)` and Rank-`≤ 5` Two-Ququart (`4 ⊗ 4`) PPT `InSchmidtCone 3`
Theorem**:
every `4 ⊗ 4` `IsPPT` operator `ρ` satisfying `HasOperatorRankAtMost 5 ρ` or
`HasOperatorRankAtMost 5 (partialTransposeB ρ)` — covering **all birank-`(5, 5)` two-ququart edge
and non-edge PPT entangled states** — lies unconditionally in `InSchmidtCone 3`. -/
theorem inSchmidtCone_three_of_isPPT_fin4_fin4_of_rank_or_ptRank_le_five
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 5 ρ ∨ HasOperatorRankAtMost 5 (partialTransposeB ρ)) :
    InSchmidtCone 3 ρ := by
  rcases hrank with hr | hpt
  · obtain ⟨x, y, hx, hy, hker⟩ := exists_product_kernel_of_hasOperatorRankAtMost_fin4_five hr
    exact inSchmidtCone_three_of_isPPT_fin4_fin4_of_product_kernel hPPT hx hy (Or.inl hker)
  · obtain ⟨x, y, hx, hy, hker⟩ := exists_product_kernel_of_hasOperatorRankAtMost_fin4_five hpt
    exact inSchmidtCone_three_of_isPPT_fin4_fin4_of_product_kernel hPPT hx hy (Or.inr hker)

/-! ### Section 5: `Gr(2, 4)` full-map CP local-graph positivity & unitary block-codomain decomposability equivalence (`E35`) -/

/-- Unitary `4 × 4` block-frame assembly `[V | W] : Matrix (Fin 4) (Fin 4) ℂ` from a Hodge-dual
pair `V, W : Matrix (Fin 4) (Fin 2) ℂ` (`cols 0,1 = V`, `cols 2,3 = W`). -/
def hodgeDualUnitary (V W : Matrix (Fin 4) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if h : j.1 < 2 then V i ⟨j.1, h⟩
    else W i ⟨j.1 - 2, by omega⟩

theorem hodgeDualUnitary_mul_conjTranspose {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hVW : V * Vᴴ + W * Wᴴ = 1) :
    hodgeDualUnitary V W * (hodgeDualUnitary V W)ᴴ = 1 := by
  rw [← hVW]
  ext i k
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, hodgeDualUnitary,
    Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  dsimp
  ring

theorem conjTranspose_mul_hodgeDualUnitary {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    (hodgeDualUnitary V W)ᴴ * hodgeDualUnitary V W = 1 := by
  have hVhW : Vᴴ * W = 0 := by
    have h1 : Vᴴ * (V * Vᴴ + W * Wᴴ) * W = Vᴴ * (1 : Matrix (Fin 4) (Fin 4) ℂ) * W := by
      rw [hVW]
    have h2 : (Vᴴ * V) * (Vᴴ * W) + (Vᴴ * W) * (Wᴴ * W) = Vᴴ * W := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one] using h1
    rw [hV, hW, Matrix.one_mul, Matrix.mul_one] at h2
    ext a b
    have hab := congrFun (congrFun h2 a) b
    simp only [Matrix.add_apply, Matrix.zero_apply] at hab ⊢
    linear_combination hab
  have hWhV : Wᴴ * V = 0 := by
    have h := congrArg Matrix.conjTranspose hVhW
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h
  ext a b
  have hentry : ((hodgeDualUnitary V W)ᴴ * hodgeDualUnitary V W) a b =
      if ha : a.1 < 2 then
        if hb : b.1 < 2 then (Vᴴ * V) ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else (Vᴴ * W) ⟨a.1, ha⟩ ⟨b.1 - 2, by omega⟩
      else
        if hb : b.1 < 2 then (Wᴴ * V) ⟨a.1 - 2, by omega⟩ ⟨b.1, hb⟩
        else (Wᴴ * W) ⟨a.1 - 2, by omega⟩ ⟨b.1 - 2, by omega⟩ := by
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hodgeDualUnitary]
  rw [hentry]
  fin_cases a <;> fin_cases b <;> simp [hV, hW, hVhW, hWhV]

/-- **`Gr(2, 4)` Full-Map CP Local-Graph Positivity & Block-Unitary Decomposability Equivalence
(`E35`)**:
for every `2`-positive linear map `Φ : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` and unitary `2 + 2` splitting
`[V | W] ∈ U(4)`, both `8 × 8` diagonal Choi matrices `choiMatrix (codomainCongruenceMap Vᴴ Φ)` and
`choiMatrix (codomainCongruenceMap Wᴴ Φ)` and every local-Bob graph Choi matrix
`choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ)` (`K ∈ M_2(ℂ)`) are positive semidefinite, while
`Φ` is decomposable if and only if its `[V | W]`-rotated block map
`codomainCongruenceMap (hodgeDualUnitary V W)ᴴ Φ` is decomposable. -/
theorem hodgeDual_fullMap_localGraph_choi_posSemidef_and_decomposable_iff
    {Φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hΦ : IsKPositive 2 Φ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hVW : V * Vᴴ + W * Wᴴ = 1) :
    (choiMatrix (codomainCongruenceMap Vᴴ Φ)).PosSemidef ∧
      (choiMatrix (codomainCongruenceMap Wᴴ Φ)).PosSemidef ∧
      (∀ K : Matrix (Fin 2) (Fin 2) ℂ,
        (choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ)).PosSemidef) ∧
      (IsDecomposableMap (codomainCongruenceMap (hodgeDualUnitary V W)ᴴ Φ) ↔
        IsDecomposableMap Φ) := by
  obtain ⟨hCP_V, hCP_W, hCP_tilt⟩ :=
    hodgeDual_fullMap_twoFrame_compressions_isCompletelyPositive hΦ hV hW
  have hUR : hodgeDualUnitary V W * (hodgeDualUnitary V W)ᴴ = 1 :=
    hodgeDualUnitary_mul_conjTranspose hVW
  refine ⟨(isCompletelyPositive_iff_choiMatrix_posSemidef _).mp hCP_V,
    (isCompletelyPositive_iff_choiMatrix_posSemidef _).mp hCP_W,
    fun K => ?_,
    isDecomposableMap_codomainCongruenceMap_iff_of_mul_eq_one hUR Φ⟩
  have hK_eq : V + W * K = V * (1 : Matrix (Fin 2) (Fin 2) ℂ) + W * K := by
    rw [Matrix.mul_one]
  rw [hK_eq]
  exact (isCompletelyPositive_iff_choiMatrix_posSemidef _).mp (hCP_tilt 1 K)

end TruthMines.QuquartPPTSchmidtNumber
