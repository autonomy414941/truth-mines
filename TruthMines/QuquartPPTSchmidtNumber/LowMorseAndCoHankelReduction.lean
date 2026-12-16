import TruthMines.QuquartPPTSchmidtNumber.IrreducibleCramerAndThreeDimIntersection

/-!
# Low-Morse Whitened Witness Structure, Strict-`(6, 5)` Co-Hankel Kernel Reduction, and Extremal-Birank Single-Step Descent for Yang–Leung–Tang Question 3.9

Unifies the minimum-trace kernel-PT descent (`KernelPTDescent.lean`), the extremal Hankel /
Co-Hankel Cholesky canonical forms (`HankelExtremalReduction.lean`), and the jointly irreducible
Bob coupling & `3 × 4` projective intersection machinery
(`IrreducibleCramerAndThreeDimIntersection.lean`) into a single sharpened reduction of
Yang–Leung–Tang (2016) Question 3.9 (`3 ⊗ 4` PPT Schmidt-number problem):

1. **Extremal-Birank Lifting of Single-Step PPT Descent (`exists_ppt_descent_of_extremal_biranks`)**:
   Strong induction on `posEigCount τ + posEigCount (partialTransposeB τ)` via traceless `(2, 4)`
   PPT perturbations (`k² + l² ≥ 66`) lifts single-step `InSchmidtCone 2` PPT descent from extremal
   biranks `{(5, 5), (5, 6), (6, 5)}` to *all* entangled `2 ⊗ 4` PPT operators.

2. **Exact Hankel Partial-Transpose Shift Law, `Hᴴ Q₀^{T_B} H = 0 → Q₀ = 0`, and Whitened
   Traceless Indefiniteness (`hankel_partialTransposeB_apply`,
   `hankel_quad_partialTransposeB_eq_zero_imp_eq_zero`,
   `hankel_whitened_witness_ne_zero_and_trace_zero`)**:
   Proves via `8` moment-curve product partial conjugates that no nonzero `Q₀ ≥ 0` is annihilated by
   `H ↦ Hᴴ Q₀^{T_B} H`, establishing `J̃ = K₅ᴴ Hᴴ Q₀^{T_B} H K₅ ≠ 0` and `J̃.trace = 0` for every
   nonzero `Q₀ ≥ 0` supported in `ker((H (K₅ K₅ᴴ) Hᴴ)^{T_B})`.

3. **Spectral Bottom-`3` Sum Negativity and Morse-Index-`≥ 3` Elimination
   (`negEigCount`, `exists_three_smallest_eigenvalues_sum_neg_of_trace_zero`,
   `exists_ker_pt_witness_neg_of_three_le_negEigCount`)**:
   Proves that every nonzero traceless Hermitian matrix on `Fin n` (`5 ≤ n`) has `1 ≤ negEigCount`
   and strictly negative sum of any `3` bottom eigenvalues, and eliminates all `3 ≤ negEigCount`
   kernel-PT witnesses via `exists_nonzero_schurGraph_sr_le_two_on_threeDim_subspace`.

4. **Parameter-Free `3`-D Co-Hankel Kernel `ker(hankelEmbed24ᴴ)`, Rank-`1` `3`-D Nonpositive
   Intersection, and Unified Master Low-Morse Reduction
   (`coHankel_ker_pt_iff_mul_hankelEmbed24_eq_zero`,
   `rankOne_witness_exists_nonzero_sr_le_two_nonpos_of_rank_six`,
   `qutritQuquartQuestion39_of_irreducible_lowMorse_hankel_and_strictCoHankel_witness`)**:
   Routes all rank-`≤ 5` Co-Hankel states into the Hankel branch, characterizes the parameter-free
   `3`-D partial-transpose kernel of strict birank-`(6, 5)` Co-Hankel states, proves the universal
   `6 - 3 = 3` nonpositive `SR ≤ 2` intersection for rank-`1` witnesses, and reduces Question 3.9
   unconditionally to Morse-index-`{1, 2}` (`negEigCount ≤ 2`) witness negativity on jointly
   irreducible Hankel `(5, 5)/(5, 6)` and strict-`(6, 5)` Co-Hankel states.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Lifting single-step PPT descent from extremal biranks `{(5, 5), (5, 6), (6, 5)}` -/

private theorem isPPT_add_twoByFour
    {A B : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hA : IsPPT A) (hB : IsPPT B) :
    IsPPT (A + B) := by
  refine ⟨hA.1.add hB.1, ?_⟩
  have hpt : partialTransposeB (A + B) = partialTransposeB A + partialTransposeB B := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [partialTransposeB]
  rw [hpt]
  exact hA.2.add hB.2

private theorem isPPT_real_smul_twoByFour
    {w : ℝ} (hw : 0 ≤ w) {A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hA : IsPPT A) :
    IsPPT ((w : ℂ) • A) := by
  have hwc : (0 : ℂ) ≤ (w : ℂ) := Complex.nonneg_iff.mpr ⟨by simp [hw], by simp⟩
  refine ⟨hA.1.smul hwc, ?_⟩
  have hpt : partialTransposeB ((w : ℂ) • A) = (w : ℂ) • partialTransposeB A := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [partialTransposeB]
  rw [hpt]
  exact hA.2.smul hwc

private theorem inSchmidtCone_two_schurGraphDilate_of_sep_or_rank_le_four
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    (h : IsSeparable τ ∨ HasOperatorRankAtMost 4 τ ∨ HasOperatorRankAtMost 4 (partialTransposeB τ)) :
    InSchmidtCone 2 (schurGraphDilate D τ) := by
  rcases h with hsep | hr4 | hpt4
  · exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep
  · exact inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D hPPT (Or.inl hr4)
  · exact inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D hPPT (Or.inr hpt4)

/-- **Extremal-Birank Lifting of Single-Step PPT Descent (`{(5, 5), (5, 6), (6, 5)} → All PPT(2, 4)`)**:
if every entangled `2 ⊗ 4` `IsPPT` operator `τ` of extremal birank `(5, 5)`, `(5, 6)`, or `(6, 5)`
admits a single-step `InSchmidtCone 2` PPT peel-off `σ ≠ 0` with `IsPPT (τ - σ)`, then *every*
entangled `2 ⊗ 4` `IsPPT` operator of birank `≥ (5, 5)` admits such a single-step PPT peel-off. -/
theorem exists_ppt_descent_of_extremal_biranks
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (hext_desc : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      HasOperatorRankAtMost 6 τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
      (HasOperatorRankAtMost 5 τ ∨ HasOperatorRankAtMost 5 (partialTransposeB τ)) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ)) :
    ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ) := by
  have hsingle : ∀ (w : ℝ) (τ₁ τ₂ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      0 < w → τ₁ ≠ 0 → IsPPT τ₁ →
      (∀ hsep : ¬ IsSeparable τ₁,
        ∀ hr4 : ¬ HasOperatorRankAtMost 4 τ₁,
        ∀ hpt4 : ¬ HasOperatorRankAtMost 4 (partialTransposeB τ₁),
        ∃ σ₁, σ₁ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ₁) ∧ IsPPT (τ₁ - σ₁)) →
      IsPPT τ₂ →
      ∃ σ, σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT ((w : ℂ) • τ₁ + τ₂ - σ) := by
    intro w τ₁ τ₂ hw hτ₁_ne hP₁ hIH₁ hP₂
    have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw)
    by_cases hsep : IsSeparable τ₁
    · refine ⟨(w : ℂ) • τ₁, smul_ne_zero hw_ne hτ₁_ne, ?_, ?_⟩
      · have hs : schurGraphDilate D ((w : ℂ) • τ₁) = (w : ℂ) • schurGraphDilate D τ₁ := by
          simp [schurGraphDilate]
        rw [hs]
        exact inSchmidtCone_smul_of_nonneg (le_of_lt hw)
          (inSchmidtCone_two_schurGraphDilate_of_sep_or_rank_le_four D hP₁ (Or.inl hsep))
      · simpa using hP₂
    by_cases hr4 : HasOperatorRankAtMost 4 τ₁
    · refine ⟨(w : ℂ) • τ₁, smul_ne_zero hw_ne hτ₁_ne, ?_, ?_⟩
      · have hs : schurGraphDilate D ((w : ℂ) • τ₁) = (w : ℂ) • schurGraphDilate D τ₁ := by
          simp [schurGraphDilate]
        rw [hs]
        exact inSchmidtCone_smul_of_nonneg (le_of_lt hw)
          (inSchmidtCone_two_schurGraphDilate_of_sep_or_rank_le_four D hP₁ (Or.inr (Or.inl hr4)))
      · simpa using hP₂
    by_cases hpt4 : HasOperatorRankAtMost 4 (partialTransposeB τ₁)
    · refine ⟨(w : ℂ) • τ₁, smul_ne_zero hw_ne hτ₁_ne, ?_, ?_⟩
      · have hs : schurGraphDilate D ((w : ℂ) • τ₁) = (w : ℂ) • schurGraphDilate D τ₁ := by
          simp [schurGraphDilate]
        rw [hs]
        exact inSchmidtCone_smul_of_nonneg (le_of_lt hw)
          (inSchmidtCone_two_schurGraphDilate_of_sep_or_rank_le_four D hP₁ (Or.inr (Or.inr hpt4)))
      · simpa using hP₂
    obtain ⟨σ₁, hσ₁_ne, hσ₁_cone, hP_sub₁⟩ := hIH₁ hsep hr4 hpt4
    refine ⟨(w : ℂ) • σ₁, smul_ne_zero hw_ne hσ₁_ne, ?_, ?_⟩
    · have hs : schurGraphDilate D ((w : ℂ) • σ₁) = (w : ℂ) • schurGraphDilate D σ₁ := by
        simp [schurGraphDilate]
      rw [hs]
      exact inSchmidtCone_smul_of_nonneg (le_of_lt hw) hσ₁_cone
    · have hEq : (w : ℂ) • τ₁ + τ₂ - (w : ℂ) • σ₁ = (w : ℂ) • (τ₁ - σ₁) + τ₂ := by
        rw [smul_sub]; abel
      rw [hEq]
      exact isPPT_add_twoByFour (isPPT_real_smul_twoByFour (le_of_lt hw) hP_sub₁) hP₂
  suffices hN : ∀ N : ℕ, ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      ∀ hPPT : IsPPT τ,
        posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian ≤ N →
        ¬ IsSeparable τ →
        ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
        ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ) by
    intro τ hPPT hsep hr4 hpt4
    exact hN _ τ hPPT (Nat.le_refl _) hsep hr4 hpt4
  intro N
  induction N with
  | zero =>
    intro τ hPPT hle _ hr4 _
    exact absurd (hasOperatorRankAtMost_of_posEigCount_le hPPT.1 (by omega)) hr4
  | succ n ih =>
    intro τ hPPT hle hsep hr4 hpt4
    have hτ_ne : τ ≠ 0 := fun h0 => hsep (by rw [h0]; exact inSchmidtCone_zero 1)
    have hk_ge5 : 5 ≤ posEigCount hPPT.1.isHermitian := by
      by_contra hlt; exact hr4 (hasOperatorRankAtMost_of_posEigCount_le hPPT.1 (by omega))
    have hl_ge5 : 5 ≤ posEigCount hPPT.2.isHermitian := by
      by_contra hlt; exact hpt4 (hasOperatorRankAtMost_of_posEigCount_le hPPT.2 (by omega))
    by_cases h66 : 66 ≤ (posEigCount hPPT.1.isHermitian) ^ 2 +
        (posEigCount hPPT.2.isHermitian) ^ 2
    · obtain ⟨H₀, hH₀_ne, hH₀_herm, htr, hk1, hk2⟩ :=
        exists_traceless_ppt_perturbation_of_sq_sum_ge_66 hPPT h66
      obtain ⟨τ_pos, τ_neg, w_pos, w_neg, hw_pos, hw_neg, hP_pos, hP_neg, hsplit, hlt_pos, hlt_neg⟩ :=
        exists_ppt_segment_split_of_traceless_perturbation hPPT hH₀_ne hH₀_herm htr hk1 hk2
      by_cases hpos0 : τ_pos = 0
      · have hneg_ne : τ_neg ≠ 0 := by
          intro hneg0
          apply hτ_ne
          rw [hsplit, hpos0, hneg0, smul_zero, smul_zero, add_zero]
        obtain ⟨σ, hσ_ne, hσ_cone, hsub⟩ :=
          hsingle w_neg τ_neg 0 hw_neg hneg_ne hP_neg
            (fun hs1 hr1 hp1 => ih τ_neg hP_neg (by omega) hs1 hr1 hp1)
            ⟨Matrix.PosSemidef.zero, by rw [partialTransposeB_zero]; exact Matrix.PosSemidef.zero⟩
        refine ⟨σ, hσ_ne, hσ_cone, ?_⟩
        have hEq : τ - σ = (w_neg : ℂ) • τ_neg + 0 - σ := by
          rw [hsplit, hpos0, smul_zero, zero_add, add_zero]
        rwa [hEq]
      · obtain ⟨σ, hσ_ne, hσ_cone, hsub⟩ :=
          hsingle w_pos τ_pos ((w_neg : ℂ) • τ_neg) hw_pos hpos0 hP_pos
            (fun hs1 hr1 hp1 => ih τ_pos hP_pos (by omega) hs1 hr1 hp1)
            (isPPT_real_smul_twoByFour (le_of_lt hw_neg) hP_neg)
        refine ⟨σ, hσ_ne, hσ_cone, ?_⟩
        rwa [← hsplit] at hsub
    · have hk_le6 : posEigCount hPPT.1.isHermitian ≤ 6 := by nlinarith
      have hl_le6 : posEigCount hPPT.2.isHermitian ≤ 6 := by nlinarith
      have hk5_or_l5 : posEigCount hPPT.1.isHermitian ≤ 5 ∨ posEigCount hPPT.2.isHermitian ≤ 5 := by
        by_contra hboth; push Not at hboth; nlinarith
      exact hext_desc τ hPPT hsep hr4 hpt4
        (hasOperatorRankAtMost_of_posEigCount_le hPPT.1 hk_le6)
        (hasOperatorRankAtMost_of_posEigCount_le hPPT.2 hl_le6)
        (hk5_or_l5.imp (hasOperatorRankAtMost_of_posEigCount_le hPPT.1)
          (hasOperatorRankAtMost_of_posEigCount_le hPPT.2))

private theorem exists_localCongruence_ppt_descent_transfer
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ} (hD : IsJointlyIrreducibleCoupling D)
    {A_loc A_inv : Matrix (Fin 2) (Fin 2) ℂ}
    {B_loc B_inv : Matrix (Fin 4) (Fin 4) ℂ}
    {τ τ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hA1 : A_loc * A_inv = 1) (hA2 : A_inv * A_loc = 1)
    (hB1 : B_loc * B_inv = 1) (hB2 : B_inv * B_loc = 1)
    (hEq : localCongruence A_loc B_loc τ = τ₀)
    (hdesc₀ : ∀ D' : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ,
      IsJointlyIrreducibleCoupling D' →
      ∃ σ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ₀ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D' σ₀) ∧ IsPPT (τ₀ - σ₀)) :
    ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ) := by
  let D₁ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun j => ∑ i : Fin 2, star (A_inv i j) • D i
  have hD₁ : IsJointlyIrreducibleCoupling D₁ :=
    isJointlyIrreducibleCoupling_localCongruence_left hD hA2
  let D₂ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun i => B_invᴴ * D₁ i * B_locᴴ
  have hD₂ : IsJointlyIrreducibleCoupling D₂ :=
    isJointlyIrreducibleCoupling_localCongruence_right hD₁ hB2 hB1
  obtain ⟨σ₀, hσ₀_ne, hσ₀_cone, hsub₀_ppt⟩ := hdesc₀ D₂ hD₂
  let σ := localCongruence A_inv B_inv σ₀
  have hK_ab : kroneckerMap A_loc B_loc * kroneckerMap A_inv B_inv = 1 := by
    rw [kroneckerMap_mul, hA1, hB1, kroneckerMap_one]
  have hK_ba : kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc = 1 := by
    rw [kroneckerMap_mul, hA2, hB2, kroneckerMap_one]
  have hinv_σ : localCongruence A_loc B_loc σ = σ₀ := by
    dsimp [σ, localCongruence]
    calc kroneckerMap A_loc B_loc *
            (kroneckerMap A_inv B_inv * σ₀ * (kroneckerMap A_inv B_inv)ᴴ) *
            (kroneckerMap A_loc B_loc)ᴴ
        = (kroneckerMap A_loc B_loc * kroneckerMap A_inv B_inv) * σ₀ *
            (kroneckerMap A_loc B_loc * kroneckerMap A_inv B_inv)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = σ₀ := by rw [hK_ab, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hinv_τ : localCongruence A_inv B_inv τ₀ = τ := by
    rw [← hEq]
    unfold localCongruence
    calc kroneckerMap A_inv B_inv *
            (kroneckerMap A_loc B_loc * τ * (kroneckerMap A_loc B_loc)ᴴ) *
            (kroneckerMap A_inv B_inv)ᴴ
        = (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc) * τ *
            (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = τ := by rw [hK_ba, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hdecomp : ∀ M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      localCongruence A_inv B_inv M =
        localCongruence A_inv (1 : Matrix (Fin 4) (Fin 4) ℂ)
          (localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) B_inv M) := by
    intro M
    unfold localCongruence
    have hK : kroneckerMap A_inv (1 : Matrix (Fin 4) (Fin 4) ℂ) *
        kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) B_inv = kroneckerMap A_inv B_inv := by
      rw [kroneckerMap_mul, Matrix.mul_one, Matrix.one_mul]
    calc kroneckerMap A_inv B_inv * M * (kroneckerMap A_inv B_inv)ᴴ
        = (kroneckerMap A_inv 1 * kroneckerMap 1 B_inv) * M *
            (kroneckerMap A_inv 1 * kroneckerMap 1 B_inv)ᴴ := by rw [hK]
      _ = kroneckerMap A_inv 1 * (kroneckerMap 1 B_inv * M * (kroneckerMap 1 B_inv)ᴴ) *
            (kroneckerMap A_inv 1)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨σ, fun h0 => hσ₀_ne (by rw [← hinv_σ, h0]; unfold localCongruence; simp), ?_, ?_⟩
  · dsimp only [σ]
    rw [hdecomp σ₀]
    refine (inSchmidtCone_schurGraphDilate_localCongruence_left_iff D hA1 _).mpr ?_
    exact (inSchmidtCone_schurGraphDilate_localCongruence_right_iff D₁ hB2 hB1 σ₀).mpr hσ₀_cone
  · have hsub_eq : τ - σ = localCongruence A_inv B_inv (τ₀ - σ₀) := by
      rw [← hinv_τ]
      dsimp [σ, localCongruence]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub_eq]
    exact isPPT_localCongruence A_inv B_inv hsub₀_ppt

/-! ### Section 2: Exact Hankel partial-transpose shift law, `Hᴴ Q₀^{T_B} H = 0 → Q₀ = 0`, and whitened traceless witness -/

/-- Exact entrywise shift formula for the partial transpose of any `2 ⊗ 4` Hankel matrix
`hankelEmbed24 * G * hankelEmbed24ᴴ`. -/
theorem hankel_partialTransposeB_apply
    (G : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 2) (a b : Fin 4) :
    partialTransposeB (hankelEmbed24 * G * hankelEmbed24ᴴ) (i, a) (j, b) =
      G (if i = 0 then b.castSucc else b.succ) (if j = 0 then a.castSucc else a.succ) := by
  change (hankelEmbed24 * G * hankelEmbed24ᴴ) (i, b) (j, a) = _
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [hankelEmbed24, Matrix.mul_apply]

/-- No nonzero PSD matrix `Q₀` on `ℂ² ⊗ ℂ⁴` is annihilated by the Hankel partial-transpose
pullback `Q₀ ↦ hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24`. -/
theorem hankel_quad_partialTransposeB_eq_zero_imp_eq_zero
    {Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hQ₀ : Q₀.PosSemidef)
    (hzero : hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24 = 0) :
    Q₀ = 0 := by
  -- Every product vector `u ⊗ v ∈ range(hankelEmbed24)` forces `Q₀.mulVec (u ⊗ star v) = 0`.
  have hprod_ker : ∀ (y : Fin 5 → ℂ) (u : Fin 2 → ℂ) (v : Fin 4 → ℂ),
      hankelEmbed24.mulVec y = vecTensor u v →
      Q₀.mulVec (vecTensor u (star v)) = 0 := by
    intro y u v hy
    have hHy : star (hankelEmbed24.mulVec y) ⬝ᵥ
        (partialTransposeB Q₀).mulVec (hankelEmbed24.mulVec y) = 0 := by
      have h1 : star (hankelEmbed24.mulVec y) ⬝ᵥ
          (partialTransposeB Q₀).mulVec (hankelEmbed24.mulVec y) =
          star y ⬝ᵥ (hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24).mulVec y := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
      rw [h1, hzero, Matrix.zero_mulVec, dotProduct_zero]
    rw [hy] at hHy
    have htr : star (vecTensor u (star v)) ⬝ᵥ Q₀.mulVec (vecTensor u (star v)) = 0 := by
      rw [← trace_mul_pureProj Q₀ (vecTensor u (star v)),
        ← partialTransposeB_pureProj_vecTensor u v,
        trace_mul_partialTransposeB Q₀ (pureProj (vecTensor u v)),
        trace_mul_pureProj (partialTransposeB Q₀) (vecTensor u v)]
      exact hHy
    exact (posSemidef_dotProduct_mulVec_eq_zero_iff hQ₀ _).mp htr
  -- Boundary product vectors `e_{0, 0}` (`y = e_0`) and `e_{1, 3}` (`y = e_4`):
  let e00 : Fin 2 × Fin 4 → ℂ := vecTensor (![1, 0] : Fin 2 → ℂ) (star (![1, 0, 0, 0] : Fin 4 → ℂ))
  let e13 : Fin 2 × Fin 4 → ℂ := vecTensor (![0, 1] : Fin 2 → ℂ) (star (![0, 0, 0, 1] : Fin 4 → ℂ))
  have he00 : Q₀.mulVec e00 = 0 := by
    refine hprod_ker (![1, 0, 0, 0, 0] : Fin 5 → ℂ) ![1, 0] ![1, 0, 0, 0] ?_
    ext ⟨i, b⟩; fin_cases i <;> fin_cases b <;>
      simp [hankelEmbed24, Matrix.mulVec, dotProduct, vecTensor]
  have he13 : Q₀.mulVec e13 = 0 := by
    refine hprod_ker (![0, 0, 0, 0, 1] : Fin 5 → ℂ) ![0, 1] ![0, 0, 0, 1] ?_
    ext ⟨i, b⟩; fin_cases i <;> fin_cases b <;>
      simp [hankelEmbed24, Matrix.mulVec, dotProduct, vecTensor]
  -- Moment-curve family `y(z) = (1, z, z^2, z^3, z^4)` gives `w(z) = (1, z) ⊗ (1, star z, star z^2, star z^3)`:
  let wVec : ℂ → Fin 2 × Fin 4 → ℂ := fun z =>
    vecTensor (![1, z] : Fin 2 → ℂ) (star (![1, z, z ^ 2, z ^ 3] : Fin 4 → ℂ))
  have hw : ∀ z : ℂ, Q₀.mulVec (wVec z) = 0 := fun z => by
    refine hprod_ker (![1, z, z ^ 2, z ^ 3, z ^ 4] : Fin 5 → ℂ) ![1, z] ![1, z, z ^ 2, z ^ 3] ?_
    ext ⟨i, b⟩; fin_cases i <;> fin_cases b <;>
      simp [hankelEmbed24, Matrix.mulVec, dotProduct, vecTensor] <;> ring
  -- Evaluate row `p` of `Q₀` on `e00, e13, w(1), w(-1), w(I), w(-I), w(2), w(1 + I)`:
  ext p q
  have hrow : ∀ v : Fin 2 × Fin 4 → ℂ, Q₀.mulVec v = 0 →
      Q₀ p (0, 0) * v (0, 0) + Q₀ p (0, 1) * v (0, 1) + Q₀ p (0, 2) * v (0, 2) +
      Q₀ p (0, 3) * v (0, 3) + Q₀ p (1, 0) * v (1, 0) + Q₀ p (1, 1) * v (1, 1) +
      Q₀ p (1, 2) * v (1, 2) + Q₀ p (1, 3) * v (1, 3) = 0 := by
    intro v hv
    have hp := congrFun hv p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, Pi.zero_apply] at hp
    linear_combination hp
  have h00 : Q₀ p (0, 0) = 0 := by
    have h := hrow e00 he00
    simpa [e00, vecTensor] using h
  have h13 : Q₀ p (1, 3) = 0 := by
    have h := hrow e13 he13
    simpa [e13, vecTensor] using h
  have hw_eval : ∀ z : ℂ,
      Q₀ p (0, 1) * star z + Q₀ p (0, 2) * (star z) ^ 2 + Q₀ p (0, 3) * (star z) ^ 3 +
      Q₀ p (1, 0) * z + Q₀ p (1, 1) * (z * star z) + Q₀ p (1, 2) * (z * (star z) ^ 2) = 0 := by
    intro z
    have h := hrow (wVec z) (hw z)
    have hv2 : (![1, z, z ^ 2, z ^ 3] : Fin 4 → ℂ) 2 = z ^ 2 := rfl
    have hv3 : (![1, z, z ^ 2, z ^ 3] : Fin 4 → ℂ) 3 = z ^ 3 := rfl
    simp only [wVec, vecTensor, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hv2, hv3, star_one, star_pow, h00, h13] at h
    linear_combination h
  have h1 := hw_eval 1
  have hm1 := hw_eval (-1)
  have hI := hw_eval Complex.I
  have hmI := hw_eval (-Complex.I)
  have h2 := hw_eval 2
  have h1I := hw_eval (1 + Complex.I)
  simp only [star_one, star_neg, star_add, Complex.star_def,
    Complex.conj_I, map_ofNat, neg_neg, ← sub_eq_add_neg] at h1 hm1 hI hmI h2 h1I
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hev1 : Q₀ p (0, 2) + Q₀ p (1, 1) = 0 ∧
      Q₀ p (0, 1) + Q₀ p (0, 3) + Q₀ p (1, 0) + Q₀ p (1, 2) = 0 := by
    constructor
    · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * hm1
    · linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * hm1
  have hI_simp : -Q₀ p (0, 2) + Q₀ p (1, 1) +
      Complex.I * (-Q₀ p (0, 1) + Q₀ p (0, 3) + Q₀ p (1, 0) - Q₀ p (1, 2)) = 0 := by
    calc -Q₀ p (0, 2) + Q₀ p (1, 1) +
          Complex.I * (-Q₀ p (0, 1) + Q₀ p (0, 3) + Q₀ p (1, 0) - Q₀ p (1, 2))
        = (Q₀ p (0, 1) * (-Complex.I) + Q₀ p (0, 2) * (-Complex.I) ^ 2 +
            Q₀ p (0, 3) * (-Complex.I) ^ 3 + Q₀ p (1, 0) * Complex.I +
            Q₀ p (1, 1) * (Complex.I * (-Complex.I)) +
            Q₀ p (1, 2) * (Complex.I * (-Complex.I) ^ 2)) -
          (Q₀ p (0, 2) - Complex.I * Q₀ p (0, 3) - Q₀ p (1, 1) + Complex.I * Q₀ p (1, 2)) *
            (Complex.I ^ 2 + 1) := by ring
      _ = 0 := by rw [hI, hI2]; ring
  have hmI_simp : -Q₀ p (0, 2) + Q₀ p (1, 1) -
      Complex.I * (-Q₀ p (0, 1) + Q₀ p (0, 3) + Q₀ p (1, 0) - Q₀ p (1, 2)) = 0 := by
    calc -Q₀ p (0, 2) + Q₀ p (1, 1) -
          Complex.I * (-Q₀ p (0, 1) + Q₀ p (0, 3) + Q₀ p (1, 0) - Q₀ p (1, 2))
        = (Q₀ p (0, 1) * Complex.I + Q₀ p (0, 2) * Complex.I ^ 2 +
            Q₀ p (0, 3) * Complex.I ^ 3 + Q₀ p (1, 0) * (-Complex.I) +
            Q₀ p (1, 1) * ((-Complex.I) * Complex.I) +
            Q₀ p (1, 2) * ((-Complex.I) * Complex.I ^ 2)) -
          (Q₀ p (0, 2) + Complex.I * Q₀ p (0, 3) - Q₀ p (1, 1) - Complex.I * Q₀ p (1, 2)) *
            (Complex.I ^ 2 + 1) := by ring
      _ = 0 := by rw [hmI, hI2]; ring
  have h02 : Q₀ p (0, 2) = 0 := by
    linear_combination (1 / 2 : ℂ) * hev1.1 - (1 / 4 : ℂ) * hI_simp - (1 / 4 : ℂ) * hmI_simp
  have h11 : Q₀ p (1, 1) = 0 := by
    linear_combination (1 / 2 : ℂ) * hev1.1 + (1 / 4 : ℂ) * hI_simp + (1 / 4 : ℂ) * hmI_simp
  have hoddI : -Q₀ p (0, 1) + Q₀ p (0, 3) + Q₀ p (1, 0) - Q₀ p (1, 2) = 0 := by
    have hmul : Complex.I * (-Q₀ p (0, 1) + Q₀ p (0, 3) + Q₀ p (1, 0) - Q₀ p (1, 2)) = 0 := by
      linear_combination (1 / 2 : ℂ) * hI_simp - (1 / 2 : ℂ) * hmI_simp
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  have h03_10 : Q₀ p (0, 3) + Q₀ p (1, 0) = 0 := by
    linear_combination (1 / 2 : ℂ) * hev1.2 + (1 / 2 : ℂ) * hoddI
  have h01_12 : Q₀ p (0, 1) + Q₀ p (1, 2) = 0 := by
    linear_combination (1 / 2 : ℂ) * hev1.2 - (1 / 2 : ℂ) * hoddI
  have h01_eq_03 : Q₀ p (0, 1) = Q₀ p (0, 3) := by
    rw [h02, h11] at h2
    linear_combination (-1 / 6 : ℂ) * h2 + (1 / 3 : ℂ) * h03_10 + (4 / 3 : ℂ) * h01_12
  have h03_eq : Q₀ p (0, 3) = Q₀ p (0, 1) := h01_eq_03.symm
  have h10_eq : Q₀ p (1, 0) = -Q₀ p (0, 1) := by linear_combination h03_10 - h03_eq
  have h12_eq : Q₀ p (1, 2) = -Q₀ p (0, 1) := by linear_combination h01_12
  have h01 : Q₀ p (0, 1) = 0 := by
    rw [h02, h11, h03_eq, h10_eq, h12_eq] at h1I
    have h1I_red : (-4 - 2 * Complex.I) * Q₀ p (0, 1) = 0 := by
      calc (-4 - 2 * Complex.I) * Q₀ p (0, 1)
          = (Q₀ p (0, 1) * (1 - Complex.I) + 0 * (1 - Complex.I) ^ 2 +
              Q₀ p (0, 1) * (1 - Complex.I) ^ 3 + -Q₀ p (0, 1) * (1 + Complex.I) +
              0 * ((1 + Complex.I) * (1 - Complex.I)) +
              -Q₀ p (0, 1) * ((1 + Complex.I) * (1 - Complex.I) ^ 2)) +
            (-4 + 2 * Complex.I) * Q₀ p (0, 1) * (Complex.I ^ 2 + 1) := by ring
        _ = 0 := by rw [h1I, hI2]; ring
    have hcoef_ne : (-4 - 2 * Complex.I : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      norm_num at hre
    exact (mul_eq_zero.mp h1I_red).resolve_left hcoef_ne
  have h03 : Q₀ p (0, 3) = 0 := by rw [h03_eq, h01]
  have h10 : Q₀ p (1, 0) = 0 := by rw [h10_eq, h01, neg_zero]
  have h12 : Q₀ p (1, 2) = 0 := by rw [h12_eq, h01, neg_zero]
  rcases q with ⟨i, b⟩
  fin_cases i <;> fin_cases b <;> assumption

private theorem isHermitian_conj_general {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (Mᴴ * A * M).IsHermitian := by
  change (Mᴴ * A * M)ᴴ = Mᴴ * A * M
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

/-- **Whitened Hankel Witness Nonvanishing and Tracelessness Theorem**:
for any invertible `K₅` (`K₅ * K₅_inv = 1`), `τ = hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ`,
and nonzero PSD `Q₀` with `Q₀ * partialTransposeB τ = 0`, the whitened `5 × 5` matrix
`J̃ = K₅ᴴ * (hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24) * K₅` is Hermitian, nonzero,
and traceless (`J̃.trace = 0`). -/
theorem hankel_whitened_witness_ne_zero_and_trace_zero
    {K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ} (hK1 : K₅ * K₅_inv = 1)
    {Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hQ₀_psd : Q₀.PosSemidef) (hQ₀_ne : Q₀ ≠ 0)
    (hQ₀_ker : Q₀ * partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ) = 0) :
    let J := hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24
    let Jtilde := K₅ᴴ * J * K₅
    Jtilde.IsHermitian ∧ Jtilde ≠ 0 ∧ Jtilde.trace = 0 := by
  intro J Jtilde
  have hJ_herm : J.IsHermitian :=
    isHermitian_conj_general hankelEmbed24 (partialTransposeB_isHermitian hQ₀_psd.isHermitian)
  have hJt_herm : Jtilde.IsHermitian := isHermitian_conj_general K₅ hJ_herm
  refine ⟨hJt_herm, ?_, ?_⟩
  · intro hJt0
    have hJ0 : J = 0 := by
      have h1 : K₅_invᴴ * Jtilde * K₅_inv = J := by
        dsimp [Jtilde]
        calc K₅_invᴴ * (K₅ᴴ * J * K₅) * K₅_inv
            = (K₅ * K₅_inv)ᴴ * J * (K₅ * K₅_inv) := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = J := by rw [hK1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rw [← h1, hJt0, Matrix.mul_zero, Matrix.zero_mul]
    exact hQ₀_ne (hankel_quad_partialTransposeB_eq_zero_imp_eq_zero hQ₀_psd hJ0)
  · have hstep1 : Jtilde.trace = (J * (K₅ * K₅ᴴ)).trace := by
      dsimp only [Jtilde]
      rw [Matrix.trace_mul_comm (K₅ᴴ * J) K₅, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (K₅ * K₅ᴴ) J]
    have hstep2 : (J * (K₅ * K₅ᴴ)).trace =
        (partialTransposeB Q₀ * (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)).trace := by
      dsimp only [J]
      have ha1 : (hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24) * (K₅ * K₅ᴴ) =
          (hankelEmbed24ᴴ * partialTransposeB Q₀) * (hankelEmbed24 * (K₅ * K₅ᴴ)) := by
        simp only [Matrix.mul_assoc]
      rw [ha1, Matrix.trace_mul_comm (hankelEmbed24ᴴ * partialTransposeB Q₀)
        (hankelEmbed24 * (K₅ * K₅ᴴ))]
      have ha2 : (hankelEmbed24 * (K₅ * K₅ᴴ)) * (hankelEmbed24ᴴ * partialTransposeB Q₀) =
          (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ) * partialTransposeB Q₀ := by
        simp only [Matrix.mul_assoc]
      rw [ha2, Matrix.trace_mul_comm (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
        (partialTransposeB Q₀)]
    rw [hstep1, hstep2, ← trace_mul_partialTransposeB, hQ₀_ker, Matrix.trace_zero]

/-! ### Section 3: Negative eigenvalue count (`negEigCount`), bottom-`3` trace negativity, and Morse-index-`≥ 3` elimination -/

/-- Number of strictly negative eigenvalues (Morse index) of a Hermitian matrix `M`. -/
noncomputable def negEigCount {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i : α => hM.eigenvalues i < 0)).card

private theorem sum_eigenvalues_eq_trace_re {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) :
    (∑ i : α, hM.eigenvalues i) = M.trace.re := by
  have htr : M.trace = ∑ i : α, ((hM.eigenvalues i : ℝ) : ℂ) := hM.trace_eq_sum_eigenvalues
  rw [htr, Complex.re_sum]
  simp

/-- Every nonzero Hermitian matrix with `M.trace.re ≤ 0` has at least one strictly negative
eigenvalue (`1 ≤ negEigCount hM`). -/
theorem one_le_negEigCount_of_ne_zero_trace_nonpos {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (hne : M ≠ 0) (htr : M.trace.re ≤ 0) :
    1 ≤ negEigCount hM := by
  by_contra hlt
  have hcard0 : negEigCount hM = 0 := by omega
  have hall_nn : ∀ i : α, 0 ≤ hM.eigenvalues i := by
    intro i
    by_contra hneg; push Not at hneg
    have hm : i ∈ Finset.univ.filter (fun j : α => hM.eigenvalues j < 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
    have hpos : 0 < negEigCount hM := Finset.card_pos.mpr ⟨i, hm⟩
    omega
  have hsum_le : (∑ i : α, hM.eigenvalues i) ≤ 0 := by
    rw [sum_eigenvalues_eq_trace_re hM]; exact htr
  have hsum0 : (∑ i : α, hM.eigenvalues i) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ => hall_nn i)
  have hall0 : ∀ i : α, hM.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hall_nn j).mp hsum0 i (Finset.mem_univ i)
  apply hne
  have hspec := hM.spectral_theorem
  have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) = (0 : Matrix α α ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hall0 i]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hspec, hdiag0]
  simp [Unitary.conjStarAlgAut_apply]

/-- **Bottom-`3` Eigenvalue Sum Negativity Theorem**:
for any nonzero Hermitian matrix `M` on `α` (`5 ≤ Fintype.card α`) with `M.trace.re = 0`, any `3`
distinct indices `i₀, i₁, i₂` whose eigenvalues bound all remaining eigenvalues from below satisfy
`λ(i₀) + λ(i₁) + λ(i₂) < 0` (and in fact `λ(i₀) + λ(i₁) + 3 * max 0 (λ(i₂)) ≤ 0`). -/
theorem sum_three_bottom_eigenvalues_neg_of_trace_zero {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α)
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (hne : M ≠ 0) (htr : M.trace.re = 0)
    {S : Finset α} (hS_card : S.card = 3)
    (hbot : ∀ i ∈ S, ∀ j ∉ S, hM.eigenvalues i ≤ hM.eigenvalues j) :
    (∑ i ∈ S, hM.eigenvalues i) < 0 := by
  have hsum_all : (∑ i ∈ S, hM.eigenvalues i) + (∑ j ∈ Finset.univ \ S, hM.eigenvalues j) = 0 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), sum_eigenvalues_eq_trace_re hM, htr]
  have hcomp_card : 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card]
    omega
  -- Either all eigenvalues on `S` are `≤ 0` (and at least one `< 0`), or the maximum on `S` is `> 0`.
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ := S.exists_max_image hM.eigenvalues hS_nonempty
  by_cases hpos : 0 < hM.eigenvalues i_max
  · have hcomp_ge : ((Finset.univ \ S).card : ℝ) * hM.eigenvalues i_max ≤
        ∑ j ∈ Finset.univ \ S, hM.eigenvalues j := by
      calc ((Finset.univ \ S).card : ℝ) * hM.eigenvalues i_max
          = ∑ _j ∈ Finset.univ \ S, hM.eigenvalues i_max := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ \ S, hM.eigenvalues j :=
          Finset.sum_le_sum (fun j hj =>
            hbot i_max hi_max_mem j (Finset.mem_sdiff.mp hj).2)
    have h2 : 2 * hM.eigenvalues i_max ≤ ((Finset.univ \ S).card : ℝ) * hM.eigenvalues i_max := by
      have hc2 : (2 : ℝ) ≤ ((Finset.univ \ S).card : ℝ) := by exact_mod_cast hcomp_card
      exact mul_le_mul_of_nonneg_right hc2 (le_of_lt hpos)
    linarith
  · push Not at hpos
    have hall_S_np : ∀ i ∈ S, hM.eigenvalues i ≤ 0 := fun i hi => (hi_max_ge i hi).trans hpos
    have h1_le := one_le_negEigCount_of_ne_zero_trace_nonpos hM hne (le_of_eq htr)
    obtain ⟨k, hk_filt⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1_le)
    have hk_neg : hM.eigenvalues k < 0 := (Finset.mem_filter.mp hk_filt).2
    by_cases hkS : k ∈ S
    · have hsub : (∑ i ∈ S.erase k, hM.eigenvalues i) ≤ 0 :=
        Finset.sum_nonpos fun i hi => hall_S_np i (Finset.mem_of_mem_erase hi)
      rw [← Finset.add_sum_erase S hM.eigenvalues hkS]
      linarith
    · obtain ⟨i₀, hi₀S⟩ := hS_nonempty
      have hi₀_neg : hM.eigenvalues i₀ < 0 := lt_of_le_of_lt (hbot i₀ hi₀S k hkS) hk_neg
      have hsub : (∑ i ∈ S.erase i₀, hM.eigenvalues i) ≤ 0 :=
        Finset.sum_nonpos fun i hi => hall_S_np i (Finset.mem_of_mem_erase hi)
      rw [← Finset.add_sum_erase S hM.eigenvalues hi₀S]
      linarith

/-- **Universal Morse-Index-`≥ 3` Elimination via Factor Pullback**:
for any `τ = F * Fᴴ` (`F : (Fin 2 × Fin 4) × Fin r`) with left inverse `L * F = 1`
(or any `τ` and vectors `φ_k = τ.mulVec v_k`), if the pulled-back Hermitian form
`J_F = Fᴴ * partialTransposeB Q₀ * F` has `3 ≤ negEigCount hJF`, then there exists `w : Fin r → ℂ`
such that `y = F.mulVec w` satisfies `HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec y)` and
`Re ⟨y, (partialTransposeB Q₀) y⟩ < 0`. -/
theorem exists_factor_sr_le_two_neg_of_three_le_negEigCount {r : ℕ}
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ)
    (Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (hJF : (Fᴴ * partialTransposeB Q₀ * F).IsHermitian)
    (h3 : 3 ≤ negEigCount hJF) :
    ∃ w : Fin r → ℂ,
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F.mulVec w)) ∧
      (star (F.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F.mulVec w)).re < 0 := by
  classical
  let JF := Fᴴ * partialTransposeB Q₀ * F
  let U : Matrix (Fin r) (Fin r) ℂ := (hJF.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  let ev : Fin r → ℝ := hJF.eigenvalues
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hJF.eigenvectorUnitary.2
  have hspec : JF = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    have h := hJF.spectral_theorem
    simpa [JF, U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let S_neg : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => ev i < 0)
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h3
  have hcard_coe : Fintype.card T = 3 := by rw [Fintype.card_coe]; exact hT_card
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq hcard_coe).symm
  let uVec : Fin 3 → Fin r → ℂ := fun k => U.mulVec (Pi.single (eT k).1 1)
  obtain ⟨c, hc_ne, hsr⟩ :=
    exists_nonzero_schurGraph_sr_le_two_on_threeDim_subspace D (fun k => F.mulVec (uVec k))
  let w : Fin r → ℂ := ∑ k : Fin 3, c k • uVec k
  have hFw : F.mulVec w = ∑ k : Fin 3, c k • F.mulVec (uVec k) := by
    dsimp [w]; simp [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_smul]
  refine ⟨w, by rwa [hFw], ?_⟩
  -- Compute `(star (F.mulVec w) ⬝ᵥ Q₀^{T_B} (F.mulVec w)).re = ∑ k : Fin 3, ev (eT k) * normSq (c k) < 0`!
  have hquad_F : star (F.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F.mulVec w) =
      star w ⬝ᵥ JF.mulVec w := by
    dsimp only [JF]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  let d : Fin r → ℂ := ∑ k : Fin 3, c k • (Pi.single (eT k).1 (1 : ℂ) : Fin r → ℂ)
  have hw_eq : w = U.mulVec d := by
    dsimp [w, d, uVec]
    simp [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hUhw : Uᴴ.mulVec w = d := by
    rw [hw_eq, Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec]
  have hd_apply : ∀ i : Fin r, d i = ∑ k : Fin 3, if (eT k).1 = i then c k else 0 := by
    intro i
    dsimp [d]
    simp [Finset.sum_apply, Pi.single_apply, eq_comm]
  have hquad_diag : (star w ⬝ᵥ JF.mulVec w).re =
      ∑ k : Fin 3, ev (eT k).1 * Complex.normSq (c k) := by
    have h1 : star w ⬝ᵥ JF.mulVec w =
        star (Uᴴ.mulVec w) ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ ev)).mulVec (Uᴴ.mulVec w) := by
      symm
      rw [hspec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hUhw]
    have h2 : (star d ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ ev)).mulVec d).re =
        ∑ i : Fin r, ev i * Complex.normSq (d i) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : star (d i) * ((ev i : ℂ) * d i) = (ev i : ℂ) * ((Complex.normSq (d i) : ℝ) : ℂ) := by
        rw [Complex.star_def, ← mul_assoc, mul_comm ((starRingEnd ℂ) (d i)) (ev i : ℂ),
          mul_assoc, mul_comm ((starRingEnd ℂ) (d i)) (d i), Complex.mul_conj]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h2]
    -- Restrict the sum over `i : Fin r` to the injective image of `eT : Fin 3 ≃ T`:
    have hsupp : ∀ i : Fin r, i ∉ T → d i = 0 := by
      intro i hi
      rw [hd_apply i]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : (eT k).1 = i
      · exact absurd (h ▸ (eT k).2) hi
      · simp [h]
    rw [← Finset.sum_subset (Finset.subset_univ T) (by
      intro i _ hiT; simp [hsupp i hiT])]
    rw [← Finset.sum_coe_sort T (fun x : Fin r => ev x * Complex.normSq (d x)),
      ← Equiv.sum_comp eT (fun x : T => ev x.1 * Complex.normSq (d x.1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdk : d (eT k).1 = c k := by
      rw [hd_apply, Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        have hne_val : (eT l).1 ≠ (eT k).1 := fun h => hl (eT.injective (Subtype.ext h))
        simp [hne_val]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hdk]
  rw [hquad_F, hquad_diag]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, c k₀ ≠ 0 := by
    by_contra hno; push Not at hno
    exact hc_ne (funext hno)
  have hev_neg : ∀ k : Fin 3, ev (eT k).1 < 0 := fun k =>
    (Finset.mem_filter.mp (hT_sub (eT k).2)).2
  have hterm_np : ∀ k : Fin 3, ev (eT k).1 * Complex.normSq (c k) ≤ 0 := fun k =>
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hev_neg k)) (Complex.normSq_nonneg _)
  have hterm_neg : ev (eT k₀).1 * Complex.normSq (c k₀) < 0 :=
    mul_neg_of_neg_of_pos (hev_neg k₀) (Complex.normSq_pos.mpr hk₀)
  have hrest : (∑ k ∈ Finset.univ.erase k₀, ev (eT k).1 * Complex.normSq (c k)) ≤ 0 :=
    Finset.sum_nonpos fun k _ => hterm_np k
  rw [← Finset.add_sum_erase Finset.univ (fun k => ev (eT k).1 * Complex.normSq (c k))
    (Finset.mem_univ k₀)]
  linarith

/-! ### Section 4: Parameter-free `3`-D Co-Hankel kernel `ker(hankelEmbed24ᴴ)`, rank-`1` `3`-D nonpositive intersection, and unified Low-Morse Master Reduction -/

/-- The `3` canonical basis vectors `e_{0, k+1} - e_{1, k}` (`k ∈ Fin 3`) spanning `ker(hankelEmbed24ᴴ)`. -/
def coHankelKerVec (k : Fin 3) : Fin 2 × Fin 4 → ℂ :=
  fun p =>
    if p.1 = 0 ∧ p.2 = k.succ then 1
    else if p.1 = 1 ∧ p.2 = k.castSucc then -1
    else 0

/-- Exact `3`-dimensional basis expansion of `ker(hankelEmbed24ᴴ)`:
`hankelEmbed24ᴴ.mulVec ψ = 0` iff `ψ = ∑ k : Fin 3, ψ (0, k.succ) • coHankelKerVec k`. -/
theorem hankelEmbed24_conjTranspose_mulVec_eq_zero_iff (ψ : Fin 2 × Fin 4 → ℂ) :
    hankelEmbed24ᴴ.mulVec ψ = 0 ↔
      ψ = ∑ k : Fin 3, ψ (0, k.succ) • coHankelKerVec k := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp only [hankelEmbed24, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Pi.zero_apply] at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    ext ⟨i, b⟩
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, coHankelKerVec]
    fin_cases i <;> fin_cases b
    · simp; linear_combination h0
    · simp
    · simp
    · simp
    · simp; linear_combination h1
    · simp; linear_combination h2
    · simp; linear_combination h3
    · simp; linear_combination h4
  · intro hψ
    rw [hψ]
    ext m
    fin_cases m <;>
      simp [hankelEmbed24, coHankelKerVec, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three]

/-- Parameter-free Co-Hankel partial-transpose kernel characterization:
for any invertible `K₅` (`K₅_inv * K₅ = 1`) and
`τ = partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)`,
`Q₀ * partialTransposeB τ = 0 ↔ Q₀ * hankelEmbed24 = 0`. -/
theorem coHankel_ker_pt_iff_mul_hankelEmbed24_eq_zero
    {K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ} (hK1 : K₅ * K₅_inv = 1) (hK2 : K₅_inv * K₅ = 1)
    (Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    Q₀ * partialTransposeB (partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)) = 0 ↔
      Q₀ * hankelEmbed24 = 0 := by
  rw [partialTransposeB_partialTransposeB]
  constructor
  · intro h
    have hL : hankelEmbed24ᴴ * hankelLeftInv24ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hankelLeftInv24_mul_hankelEmbed24, Matrix.conjTranspose_one]
    have hK_h : K₅ᴴ * K₅_invᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hK2, Matrix.conjTranspose_one]
    have ha : (Q₀ * (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)) *
        (hankelLeftInv24ᴴ * K₅_invᴴ * K₅_inv) = Q₀ * hankelEmbed24 := by
      calc (Q₀ * (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)) *
              (hankelLeftInv24ᴴ * K₅_invᴴ * K₅_inv)
          = Q₀ * hankelEmbed24 * K₅ * K₅ᴴ * (hankelEmbed24ᴴ * hankelLeftInv24ᴴ) *
              K₅_invᴴ * K₅_inv := by simp only [Matrix.mul_assoc]
        _ = Q₀ * hankelEmbed24 * K₅ * (K₅ᴴ * K₅_invᴴ) * K₅_inv := by
            rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q₀ * hankelEmbed24 * (K₅ * K₅_inv) := by
            rw [hK_h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q₀ * hankelEmbed24 := by rw [hK1, Matrix.mul_one]
    rw [← ha, h, Matrix.zero_mul]
  · intro h
    calc Q₀ * (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
        = (Q₀ * hankelEmbed24) * ((K₅ * K₅ᴴ) * hankelEmbed24ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.zero_mul]

/-- **Rank-`1` Witness `6 - 3 = 3` Nonpositive `SR ≤ 2` Intersection Theorem**:
for any `6 × 8` left-invertible factor `F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ` (`L₆ * F₆ = 1`),
any Bob coupling `D : Fin 2 → M_4(ℂ)`, and *any* vector `ψ : Fin 2 × Fin 4 → ℂ`, there exists a
nonzero `w : Fin 6 → ℂ` (`F₆.mulVec w ≠ 0`) such that
`HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₆.mulVec w))` and
`(star (F₆.mulVec w) ⬝ᵥ (partialTransposeB (pureProj ψ)).mulVec (F₆.mulVec w)).re ≤ 0`
(strictly `< 0` whenever `∑ b, ψ (0, b) * (F₆.mulVec w) (1, b) ≠ 0`). -/
theorem rankOne_witness_exists_nonzero_sr_le_two_nonpos_of_rank_six
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ}
    {L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ} (hLF : L₆ * F₆ = 1)
    (ψ : Fin 2 × Fin 4 → ℂ) :
    ∃ w : Fin 6 → ℂ,
      w ≠ 0 ∧ F₆.mulVec w ≠ 0 ∧
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₆.mulVec w)) ∧
      (star (F₆.mulVec w) ⬝ᵥ (partialTransposeB (pureProj ψ)).mulVec (F₆.mulVec w)).re =
        -2 * Complex.normSq (∑ b : Fin 4, ψ (0, b) * (F₆.mulVec w) (1, b)) := by
  classical
  -- Map `w : Fin 6 → ℂ` to the `3` positive-square linear functionals of `rankOne_partialTransposeB_quadForm_sos`:
  let posMap : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun w =>
        let φ := F₆.mulVec w
        ![∑ b : Fin 4, ψ (0, b) * φ (0, b),
          ∑ b : Fin 4, ψ (1, b) * φ (1, b),
          (∑ b : Fin 4, ψ (0, b) * φ (1, b)) + (∑ b : Fin 4, ψ (1, b) * φ (0, b))]
      map_add' := fun w₁ w₂ => by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w => by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec_smul, Fin.sum_univ_four] <;>
          ring }
  have hrn := LinearMap.finrank_range_add_finrank_ker posMap
  have hdom : Module.finrank ℂ (Fin 6 → ℂ) = 6 := by simp
  have hcod : Module.finrank ℂ (LinearMap.range posMap) ≤ 3 := by
    calc Module.finrank ℂ (LinearMap.range posMap)
        ≤ Module.finrank ℂ (Fin 3 → ℂ) := Submodule.finrank_le _
      _ = 3 := by simp
  have hker_ge3 : 3 ≤ Module.finrank ℂ (LinearMap.ker posMap) := by omega
  let B_ker := Module.finBasis ℂ (LinearMap.ker posMap)
  let idxEmb : Fin 3 ↪ Fin (Module.finrank ℂ (LinearMap.ker posMap)) :=
    ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hker_ge3⟩,
     fun k₁ k₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let uVec : Fin 3 → Fin 6 → ℂ := fun k => (B_ker (idxEmb k) : Fin 6 → ℂ)
  obtain ⟨c, hc_ne, hsr⟩ :=
    exists_nonzero_schurGraph_sr_le_two_on_threeDim_subspace D (fun k => F₆.mulVec (uVec k))
  let w : Fin 6 → ℂ := ∑ k : Fin 3, c k • uVec k
  have hFw : F₆.mulVec w = ∑ k : Fin 3, c k • F₆.mulVec (uVec k) := by
    dsimp [w]; simp [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hind : LinearIndependent ℂ (fun k : Fin 3 => B_ker (idxEmb k)) :=
      B_ker.linearIndependent.comp idxEmb idxEmb.injective
    have hsub0 : (∑ k : Fin 3, c k • B_ker (idxEmb k)) = 0 := Subtype.ext (by
      simpa [w, uVec, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hw0)
    exact hc_ne (funext fun k => linearIndependent_iff'.mp hind Finset.univ c hsub0 k (Finset.mem_univ k))
  have hFw_ne : F₆.mulVec w ≠ 0 := by
    intro h0
    have h1 : (L₆ * F₆).mulVec w = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [hLF, Matrix.one_mulVec] at h1
    exact hw_ne h1
  have hw_ker : w ∈ LinearMap.ker posMap :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (c k) (B_ker _).2
  have hp0 : (∑ b : Fin 4, ψ (0, b) * (F₆.mulVec w) (0, b)) = 0 := congrFun hw_ker 0
  have hp1 : (∑ b : Fin 4, ψ (1, b) * (F₆.mulVec w) (1, b)) = 0 := congrFun hw_ker 1
  have hp2 : (∑ b : Fin 4, ψ (0, b) * (F₆.mulVec w) (1, b)) +
      (∑ b : Fin 4, ψ (1, b) * (F₆.mulVec w) (0, b)) = 0 := congrFun hw_ker 2
  refine ⟨w, hw_ne, hFw_ne, by rwa [hFw], ?_⟩
  rw [rankOne_partialTransposeB_quadForm_sos, hp0, hp1, hp2, Complex.normSq_zero]
  have hsub_eq : (∑ b : Fin 4, ψ (0, b) * (F₆.mulVec w) (1, b)) -
      (∑ b : Fin 4, ψ (1, b) * (F₆.mulVec w) (0, b)) =
      2 * (∑ b : Fin 4, ψ (0, b) * (F₆.mulVec w) (1, b)) := by
    linear_combination -hp2
  rw [hsub_eq, Complex.normSq_mul]
  have hns2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [hns2]
  ring

private theorem exists_fullRank_cholesky_factor_six_of_strict_rank_six
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot5 : ¬ HasOperatorRankAtMost 5 τ) (hr6 : HasOperatorRankAtMost 6 τ) :
    ∃ (F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ) (L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ),
      F₆ * F₆ᴴ = τ ∧ L₆ * F₆ = 1 ∧ τ * L₆ᴴ = F₆ := by
  classical
  have hle6 : posEigCount hPPT.1.isHermitian ≤ 6 :=
    posEigCount_le_of_hasOperatorRankAtMost hPPT.1 hr6
  have hgt5 : 5 < posEigCount hPPT.1.isHermitian := by
    by_contra hle5
    exact hnot5 (hasOperatorRankAtMost_of_posEigCount_le hPPT.1 (by omega))
  have heq6 : posEigCount hPPT.1.isHermitian = 6 := by omega
  let U_τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    (hPPT.1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let e_τ : Fin 2 × Fin 4 → ℝ := hPPT.1.isHermitian.eigenvalues
  have he_nn : ∀ p, 0 ≤ e_τ p := hPPT.1.eigenvalues_nonneg
  have hUhU : U_τᴴ * U_τ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hPPT.1.isHermitian.eigenvectorUnitary.2
  have hspec : τ = U_τ * Matrix.diagonal (RCLike.ofReal ∘ e_τ) * U_τᴴ := by
    have h := hPPT.1.isHermitian.spectral_theorem
    simpa [U_τ, e_τ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let S_τ : Finset (Fin 2 × Fin 4) := Finset.univ.filter fun p => 0 < e_τ p
  have hcard : Fintype.card S_τ = 6 := by rw [Fintype.card_coe]; exact heq6
  let eS : Fin 6 ≃ S_τ := (Fintype.equivFinOfCardEq hcard).symm
  let F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ :=
    fun p a => ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * U_τ p (eS a).1
  let L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ :=
    fun a p => (((Real.sqrt (e_τ (eS a).1))⁻¹ : ℝ) : ℂ) * star (U_τ p (eS a).1)
  have hFF : F₆ * F₆ᴴ = τ := by
    ext p q
    rw [Matrix.mul_apply]
    have hsum1 : (∑ a : Fin 6, F₆ p a * (F₆ᴴ) a q) =
        ∑ x : S_τ, ((e_τ x.1 : ℝ) : ℂ) * U_τ p x.1 * star (U_τ q x.1) := by
      rw [← Equiv.sum_comp eS (fun x : S_τ => ((e_τ x.1 : ℝ) : ℂ) * U_τ p x.1 * star (U_τ q x.1))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_apply, star_mul']
      have hst : star ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) = ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      have hsq : ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) =
          ((e_τ (eS a).1 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (he_nn _)]
      calc ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * U_τ p (eS a).1 *
              (((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * star (U_τ q (eS a).1))
          = (((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ)) *
              U_τ p (eS a).1 * star (U_τ q (eS a).1) := by ring
        _ = ((e_τ (eS a).1 : ℝ) : ℂ) * U_τ p (eS a).1 * star (U_τ q (eS a).1) := by rw [hsq]
    rw [hsum1, Finset.sum_coe_sort S_τ (fun y => ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y))]
    have hsum_all : (∑ y ∈ S_τ, ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y)) =
        ∑ y : Fin 2 × Fin 4, ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y) := by
      refine Finset.sum_subset (Finset.subset_univ S_τ) fun y _ hy_not => ?_
      have hey0 : e_τ y = 0 :=
        le_antisymm (not_lt.mp fun h => hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
          (he_nn y)
      simp [hey0]
    rw [hsum_all]
    conv_rhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun y _ => congr_arg (· * star (U_τ q y)) (mul_comm _ _)
  have hLF : L₆ * F₆ = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    have hsum : (∑ p : Fin 2 × Fin 4, L₆ a p * F₆ p b) =
        (((Real.sqrt (e_τ (eS a).1))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (e_τ (eS b).1) : ℝ) : ℂ) *
          (U_τᴴ * U_τ) (eS a).1 (eS b).1 := by
      simp only [L₆, F₆, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum, hUhU, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < e_τ (eS a).1 := (Finset.mem_filter.mp (eS a).2).2
      have hne : (Real.sqrt (e_τ (eS a).1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      simp [inv_mul_cancel₀ hne]
    · have hne_idx : (eS a).1 ≠ (eS b).1 := fun h => hab (eS.injective (Subtype.ext h))
      simp [hab, hne_idx]
  refine ⟨F₆, L₆, hFF, hLF, ?_⟩
  calc τ * L₆ᴴ = (F₆ * F₆ᴴ) * L₆ᴴ := by rw [← hFF]
    _ = F₆ * (F₆ᴴ * L₆ᴴ) := by rw [Matrix.mul_assoc]
    _ = F₆ * (L₆ * F₆)ᴴ := by rw [← Matrix.conjTranspose_mul]
    _ = F₆ := by rw [hLF, Matrix.conjTranspose_one, Matrix.mul_one]

/-- **Unified Irreducible Low-Morse (`negEigCount ≤ 2`) Hankel & Strict-`(6, 5)` Co-Hankel Master
Reduction of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
eliminating all higher biranks `k² + l² ≥ 66` via single-step extremal descent, all reducible Bob
couplings via `16`-word Burnside density, all rank-`≤ 5` Co-Hankel states via the Hankel branch,
and all Morse-index-`≥ 3` (`3 ≤ negEigCount`) kernel-PT witnesses via `3 × 4` projective
intersection, Yang–Leung–Tang Question 3.9 reduces unconditionally to witness negativity solely for
**Morse-index-`{1, 2}`** (`negEigCount ≤ 2`) traceless whitened witnesses on **jointly irreducible**
couplings `D`:
1. **Irreducible Low-Morse Hankel (`(5, 5)` and `(5, 6)`)**:
   `J̃₅ = (hankelEmbed24 * K₅)ᴴ * partialTransposeB Q₀ * (hankelEmbed24 * K₅)` satisfies
   `J̃₅ ≠ 0`, `J̃₅.trace = 0`, `1 ≤ negEigCount hJ₅`, and `negEigCount hJ₅ ≤ 2`.
2. **Irreducible Low-Morse Strict-`(6, 5)` Co-Hankel (`rank(τ) = 6`, `Q₀ * hankelEmbed24 = 0`)**:
   `J̃₆ = F₆ᴴ * partialTransposeB Q₀ * F₆` satisfies `J̃₆.trace = 0` and `negEigCount hJ₆ ≤ 2`. -/
theorem qutritQuquartQuestion39_of_irreducible_lowMorse_hankel_and_strictCoHankel_witness
    (hhankel_low : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let F₅ := hankelEmbed24 * K₅
        let τ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
        IsPPT τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
        ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
          ∀ hJ₅ : (F₅ᴴ * partialTransposeB Q₀ * F₅).IsHermitian,
            (F₅ᴴ * partialTransposeB Q₀ * F₅) ≠ 0 →
            (F₅ᴴ * partialTransposeB Q₀ * F₅).trace = 0 →
            1 ≤ negEigCount hJ₅ → negEigCount hJ₅ ≤ 2 →
            ∃ w : Fin 5 → ℂ,
              HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₅.mulVec w)) ∧
              (star (F₅.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₅.mulVec w)).re < 0)
    (hcoHankel_low : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
        IsPPT τ → ¬ HasOperatorRankAtMost 5 τ → HasOperatorRankAtMost 6 τ →
        ∀ (F₆ : Matrix (Fin 2 × Fin 4) (Fin 6) ℂ) (L₆ : Matrix (Fin 6) (Fin 2 × Fin 4) ℂ),
          F₆ * F₆ᴴ = τ → L₆ * F₆ = 1 → τ * L₆ᴴ = F₆ →
          ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
            Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * hankelEmbed24 = 0 →
            ∀ hJ₆ : (F₆ᴴ * partialTransposeB Q₀ * F₆).IsHermitian,
              (F₆ᴴ * partialTransposeB Q₀ * F₆).trace = 0 →
              negEigCount hJ₆ ≤ 2 →
              ∃ w : Fin 6 → ℂ,
                HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₆.mulVec w)) ∧
                (star (F₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₆.mulVec w)).re < 0) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  -- Step 1: Single-step PPT descent holds on every canonical Hankel PPT state for irreducible `D`:
  have hhankel_desc : ∀ (D' : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D' →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ₀ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
        IsPPT τ₀ → ¬ HasOperatorRankAtMost 4 τ₀ → HasOperatorRankAtMost 6 (partialTransposeB τ₀) →
        ∃ σ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          σ₀ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D' σ₀) ∧ IsPPT (τ₀ - σ₀) := by
    intro D' hD' K₅ K₅_inv hK1 hK2 τ₀ hP₀ hr4₀ hpt6₀
    refine exists_ppt_descent_of_forall_ker_pt_witness_neg D' hP₀ hr4₀ ?_
    intro Q₀ hQ₀_psd hQ₀_ne hQ₀_ker
    let F₅ : Matrix (Fin 2 × Fin 4) (Fin 5) ℂ := hankelEmbed24 * K₅
    let L₅ : Matrix (Fin 5) (Fin 2 × Fin 4) ℂ := K₅_inv * hankelLeftInv24
    have hLF₅ : L₅ * F₅ = 1 := by
      dsimp [L₅, F₅]
      calc (K₅_inv * hankelLeftInv24) * (hankelEmbed24 * K₅)
          = K₅_inv * (hankelLeftInv24 * hankelEmbed24) * K₅ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hankelLeftInv24_mul_hankelEmbed24, Matrix.mul_one, hK2]
    have hτL₅ : τ₀ * L₅ᴴ = F₅ := by
      have hFF₅ : F₅ * F₅ᴴ = τ₀ := by
        dsimp [F₅, τ₀]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      calc τ₀ * L₅ᴴ = (F₅ * F₅ᴴ) * L₅ᴴ := by rw [← hFF₅]
        _ = F₅ * (F₅ᴴ * L₅ᴴ) := by rw [Matrix.mul_assoc]
        _ = F₅ * (L₅ * F₅)ᴴ := by rw [← Matrix.conjTranspose_mul]
        _ = F₅ := by rw [hLF₅, Matrix.conjTranspose_one, Matrix.mul_one]
    have hJt_eq : F₅ᴴ * partialTransposeB Q₀ * F₅ =
        K₅ᴴ * (hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24) * K₅ := by
      dsimp [F₅]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    obtain ⟨hJt_h0, hJt_ne0, hJt_tr0⟩ :=
      hankel_whitened_witness_ne_zero_and_trace_zero hK1 hQ₀_psd hQ₀_ne hQ₀_ker
    have hJ₅ : (F₅ᴴ * partialTransposeB Q₀ * F₅).IsHermitian := by rwa [hJt_eq]
    have hJ₅_ne : F₅ᴴ * partialTransposeB Q₀ * F₅ ≠ 0 := by rwa [hJt_eq]
    have hJ₅_tr : (F₅ᴴ * partialTransposeB Q₀ * F₅).trace = 0 := by rwa [hJt_eq]
    have h1_le : 1 ≤ negEigCount hJ₅ :=
      one_le_negEigCount_of_ne_zero_trace_nonpos hJ₅ hJ₅_ne
        (by rw [hJ₅_tr, Complex.zero_re])
    have hex_w : ∃ w : Fin 5 → ℂ,
        HasSchmidtRankAtMost 2 ((schurGraphMatrix D').mulVec (F₅.mulVec w)) ∧
        (star (F₅.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₅.mulVec w)).re < 0 := by
      by_cases h3 : 3 ≤ negEigCount hJ₅
      · exact exists_factor_sr_le_two_neg_of_three_le_negEigCount D' F₅ Q₀ hJ₅ h3
      · exact hhankel_low D' hD' K₅ K₅_inv hK1 hK2 hP₀ hpt6₀ Q₀ hQ₀_psd hQ₀_ne hQ₀_ker
          hJ₅ hJ₅_ne hJ₅_tr h1_le (by omega)
    obtain ⟨w, hsr_w, hneg_w⟩ := hex_w
    have hτw₅ : τ₀.mulVec (L₅ᴴ.mulVec w) = F₅.mulVec w := by
      rw [Matrix.mulVec_mulVec, hτL₅]
    refine ⟨L₅ᴴ.mulVec w, ?_, ?_⟩
    · rwa [hτw₅]
    · rwa [hτw₅]
  -- Step 2: Single-step PPT descent holds on every strict-`(6, 5)` Co-Hankel PPT state for irreducible `D`:
  have hcoHankel_desc : ∀ (D' : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D' →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ₀ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
        IsPPT τ₀ → ¬ HasOperatorRankAtMost 4 τ₀ →
        ¬ HasOperatorRankAtMost 5 τ₀ → HasOperatorRankAtMost 6 τ₀ →
        ∃ σ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          σ₀ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D' σ₀) ∧ IsPPT (τ₀ - σ₀) := by
    intro D' hD' K₅ K₅_inv hK1 hK2 τ₀ hP₀ hr4₀ hr5₀ hr6₀
    obtain ⟨F₆, L₆, hFF₆, hLF₆, hτL₆⟩ :=
      exists_fullRank_cholesky_factor_six_of_strict_rank_six hP₀ hr5₀ hr6₀
    refine exists_ppt_descent_of_forall_ker_pt_witness_neg D' hP₀ hr4₀ ?_
    intro Q₀ hQ₀_psd hQ₀_ne hQ₀_ker
    have hQH : Q₀ * hankelEmbed24 = 0 :=
      (coHankel_ker_pt_iff_mul_hankelEmbed24_eq_zero hK1 hK2 Q₀).mp hQ₀_ker
    have hJ₆ : (F₆ᴴ * partialTransposeB Q₀ * F₆).IsHermitian :=
      isHermitian_conj_general F₆ (partialTransposeB_isHermitian hQ₀_psd.isHermitian)
    have hJ₆_tr : (F₆ᴴ * partialTransposeB Q₀ * F₆).trace = 0 := by
      calc (F₆ᴴ * partialTransposeB Q₀ * F₆).trace
          = ((F₆ᴴ * partialTransposeB Q₀) * F₆).trace := rfl
        _ = (F₆ * (F₆ᴴ * partialTransposeB Q₀)).trace :=
            Matrix.trace_mul_comm (F₆ᴴ * partialTransposeB Q₀) F₆
        _ = ((F₆ * F₆ᴴ) * partialTransposeB Q₀).trace := by rw [Matrix.mul_assoc]
        _ = (partialTransposeB Q₀ * (F₆ * F₆ᴴ)).trace :=
            Matrix.trace_mul_comm (F₆ * F₆ᴴ) (partialTransposeB Q₀)
        _ = (partialTransposeB Q₀ * τ₀).trace := by rw [hFF₆]
        _ = (Q₀ * partialTransposeB τ₀).trace := trace_mul_partialTransposeB _ _
        _ = 0 := by rw [hQ₀_ker, Matrix.trace_zero]
    have hex_w : ∃ w : Fin 6 → ℂ,
        HasSchmidtRankAtMost 2 ((schurGraphMatrix D').mulVec (F₆.mulVec w)) ∧
        (star (F₆.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₆.mulVec w)).re < 0 := by
      by_cases h3 : 3 ≤ negEigCount hJ₆
      · exact exists_factor_sr_le_two_neg_of_three_le_negEigCount D' F₆ Q₀ hJ₆ h3
      · exact hcoHankel_low D' hD' K₅ K₅_inv hK1 hK2 hP₀ hr5₀ hr6₀ F₆ L₆ hFF₆ hLF₆ hτL₆
          Q₀ hQ₀_psd hQ₀_ne hQH hJ₆ hJ₆_tr (by omega)
    obtain ⟨w, hsr_w, hneg_w⟩ := hex_w
    have hτw₆ : τ₀.mulVec (L₆ᴴ.mulVec w) = F₆.mulVec w := by
      rw [Matrix.mulVec_mulVec, hτL₆]
    refine ⟨L₆ᴴ.mulVec w, ?_, ?_⟩
    · rwa [hτw₆]
    · rwa [hτw₆]
  -- Step 3: Lift extremal descent to all `τ ∈ PPT(2, 4)` for jointly irreducible `D`, then close all `D`!
  have hall_irr : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
        IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := by
    intro D hD τ₀ hPPT₀
    refine inSchmidtCone_two_schurGraphDilate_of_forall_ppt_descent D
      (exists_ppt_descent_of_extremal_biranks D ?_) hPPT₀
    intro τ hPPT hnot_sep hr4 _ hr6 hpt6 hr5_or_pt5
    by_cases hr5 : HasOperatorRankAtMost 5 τ
    · obtain ⟨A_loc, A_inv, B_loc, B_inv, K₅, K₅_inv,
        hA1, hA2, hB1, hB2, hK1, hK2, hEq⟩ :=
        exists_hankel_cholesky_of_isPPT_rank_five hPPT hnot_sep hr5
      let τ_h := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
      have hP_h : IsPPT τ_h := by dsimp only [τ_h]; rw [← hEq]; exact isPPT_localCongruence A_loc B_loc hPPT
      have hr4_h : ¬ HasOperatorRankAtMost 4 τ_h := by
        intro h4
        have hrec : τ = localCongruence A_inv B_inv τ_h := by
          dsimp only [τ_h]; rw [← hEq]; unfold localCongruence
          have hK : kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc = 1 := by
            rw [kroneckerMap_mul, hA2, hB2, kroneckerMap_one]
          calc τ = (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc) * τ *
                  (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc)ᴴ := by
                  rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        exact hr4 (by rw [hrec]; exact hasOperatorRankAtMost_localCongruence A_inv B_inv h4)
      have hpt6_h : HasOperatorRankAtMost 6 (partialTransposeB τ_h) := by
        dsimp only [τ_h]; rw [← hEq, partialTransposeB_localCongruence]
        exact hasOperatorRankAtMost_localCongruence A_loc (B_locᴴ)ᵀ hpt6
      exact exists_localCongruence_ppt_descent_transfer hD hA1 hA2 hB1 hB2 hEq
        (fun D' hD' => hhankel_desc D' hD' K₅ K₅_inv hK1 hK2 hP_h hr4_h hpt6_h)
    · have hpt5 : HasOperatorRankAtMost 5 (partialTransposeB τ) :=
        hr5_or_pt5.resolve_left hr5
      obtain ⟨A_loc, A_inv, B_loc, B_inv, K₅, K₅_inv,
        hA1, hA2, hB1, hB2, hK1, hK2, hEq⟩ :=
        exists_co_hankel_cholesky_of_isPPT_ptRank_five hPPT hnot_sep hpt5
      let τ_c := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
      have hrec : τ = localCongruence A_inv B_inv τ_c := by
        dsimp only [τ_c]; rw [← hEq]; unfold localCongruence
        have hK : kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc = 1 := by
          rw [kroneckerMap_mul, hA2, hB2, kroneckerMap_one]
        calc τ = (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc) * τ *
                (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc)ᴴ := by
                rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have hP_c : IsPPT τ_c := by dsimp only [τ_c]; rw [← hEq]; exact isPPT_localCongruence A_loc B_loc hPPT
      have hr4_c : ¬ HasOperatorRankAtMost 4 τ_c := fun h4 =>
        hr4 (by rw [hrec]; exact hasOperatorRankAtMost_localCongruence A_inv B_inv h4)
      have hr5_c : ¬ HasOperatorRankAtMost 5 τ_c := fun h5 =>
        hr5 (by rw [hrec]; exact hasOperatorRankAtMost_localCongruence A_inv B_inv h5)
      have hr6_c : HasOperatorRankAtMost 6 τ_c := by
        dsimp only [τ_c]; rw [← hEq]; exact hasOperatorRankAtMost_localCongruence A_loc B_loc hr6
      exact exists_localCongruence_ppt_descent_transfer hD hA1 hA2 hB1 hB2 hEq
        (fun D' hD' => hcoHankel_desc D' hD' K₅ K₅_inv hK1 hK2 hP_c hr4_c hr5_c hr6_c)
  have hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := fun D τ hPPT =>
    inSchmidtCone_two_schurGraphDilate_of_jointlyIrreducible
      (fun D' hD' => hall_irr D' hD' τ hPPT) D
  exact ⟨fun Φ h2 => isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) Φ h2,
         fun ρ hP => inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) ρ hP⟩

end TruthMines.QuquartPPTSchmidtNumber
