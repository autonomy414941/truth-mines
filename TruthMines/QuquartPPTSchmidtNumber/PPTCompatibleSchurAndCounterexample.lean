import TruthMines.QuquartPPTSchmidtNumber.AlicePullbackConeAndCommonKernel
import TruthMines.QuquartPPTSchmidtNumber.FixedRangeDescentAndHyperplaneCurve

/-!
# PPT-Compatible `3 ⊗ 4 → 2 ⊗ 4` Schur-Graph Reduction, Bob-PT Kernel Syzygy, and Refutation of the Unrestricted `2 ⊗ 4` Schur-Graph Conjecture

Establishes two load-bearing structural theorems for **Yang–Leung–Tang (2016) Question 3.9**
(`3 ⊗ 4` PPT Schmidt number):

1. **Exact `3 ⊗ 4 → 2 ⊗ 4` PPT-Compatible Schur-Graph Reduction & Bob-PT Kernel Syzygy**:
   * Every `3 ⊗ 4` `IsPPT` operator `ρ` decomposes in `2 + 1` Alice block form as
     `ρ = schurGraphDilate D τ + aliceLastCorner34 Δ` where `IsPPT τ`, `Δ.PosSemidef` (whose
     corner embedding lies unconditionally in `InSchmidtCone 2`), and the coupling
     `D : Fin 2 → M_4(ℂ)` satisfies `IsPPTCompatSchurCoupling D τ`.
   * Consequently (`inSchmidtCone_two_fin3_fin4_of_forall_isPPTCompat_twoByFour_schurGraphDilate`),
     settling Yang–Leung–Tang Question 3.9 requires `InSchmidtCone 2 (schurGraphDilate D τ)` **only**
     on pairs `(D, τ)` satisfying `IsPPTCompatSchurCoupling D τ`.
   * Whenever `τ = F * G * Fᴴ` (`G` Hermitian) and `IsPPTCompatSchurCoupling D τ`, every
     Bob-partial-transpose kernel vector `k ∈ ker(τ^{T_B})` imposes the exact linear syzygy
     `(factorBlock F 0).mulVec ((G * Mᴴ).mulVec p) + (factorBlock F 1).mulVec ((G * Mᴴ).mulVec q) = 0`
     on `M = factorCouplingMatrix D F` (`p = star (k_0)`, `q = star (k_1)`), cutting `M` on
     birank-`(5, 5)` Hankel states from `20` down to `8` complex dimensions.

2. **Machine-Checked Counterexample Refuting Unrestricted `2 ⊗ 4` Schur-Graph Dilation `(𝒮₈)`**:
   * Constructs Singh's birank-`(5, 5)` `2 ⊗ 4` `IsPPT` Hankel operator `singhTwoByFourState` and
     the explicit rational `3`-term monomial coupling `monomialCounterexampleCoupling`
     (`a = 5/4`, `b = 1`, `g = 8`).
   * Proves `IsPPT singhTwoByFourState`,
     `¬ InSchmidtCone 2 (schurGraphDilate monomialCounterexampleCoupling singhTwoByFourState)`,
     `¬ IsPPTCompatSchurCoupling monomialCounterexampleCoupling singhTwoByFourState`, and
     existence of a non-decomposable operator in
     `InAliceKernelDualCone monomialCounterexampleCoupling`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: `3 ⊗ 4 → 2 ⊗ 4` PPT-compatible Schur-graph decomposition & Bob-PT kernel syzygy -/

/-- The `3 ⊗ 4` bottom-right Alice corner embedding `|2⟩⟨2| ⊗ Δ` of a `4 × 4` Bob matrix `Δ`. -/
def aliceLastCorner34 (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ :=
  kroneckerMap (Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : ℂ)) Δ

private theorem aliceLastCorner34_apply (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    (p₁ p₂ : Fin 3 × Fin 4) :
    aliceLastCorner34 Δ p₁ p₂ = if p₁.1 = 2 ∧ p₂.1 = 2 then Δ p₁.2 p₂.2 else 0 := by
  rcases p₁ with ⟨i₁, b₁⟩
  rcases p₂ with ⟨i₂, b₂⟩
  simp only [aliceLastCorner34, kroneckerMap_apply, Matrix.single_apply]
  by_cases h1 : i₁ = 2 <;> by_cases h2 : i₂ = 2 <;> simp [h1, h2, eq_comm]

private theorem castSucc_ne_two (i : Fin 2) : i.castSucc ≠ (2 : Fin 3) := by
  fin_cases i <;> decide

/-- A `2 × 2` block coupling `D : Fin 2 → M_4(ℂ)` is **PPT-compatible** with a `2 ⊗ 4` operator `τ`
if `schurGraphDilate D τ` admits a positive semidefinite bottom-right corner completion
`|2⟩⟨2| ⊗ Δ` (`Δ ≥ 0`) that is `IsPPT` in `3 ⊗ 4`. -/
def IsPPTCompatSchurCoupling (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) : Prop :=
  ∃ Δ : Matrix (Fin 4) (Fin 4) ℂ,
    Δ.PosSemidef ∧ IsPPT (schurGraphDilate D τ + aliceLastCorner34 Δ)

/-- Every positive semidefinite corner operator `aliceLastCorner34 Δ` (`Δ ≥ 0`) is separable, hence
lies unconditionally in `InSchmidtCone 2`. -/
theorem isSeparable_aliceLastCorner34 {Δ : Matrix (Fin 4) (Fin 4) ℂ} (hΔ : Δ.PosSemidef) :
    IsSeparable (aliceLastCorner34 Δ) := by
  obtain ⟨t, w, rfl⟩ := (posSemidef_iff_exists_sum_pureProj Δ).mp hΔ
  let e₂ : Fin 3 → ℂ := Pi.single (2 : Fin 3) (1 : ℂ)
  refine ⟨t, fun r => vecTensor e₂ (w r), fun r => hasSchmidtRankAtMost_vecTensor e₂ (w r), ?_⟩
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  rw [aliceLastCorner34_apply]
  simp only [Matrix.sum_apply, pureProj, vecTensor_apply, e₂, Pi.single_apply]
  by_cases h1 : i₁ = 2 <;> by_cases h2 : i₂ = 2
  · subst h1; subst h2
    simp only [and_self, ↓reduceIte, one_mul]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem inSchmidtCone_two_aliceLastCorner34 {Δ : Matrix (Fin 4) (Fin 4) ℂ} (hΔ : Δ.PosSemidef) :
    InSchmidtCone 2 (aliceLastCorner34 Δ) :=
  inSchmidtCone_mono (by decide : 1 ≤ 2) (isSeparable_aliceLastCorner34 hΔ)

private def splitEquiv34 : (Fin 2 × Fin 4) ⊕ Fin 4 ≃ Fin 3 × Fin 4 where
  toFun
    | Sum.inl (i, b) => (i.castSucc, b)
    | Sum.inr b => (2, b)
  invFun p :=
    if _ : p.1 = 0 then Sum.inl (0, p.2)
    else if _ : p.1 = 1 then Sum.inl (1, p.2)
    else Sum.inr p.2
  left_inv x := by
    rcases x with ⟨i, b⟩ | b
    · fin_cases i <;> rfl
    · rfl
  right_inv p := by
    rcases p with ⟨i, b⟩
    fin_cases i <;> rfl

private theorem schurGraphMatrix_apply_castSucc (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (i : Fin 2) (b : Fin 4) (q : Fin 2 × Fin 4) :
    schurGraphMatrix D (i.castSucc, b) q = if (i, b) = q then 1 else 0 := by
  rcases q with ⟨j, c⟩
  simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Prod.mk.injEq]

private theorem schurGraphMatrix_apply_last (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (b : Fin 4) (q : Fin 2 × Fin 4) :
    schurGraphMatrix D (2, b) q = -(D q.1)ᴴ b q.2 := by
  rcases q with ⟨j, c⟩
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, schurGraphMatrix, Matrix.of_apply,
    Fin.lastCases_last]

/-- Explicit `2 × 1` column-stack `8 × 4` matrix `-[D_0 ; D_1]` matching the conjugate-transpose of
the third block row of `schurGraphMatrix D`. -/
private def negCouplingCol (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 2 × Fin 4) (Fin 4) ℂ :=
  fun q c => -(D q.1 q.2 c)

private theorem schurGraphDilate_submatrix_splitEquiv34
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    (schurGraphDilate D τ).submatrix splitEquiv34 splitEquiv34 =
      Matrix.fromBlocks τ (τ * negCouplingCol D)
        ((negCouplingCol D)ᴴ * τ) ((negCouplingCol D)ᴴ * τ * negCouplingCol D) := by
  ext (p₁ | b₁) (p₂ | b₂)
  · rcases p₁ with ⟨i₁, b₁⟩
    rcases p₂ with ⟨i₂, b₂⟩
    change schurGraphDilate D τ (i₁.castSucc, b₁) (i₂.castSucc, b₂) = τ (i₁, b₁) (i₂, b₂)
    unfold schurGraphDilate
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGraphMatrix_apply_castSucc]
    rw [Finset.sum_eq_single (i₂, b₂)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (i₁, b₁)]
      · simp
      · intro q _ hq; simp [hq.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q _ hq; simp [hq.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rcases p₁ with ⟨i₁, b₁⟩
    change schurGraphDilate D τ (i₁.castSucc, b₁) (2, b₂) = (τ * negCouplingCol D) (i₁, b₁) b₂
    unfold schurGraphDilate
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGraphMatrix_apply_castSucc,
      schurGraphMatrix_apply_last, negCouplingCol]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    congr 1
    · rw [Finset.sum_eq_single (i₁, b₁)]
      · simp
      · intro q₁ _ hq₁; simp [hq₁.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  · rcases p₂ with ⟨i₂, b₂⟩
    change schurGraphDilate D τ (2, b₁) (i₂.castSucc, b₂) =
      ((negCouplingCol D)ᴴ * τ) b₁ (i₂, b₂)
    unfold schurGraphDilate
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGraphMatrix_apply_castSucc,
      schurGraphMatrix_apply_last]
    rw [Finset.sum_eq_single (i₂, b₂)]
    · simp only [↓reduceIte, star_one, mul_one, negCouplingCol]
      refine Finset.sum_congr rfl fun q₁ _ => by simp
    · intro q₂ _ hq₂; simp [hq₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change schurGraphDilate D τ (2, b₁) (2, b₂) =
      ((negCouplingCol D)ᴴ * τ * negCouplingCol D) b₁ b₂
    unfold schurGraphDilate
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGraphMatrix_apply_last,
      negCouplingCol, star_neg, star_star]

/-- **Exact `3 ⊗ 4` `IsPPT` Decomposition into PPT-Compatible `2 ⊗ 4` Schur-Graph Dilation +
Separable Corner**:
every `3 ⊗ 4` `IsPPT` operator `ρ` decomposes as
`ρ = schurGraphDilate D τ + aliceLastCorner34 Δ` with `IsPPT τ`, `Δ.PosSemidef`, and
`IsPPTCompatSchurCoupling D τ`. -/
theorem exists_pptCompat_schurGraphDilate_decomposition
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ) :
    ∃ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
      (Δ : Matrix (Fin 4) (Fin 4) ℂ),
      IsPPT τ ∧ Δ.PosSemidef ∧ IsPPTCompatSchurCoupling D τ ∧
      ρ = schurGraphDilate D τ + aliceLastCorner34 Δ := by
  let E₂₃ : Matrix (Fin 3) (Fin 2) ℂ := embedMatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
  let I₄ : Matrix (Fin 4) (Fin 4) ℂ := 1
  let τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun p₁ p₂ => ρ (p₁.1.castSucc, p₁.2) (p₂.1.castSucc, p₂.2)
  have hτ_eq_loc : τ = localCongruence E₂₃ᴴ I₄ ρ := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    unfold localCongruence
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
      E₂₃, embedMatrix, Fin.castSuccEmb_apply, I₄, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₂.castSucc]
    · rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single i₁.castSucc]
        · rw [Finset.sum_eq_single b₁]
          · simp [τ]
          · intro c₁ _ hc₁; simp [hc₁.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun c₁ _ => ?_
          simp [ha₁.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c₂ _ hc₂; simp [hc₂.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun c₂ _ => ?_
      simp [ha₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hτ_PPT : IsPPT τ := by
    rw [hτ_eq_loc]
    exact isPPT_localCongruence E₂₃ᴴ I₄ hPPT
  let B : Matrix (Fin 2 × Fin 4) (Fin 4) ℂ := fun p c => ρ (p.1.castSucc, p.2) (2, c)
  let ρ₂₂ : Matrix (Fin 4) (Fin 4) ℂ := fun b c => ρ (2, b) (2, c)
  have hρ_herm : ρᴴ = ρ := hPPT.1.1.eq
  have hsub_eq : ρ.submatrix splitEquiv34 splitEquiv34 = Matrix.fromBlocks τ B Bᴴ ρ₂₂ := by
    ext (p₁ | b₁) (p₂ | b₂)
    · rfl
    · rfl
    · rcases p₂ with ⟨i₂, b₂⟩
      change ρ (2, b₁) (i₂.castSucc, b₂) = Bᴴ b₁ (i₂, b₂)
      have h1 := congrFun (congrFun hρ_herm (2, b₁)) (i₂.castSucc, b₂)
      rw [Matrix.conjTranspose_apply] at h1 ⊢
      exact h1.symm
    · rfl
  have hsub_psd : (Matrix.fromBlocks τ B Bᴴ ρ₂₂).PosSemidef := by
    rw [← hsub_eq]
    exact hPPT.1.submatrix splitEquiv34
  obtain ⟨_, hRange, hΔ_psd⟩ := (posSemidef_fromBlocks_iff_schur τ B ρ₂₂).mp hsub_psd
  let Pin : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := psdPseudoInv τ
  have hτH : τᴴ = τ := hτ_PPT.1.1.eq
  let D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun i b c => -((Pin * B) (i, b) c)
  have hnegD : negCouplingCol D = Pin * B := by
    ext ⟨i, b⟩ c
    simp [negCouplingCol, D]
  let Δ : Matrix (Fin 4) (Fin 4) ℂ := ρ₂₂ - Bᴴ * Pin * B
  have hEq : ρ = schurGraphDilate D τ + aliceLastCorner34 Δ := by
    apply Equiv.injective (Matrix.reindex splitEquiv34.symm splitEquiv34.symm)
    ext x y
    change ρ (splitEquiv34 x) (splitEquiv34 y) =
      schurGraphDilate D τ (splitEquiv34 x) (splitEquiv34 y) +
        aliceLastCorner34 Δ (splitEquiv34 x) (splitEquiv34 y)
    have hL : ρ (splitEquiv34 x) (splitEquiv34 y) =
        (Matrix.fromBlocks τ B Bᴴ ρ₂₂) x y := congrFun (congrFun hsub_eq x) y
    have hR1 : schurGraphDilate D τ (splitEquiv34 x) (splitEquiv34 y) =
        (Matrix.fromBlocks τ (τ * negCouplingCol D)
          ((negCouplingCol D)ᴴ * τ) ((negCouplingCol D)ᴴ * τ * negCouplingCol D)) x y :=
      congrFun (congrFun (schurGraphDilate_submatrix_splitEquiv34 D τ) x) y
    rw [hL, hR1, hnegD]
    have hτPinB : τ * (Pin * B) = B := by rw [← Matrix.mul_assoc]; exact hRange
    have hBPinτ : (Pin * B)ᴴ * τ = Bᴴ := by
      have hc := congrArg Matrix.conjTranspose hτPinB
      rw [Matrix.conjTranspose_mul, hτH] at hc
      exact hc
    have hCorner : (Pin * B)ᴴ * τ * (Pin * B) + Δ = ρ₂₂ := by
      rw [hBPinτ]
      dsimp [Δ]
      rw [← Matrix.mul_assoc]
      abel
    rcases x with ⟨i₁, b₁⟩ | b₁ <;> rcases y with ⟨i₂, b₂⟩ | b₂
    · simp [splitEquiv34, aliceLastCorner34_apply, castSucc_ne_two]
    · simp [splitEquiv34, aliceLastCorner34_apply, castSucc_ne_two, hτPinB]
    · rw [show ((Pin * B)ᴴ * τ) = Bᴴ from hBPinτ]
      simp [splitEquiv34, aliceLastCorner34_apply, castSucc_ne_two]
    · have hc2 := congrFun (congrFun hCorner b₁) b₂
      simpa [splitEquiv34, aliceLastCorner34_apply, Matrix.add_apply] using hc2.symm
  refine ⟨D, τ, Δ, hτ_PPT, hΔ_psd, ⟨Δ, hΔ_psd, hEq ▸ hPPT⟩, hEq⟩

/-- **Exact PPT-Compatible `3 ⊗ 4 → 2 ⊗ 4` Reduction of Yang–Leung–Tang Question 3.9**:
if `InSchmidtCone 2 (schurGraphDilate D τ)` holds for every entangled `2 ⊗ 4` `IsPPT` operator `τ`
of birank `≥ (5, 5)` and every **PPT-compatible** coupling `D` (`IsPPTCompatSchurCoupling D τ`),
then every `3 ⊗ 4` `IsPPT` operator lies in `InSchmidtCone 2` (and every `2`-positive map
`M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable). -/
theorem inSchmidtCone_two_fin3_fin4_of_forall_isPPTCompat_twoByFour_schurGraphDilate
    (hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → IsPPTCompatSchurCoupling D τ →
      ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    ∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ, IsPPT ρ → InSchmidtCone 2 ρ := by
  intro ρ hPPT
  obtain ⟨D, τ, Δ, hτ_PPT, hΔ_psd, hCompat, rfl⟩ :=
    exists_pptCompat_schurGraphDilate_decomposition hPPT
  refine inSchmidtCone_add ?_ (inSchmidtCone_two_aliceLastCorner34 hΔ_psd)
  by_cases hsep : IsSeparable τ
  · exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep
  · by_cases hr4 : HasOperatorRankAtMost 4 τ
    · exact inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D hτ_PPT
        (Or.inl hr4)
    · by_cases hpt4 : HasOperatorRankAtMost 4 (partialTransposeB τ)
      · exact inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D hτ_PPT
          (Or.inr hpt4)
      · exact hall D τ hτ_PPT hCompat hsep hr4 hpt4

/-- **Exact Bob-Partial-Transpose Kernel Syzygy on `factorCouplingMatrix D F`**:
if `τ = F * G * Fᴴ` (`G` Hermitian) and `IsPPTCompatSchurCoupling D τ`, then for every Bob-PT
kernel vector `k : Fin 2 × Fin 4 → ℂ` satisfying `(partialTransposeB τ).mulVec k = 0`, letting
`M := factorCouplingMatrix D F`, `p b := star (k (0, b))`, and `q b := star (k (1, b))`, we have
`(factorBlock F 0).mulVec ((G * Mᴴ).mulVec p) + (factorBlock F 1).mulVec ((G * Mᴴ).mulVec q) = 0`. -/
theorem factorCoupling_syzygy_of_isPPTCompatSchurCoupling {r : ℕ}
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ)
    {G : Matrix (Fin r) (Fin r) ℂ} (hGH : G.IsHermitian)
    (hCompat : IsPPTCompatSchurCoupling D (F * G * Fᴴ))
    {k : Fin 2 × Fin 4 → ℂ}
    (hk : (partialTransposeB (F * G * Fᴴ)).mulVec k = 0) :
    let M : Matrix (Fin 4) (Fin r) ℂ := factorCouplingMatrix D F
    let p : Fin 4 → ℂ := fun b => star (k (0, b))
    let q : Fin 4 → ℂ := fun b => star (k (1, b))
    (factorBlock F 0).mulVec ((G * Mᴴ).mulVec p) +
      (factorBlock F 1).mulVec ((G * Mᴴ).mulVec q) = 0 := by
  intro M p q
  obtain ⟨Δ, _, hPPT⟩ := hCompat
  let τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := F * G * Fᴴ
  have _hτH : τ.IsHermitian := by
    dsimp [τ]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hGH.eq, Matrix.mul_assoc]
  let ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ :=
    schurGraphDilate D τ + aliceLastCorner34 Δ
  have hρPT_psd : (partialTransposeB ρ).PosSemidef := hPPT.2
  have hρPT_herm : (partialTransposeB ρ)ᴴ = partialTransposeB ρ := hρPT_psd.1.eq
  let B_PT : Matrix (Fin 2 × Fin 4) (Fin 4) ℂ :=
    fun q₁ c => partialTransposeB ρ (q₁.1.castSucc, q₁.2) (2, c)
  let C_PT : Matrix (Fin 4) (Fin 4) ℂ :=
    fun b c => partialTransposeB ρ (2, b) (2, c)
  have hsubPT_eq : (partialTransposeB ρ).submatrix splitEquiv34 splitEquiv34 =
      Matrix.fromBlocks (partialTransposeB τ) B_PT B_PTᴴ C_PT := by
    ext (q₁ | b₁) (q₂ | b₂)
    · rcases q₁ with ⟨i₁, b₁⟩
      rcases q₂ with ⟨i₂, b₂⟩
      change schurGraphDilate D τ (i₁.castSucc, b₂) (i₂.castSucc, b₁) +
        aliceLastCorner34 Δ (i₁.castSucc, b₂) (i₂.castSucc, b₁) = τ (i₁, b₂) (i₂, b₁)
      have h1 := congrFun (congrFun (schurGraphDilate_submatrix_splitEquiv34 D τ)
        (Sum.inl (i₁, b₂))) (Sum.inl (i₂, b₁))
      have h2 : aliceLastCorner34 Δ (i₁.castSucc, b₂) (i₂.castSucc, b₁) = 0 := by
        simp [aliceLastCorner34_apply, castSucc_ne_two]
      rw [h2, add_zero]
      exact h1
    · rfl
    · rcases q₂ with ⟨i₂, b₂⟩
      change partialTransposeB ρ (2, b₁) (i₂.castSucc, b₂) = B_PTᴴ b₁ (i₂, b₂)
      have h1 := congrFun (congrFun hρPT_herm (2, b₁)) (i₂.castSucc, b₂)
      rw [Matrix.conjTranspose_apply] at h1 ⊢
      exact h1.symm
    · rfl
  have hsubPT_psd : (Matrix.fromBlocks (partialTransposeB τ) B_PT B_PTᴴ C_PT).PosSemidef := by
    rw [← hsubPT_eq]
    exact hρPT_psd.submatrix splitEquiv34
  have hRangePT := ((posSemidef_fromBlocks_iff_schur (partialTransposeB τ) B_PT C_PT).mp
    hsubPT_psd).2.1
  have hτPT_H : (partialTransposeB τ)ᴴ = partialTransposeB τ :=
    ((posSemidef_fromBlocks_iff_schur (partialTransposeB τ) B_PT C_PT).mp hsubPT_psd).1.1.eq
  have hk_orth : B_PTᴴ.mulVec k = 0 := by
    have hconj := congrArg Matrix.conjTranspose hRangePT
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hτPT_H] at hconj
    have hmv := congrArg (fun X => X.mulVec k) hconj.symm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero,
      Matrix.mulVec_zero] at hmv
    exact hmv
  ext c
  have hc0 := congrFun hk_orth c
  simp only [Pi.zero_apply] at hc0 ⊢
  have hBPT_entry : ∀ (i : Fin 2) (b : Fin 4),
      B_PT (i, b) c = (τ * negCouplingCol D) (i, c) b := by
    intro i b
    change schurGraphDilate D τ (i.castSucc, c) (2, b) +
      aliceLastCorner34 Δ (i.castSucc, c) (2, b) = (τ * negCouplingCol D) (i, c) b
    have h1 := congrFun (congrFun (schurGraphDilate_submatrix_splitEquiv34 D τ)
      (Sum.inl (i, c))) (Sum.inr b)
    have h2 : aliceLastCorner34 Δ (i.castSucc, c) (2, b) = 0 := by
      simp [aliceLastCorner34_apply, castSucc_ne_two]
    rw [h2, add_zero]
    exact h1
  have hident :
      ((factorBlock F 0).mulVec ((G * Mᴴ).mulVec p) +
        (factorBlock F 1).mulVec ((G * Mᴴ).mulVec q)) c =
      star ((B_PTᴴ.mulVec k) c) := by
    let term (i j : Fin 2) (x y : Fin 4) (l m : Fin r) : ℂ :=
      -(F (i, c) l * G l m * star (F (j, y) m) * D j y x * star (k (i, x)))
    have hLHS :
        ((factorBlock F 0).mulVec ((G * Mᴴ).mulVec p) +
          (factorBlock F 1).mulVec ((G * Mᴴ).mulVec q)) c =
        ∑ i : Fin 2, ∑ l : Fin r, ∑ x : Fin 4, ∑ m : Fin r, ∑ j : Fin 2, ∑ y : Fin 4,
          term i j x y l m := by
      rw [Fin.sum_univ_two, Pi.add_apply]
      congr 1 <;> {
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          M, factorCouplingMatrix, factorBlock, Matrix.neg_apply, Matrix.add_apply,
          p, q, star_neg, star_add, star_sum, star_mul', star_star, term]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fin.sum_univ_two]
        simp only [Fin.sum_univ_four]
        ring
      }
    have hRHS :
        star ((B_PTᴴ.mulVec k) c) =
        ∑ i : Fin 2, ∑ x : Fin 4, ∑ j : Fin 2, ∑ y : Fin 4, ∑ m : Fin r, ∑ l : Fin r,
          term i j x y l m := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, hBPT_entry, τ, Matrix.mul_apply, negCouplingCol, term]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc (∑ l : Fin r, ∑ m : Fin r, ∑ j : Fin 2, ∑ y : Fin 4, term i j x y l m)
        = ∑ m : Fin r, ∑ l : Fin r, ∑ j : Fin 2, ∑ y : Fin 4, term i j x y l m :=
            Finset.sum_comm
      _ = ∑ m : Fin r, ∑ j : Fin 2, ∑ y : Fin 4, ∑ l : Fin r, term i j x y l m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin 2, ∑ m : Fin r, ∑ y : Fin 4, ∑ l : Fin r, term i j x y l m :=
            Finset.sum_comm
      _ = ∑ j : Fin 2, ∑ y : Fin 4, ∑ m : Fin r, ∑ l : Fin r, term i j x y l m :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hident, hc0, star_zero]

/-! ### Section 2: Machine-checked counterexample refuting unrestricted `2 ⊗ 4` Schur-graph dilation `(𝒮₈)` -/

/-- Singh's canonical `5 × 5` positive definite Hankel Gram matrix
`G(3) = diag(1, 1, 1, 9, 81) + 3 (E_{0,4} + E_{4,0})`. -/
def singhHankelGram : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 0, 0, 3;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 9, 0;
     3, 0, 0, 0, 81]

/-- Singh's birank-`(5, 5)` `2 ⊗ 4` `IsPPT` Hankel edge operator
`τ_Singh = hankelEmbed24 * singhHankelGram * hankelEmbed24ᴴ`. -/
def singhTwoByFourState : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  hankelEmbed24 * singhHankelGram * hankelEmbed24ᴴ

/-- Explicit rational `3`-term monomial `2 × 2` block coupling `D_bad` (`a = 5/4`, `b = 1`, `g = 8`)
refuting unrestricted `2 ⊗ 4` Schur-graph dilation `InSchmidtCone 2 (schurGraphDilate D τ)`. -/
noncomputable def monomialCounterexampleCoupling : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i =>
    if i = 0 then
      !![0, 0, 0, 0;
         0, 0, 0, -(5 / 4 : ℂ);
         0, -1, 0, 0;
         -8, 0, 0, 0]
    else 0

theorem singhHankelGram_isHermitian : singhHankelGram.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [singhHankelGram]

theorem singhHankelGram_posSemidef : singhHankelGram.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨singhHankelGram_isHermitian, fun x => ?_⟩
  rw [Complex.nonneg_iff]
  have hEq : star x ⬝ᵥ singhHankelGram.mulVec x =
      (((8 / 9 : ℝ) * Complex.normSq (x 0) +
        Complex.normSq (x 1) +
        Complex.normSq (x 2) +
        9 * Complex.normSq (x 3) +
        Complex.normSq ((1 / 3 : ℂ) * x 0 + 9 * x 4) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, singhHankelGram]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hEq]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  have h0 := Complex.normSq_nonneg (x 0)
  have h1 := Complex.normSq_nonneg (x 1)
  have h2 := Complex.normSq_nonneg (x 2)
  have h3 := Complex.normSq_nonneg (x 3)
  have h4 := Complex.normSq_nonneg ((1 / 3 : ℂ) * x 0 + 9 * x 4)
  linarith

/-- Singh's `2 ⊗ 4` Hankel state `singhTwoByFourState` is `IsPPT`. -/
theorem isPPT_singhTwoByFourState : IsPPT singhTwoByFourState := by
  refine ⟨singhHankelGram_posSemidef.mul_mul_conjTranspose_same hankelEmbed24, ?_⟩
  have hS_herm : singhTwoByFourState.IsHermitian :=
    (singhHankelGram_posSemidef.mul_mul_conjTranspose_same hankelEmbed24).1
  have hPT_herm : (partialTransposeB singhTwoByFourState).IsHermitian := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    exact congrFun (congrFun hS_herm (i₁, b₂)) (i₂, b₁)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hPT_herm, fun ψ => ?_⟩
  rw [Complex.nonneg_iff]
  have hEq : star ψ ⬝ᵥ (partialTransposeB singhTwoByFourState).mulVec ψ =
      ((Complex.normSq (ψ (0, 0) + ψ (1, 1)) +
        Complex.normSq (ψ (0, 2) + 9 * ψ (1, 3)) +
        Complex.normSq (3 * ψ (0, 3) + ψ (1, 0)) +
        (8 / 9 : ℝ) * Complex.normSq (ψ (0, 1)) +
        Complex.normSq ((1 / 3 : ℂ) * ψ (0, 1) + 3 * ψ (1, 2)) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, partialTransposeB, singhTwoByFourState, hankelEmbed24, singhHankelGram,
      Matrix.mul_apply, Fin.sum_univ_five, Matrix.conjTranspose_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hEq]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  have h0 := Complex.normSq_nonneg (ψ (0, 0) + ψ (1, 1))
  have h1 := Complex.normSq_nonneg (ψ (0, 2) + 9 * ψ (1, 3))
  have h2 := Complex.normSq_nonneg (3 * ψ (0, 3) + ψ (1, 0))
  have h3 := Complex.normSq_nonneg (ψ (0, 1))
  have h4 := Complex.normSq_nonneg ((1 / 3 : ℂ) * ψ (0, 1) + 3 * ψ (1, 2))
  linarith

/-- Explicit `3 ⊗ 4` Bob-PT kernel vector `k₁ = -|00⟩ + |11⟩ ∈ ker(τ_Singh^{T_B})` demonstrating
that `monomialCounterexampleCoupling` violates the `3 ⊗ 4` PPT-compatibility syzygy. -/
theorem not_isPPTCompatSchurCoupling_monomialCounterexample :
    ¬ IsPPTCompatSchurCoupling monomialCounterexampleCoupling singhTwoByFourState := by
  intro hCompat
  let k₁ : Fin 2 × Fin 4 → ℂ := fun p =>
    if p = (0, 0) then -1 else if p = (1, 1) then 1 else 0
  have hk₁ : (partialTransposeB (hankelEmbed24 * singhHankelGram * hankelEmbed24ᴴ)).mulVec k₁ = 0 := by
    ext ⟨i, b⟩
    fin_cases i <;> fin_cases b <;>
      simp [k₁, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_four, partialTransposeB, hankelEmbed24, singhHankelGram, Matrix.mul_apply,
        Fin.sum_univ_five]
  have hsyz := factorCoupling_syzygy_of_isPPTCompatSchurCoupling
    monomialCounterexampleCoupling hankelEmbed24 singhHankelGram_isHermitian hCompat hk₁
  -- Evaluate the syzygy at Bob index `0 : Fin 4` (`-3 * 8?` or check `b = 2 : Fin 4`!)
  have hval : ∀ b : Fin 4,
      ((factorBlock hankelEmbed24 0).mulVec
        ((singhHankelGram * (factorCouplingMatrix monomialCounterexampleCoupling hankelEmbed24)ᴴ).mulVec
          (fun x => star (k₁ (0, x)))) +
       (factorBlock hankelEmbed24 1).mulVec
        ((singhHankelGram * (factorCouplingMatrix monomialCounterexampleCoupling hankelEmbed24)ᴴ).mulVec
          (fun x => star (k₁ (1, x))))) b = 0 :=
    fun b => congrFun hsyz b
  have hb1 := hval 1
  have hcalc :
      ((factorBlock hankelEmbed24 0).mulVec
        ((singhHankelGram * (factorCouplingMatrix monomialCounterexampleCoupling hankelEmbed24)ᴴ).mulVec
          (fun x => star (k₁ (0, x)))) +
       (factorBlock hankelEmbed24 1).mulVec
        ((singhHankelGram * (factorCouplingMatrix monomialCounterexampleCoupling hankelEmbed24)ᴴ).mulVec
          (fun x => star (k₁ (1, x))))) 1 = 1 := by
    simp only [Pi.add_apply, k₁, factorBlock, factorCouplingMatrix, monomialCounterexampleCoupling,
      hankelEmbed24, singhHankelGram, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.zero_apply,
      Fin.sum_univ_five, Fin.sum_univ_four, Fin.isValue]
    norm_num
  exact one_ne_zero (hcalc.symm.trans hb1)

/-! #### Universal zero-square-root complex `normSq` inequalities & 4-region positivity certificate -/

private theorem normSq_one_add_eight_sq_ge (u : ℂ) :
    (1 - 8 * Complex.normSq u) ^ 2 ≤ Complex.normSq (1 + 8 * u ^ 2) := by
  have h : Complex.normSq (1 + 8 * u ^ 2) - (1 - 8 * Complex.normSq u) ^ 2 =
      32 * u.re ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
    ring
  nlinarith [sq_nonneg u.re]

private theorem normSq_add_lower_bound {k : ℝ} (hk : 0 < k) (X Y : ℂ) :
    (k / (1 + k)) * Complex.normSq X - k * Complex.normSq Y ≤ Complex.normSq (X + Y) := by
  have hk1 : (0 : ℝ) < 1 + k := by linarith
  have hident :
      (1 + k) * (Complex.normSq (X + Y) -
        ((k / (1 + k)) * Complex.normSq X - k * Complex.normSq Y)) =
      Complex.normSq (((Real.sqrt k * 0 : ℝ) : ℂ) + 0) +
        (Complex.normSq X + 2 * (1 + k) * (X.re * Y.re + X.im * Y.im) +
          (1 + k) ^ 2 * Complex.normSq Y) := by
    field_simp [ne_of_gt hk1]
    simp [Complex.normSq_apply]
    ring
  have hsq :
      Complex.normSq X + 2 * (1 + k) * (X.re * Y.re + X.im * Y.im) +
        (1 + k) ^ 2 * Complex.normSq Y =
      (X.re + (1 + k) * Y.re) ^ 2 + (X.im + (1 + k) * Y.im) ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hnn : 0 ≤ (1 + k) * (Complex.normSq (X + Y) -
      ((k / (1 + k)) * Complex.normSq X - k * Complex.normSq Y)) := by
    rw [hident, hsq]
    simp only [mul_zero, Complex.ofReal_zero, add_zero, map_zero]
    positivity
  have hdiff : 0 ≤ Complex.normSq (X + Y) -
      ((k / (1 + k)) * Complex.normSq X - k * Complex.normSq Y) :=
    nonneg_of_mul_nonneg_right hnn hk1
  linarith

private theorem normSq_add_one_upper_seven (w : ℂ) :
    Complex.normSq (w + 1) ≤ (7 / 6 : ℝ) + 7 * Complex.normSq w := by
  have h : (7 / 6 : ℝ) + 7 * Complex.normSq w - Complex.normSq (w + 1) =
      6 * ((w.re - 1 / 6) ^ 2 + w.im ^ 2) := by
    simp [Complex.normSq_apply]
    ring
  nlinarith [sq_nonneg (w.re - 1 / 6), sq_nonneg w.im]

private theorem normSq_u3_add_z_lower {ε : ℝ} (hε : 0 < ε) (u z : ℂ) :
    Complex.normSq u ^ 3 - ε * Complex.normSq u ^ 2 -
      (1 / ε) * (Complex.normSq u * Complex.normSq z) ≤
    Complex.normSq (u ^ 3 + z) := by
  let A : ℂ := u ^ 2
  let B : ℂ := star u * z
  have hAB : Complex.normSq A = Complex.normSq u ^ 2 := by
    simp [A, pow_two]
  have hB : Complex.normSq B = Complex.normSq u * Complex.normSq z := by
    simp [B]
  have hcross :
      ε * (Complex.normSq (u ^ 3 + z) -
        (Complex.normSq u ^ 3 - ε * Complex.normSq u ^ 2 -
          (1 / ε) * (Complex.normSq u * Complex.normSq z))) =
      ε * Complex.normSq z +
        ((ε * A.re + B.re) ^ 2 + (ε * A.im + B.im) ^ 2) := by
    field_simp [ne_of_gt hε]
    simp [A, B, Complex.normSq_apply, pow_two, pow_three]
    ring
  have hnn : 0 ≤ ε * (Complex.normSq (u ^ 3 + z) -
      (Complex.normSq u ^ 3 - ε * Complex.normSq u ^ 2 -
        (1 / ε) * (Complex.normSq u * Complex.normSq z))) := by
    rw [hcross]
    have hz_nn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    positivity
  have hdiff := nonneg_of_mul_nonneg_right hnn hε
  linarith

/-- Certified `4`-interval strict positivity of the normalized rational kernel quadratic form
`F(u, t)` (`a = 5/4`, `b = 1`, `g = 8`) for every `u ≠ 0` and every `t ∈ ℂ`. -/
private theorem monomial_counterexample_poly_pos {u : ℂ} (hu : u ≠ 0) (t : ℂ) :
    0 < Complex.normSq (t * (1 + 8 * u ^ 2) - 8 * u ^ 2) -
        2 * Complex.normSq (-u * t) +
        82 * Complex.normSq (u ^ 2) -
        18 * Complex.normSq (-u ^ 3) +
        Complex.normSq (u * (u ^ 3 + (5 / 4 : ℂ) * t * (t - 1))) := by
  let R : ℝ := Complex.normSq u
  let T : ℝ := Complex.normSq t
  let w : ℂ := t - 1
  let W : ℝ := Complex.normSq w
  have hR_pos : 0 < R := Complex.normSq_pos.mpr hu
  have hT_nn : 0 ≤ T := Complex.normSq_nonneg t
  have hW_nn : 0 ≤ W := Complex.normSq_nonneg w
  have hc1 : Complex.normSq (-u * t) = R * T := by simp [R, T]
  have hc2 : Complex.normSq (u ^ 2) = R ^ 2 := by simp [R, pow_two]
  have hc3 : Complex.normSq (-u ^ 3) = R ^ 3 := by simp [R, pow_three]
  have hc4 : Complex.normSq (u * (u ^ 3 + (5 / 4 : ℂ) * t * (t - 1))) =
      R * Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) := by
    have hwt : (5 / 4 : ℂ) * t * (t - 1) = (5 / 4 : ℂ) * w * t := by dsimp [w]; ring
    rw [map_mul, hwt]
  rw [hc1, hc2, hc3, hc4]
  have h8 : Complex.normSq (1 + 8 * u ^ 2) ≥ (1 - 8 * R) ^ 2 := normSq_one_add_eight_sq_ge u
  -- Split into the 4 certified rational intervals of `R = normSq u > 0`
  by_cases h1 : R ≤ 1 / 16
  · -- Interval 1: `0 < R ≤ 1/16`
    have h18 : (1 / 4 : ℝ) ≤ Complex.normSq (1 + 8 * u ^ 2) := by
      have hsq : (1 / 4 : ℝ) ≤ (1 - 8 * R) ^ 2 := by
        have hid : (1 - 8 * R) ^ 2 - 1 / 4 = ((1 - 8 * R) - 1 / 2) * ((1 - 8 * R) + 1 / 2) := by
          ring
        have hp : 0 ≤ ((1 - 8 * R) - 1 / 2) * ((1 - 8 * R) + 1 / 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      linarith
    have hc0_lb := normSq_add_lower_bound (by norm_num : (0 : ℝ) < 1)
      (t * (1 + 8 * u ^ 2)) (-8 * u ^ 2)
    have hc0_eq : t * (1 + 8 * u ^ 2) + -8 * u ^ 2 = t * (1 + 8 * u ^ 2) - 8 * u ^ 2 := by ring
    rw [hc0_eq, map_mul, show Complex.normSq (-8 * u ^ 2) = 64 * R ^ 2 by
      simp [R, pow_two]; norm_num] at hc0_lb
    have hc0_1 : (1 / 8 : ℝ) * T - 64 * R ^ 2 ≤
        Complex.normSq (t * (1 + 8 * u ^ 2) - 8 * u ^ 2) := by
      have hmul : T * (1 / 4) ≤ T * Complex.normSq (1 + 8 * u ^ 2) :=
        mul_le_mul_of_nonneg_left h18 hT_nn
      change (1 / (1 + 1)) * (T * Complex.normSq (1 + 8 * u ^ 2)) - 1 * (64 * R ^ 2) ≤ _ at hc0_lb
      linarith
    have hc4_nn : 0 ≤ R * Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) :=
      mul_nonneg (le_of_lt hR_pos) (Complex.normSq_nonneg _)
    have hT_term : 0 ≤ ((1 / 8 : ℝ) - 2 * R) * T :=
      mul_nonneg (by linarith) hT_nn
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    have hR_term : 0 < (18 - 18 * R) * R ^ 2 :=
      mul_pos (by linarith) hR2_pos
    have hsum : ((1 / 8 : ℝ) - 2 * R) * T + (18 - 18 * R) * R ^ 2 =
        (1 / 8 : ℝ) * T - 64 * R ^ 2 - 2 * (R * T) + 82 * R ^ 2 - 18 * R ^ 3 := by ring
    linarith
  · push Not at h1
    by_cases h2 : R ≤ 7 / 2
    · -- Interval 2: `1/16 < R ≤ 7/2`
      have hw_lb := normSq_add_lower_bound (by norm_num : (0 : ℝ) < 1) t (-1)
      have htw : t + -1 = w := by dsimp [w]; ring
      rw [htw, Complex.normSq_neg, Complex.normSq_one] at hw_lb
      have hW_lb : (1 / 2 : ℝ) * T - 1 ≤ W := by linarith
      have hTW_lb : (1 / 2 : ℝ) * T ^ 2 - T ≤ T * W := by
        have hmul := mul_le_mul_of_nonneg_left hW_lb hT_nn
        have hid : T * ((1 / 2 : ℝ) * T - 1) = (1 / 2 : ℝ) * T ^ 2 - T := by ring
        linarith
      have hc4_in := normSq_add_lower_bound (by norm_num : (0 : ℝ) < 1)
        ((5 / 4 : ℂ) * w * t) (u ^ 3)
      have hcomm : (5 / 4 : ℂ) * w * t + u ^ 3 = u ^ 3 + (5 / 4 : ℂ) * w * t := add_comm _ _
      rw [hcomm, show Complex.normSq ((5 / 4 : ℂ) * w * t) = (25 / 16 : ℝ) * (T * W) by
        simp [W, T]; ring, show Complex.normSq (u ^ 3) = R ^ 3 by simp [R, pow_three]] at hc4_in
      have hc4_lb : R * ((25 / 64 : ℝ) * T ^ 2 - (25 / 32 : ℝ) * T - R ^ 3) ≤
          R * Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR_pos)
        linarith
      have hc0_nn : 0 ≤ Complex.normSq (t * (1 + 8 * u ^ 2) - 8 * u ^ 2) :=
        Complex.normSq_nonneg _
      have hpoly2 : 0 < 82 * R - 18 * R ^ 2 - R ^ 3 - 7921 / 1600 := by
        have hid : 82 * R - 18 * R ^ 2 - R ^ 3 - 7921 / 1600 =
            (R + 345 / 16) * ((R - 1 / 16) * (7 / 2 - R)) +
              ((1383 / 256) * R - 2993 / 12800) := by ring
        rw [hid]
        have hp1 : 0 ≤ (R - 1 / 16) * (7 / 2 - R) :=
          mul_nonneg (by linarith) (by linarith)
        have hp2 : 0 ≤ (R + 345 / 16) * ((R - 1 / 16) * (7 / 2 - R)) :=
          mul_nonneg (by linarith) hp1
        linarith
      have hquadT :
          R * ((25 / 64 : ℝ) * (T - 89 / 25) ^ 2 +
            (82 * R - 18 * R ^ 2 - R ^ 3 - 7921 / 1600)) =
          -2 * (R * T) + 82 * R ^ 2 - 18 * R ^ 3 +
            R * ((25 / 64 : ℝ) * T ^ 2 - (25 / 32 : ℝ) * T - R ^ 3) := by ring
      have hposR : 0 < R * ((25 / 64 : ℝ) * (T - 89 / 25) ^ 2 +
          (82 * R - 18 * R ^ 2 - R ^ 3 - 7921 / 1600)) := by
        refine mul_pos hR_pos ?_
        have hsqT : 0 ≤ (25 / 64 : ℝ) * (T - 89 / 25) ^ 2 := by positivity
        linarith
      linarith
    · push Not at h2
      -- Now `R > 7/2`: establish the common `|c0|^2` and `T` bounds
      have h58 : 58 * R ^ 2 ≤ Complex.normSq (1 + 8 * u ^ 2) := by
        have hsq58 : 58 * R ^ 2 ≤ (1 - 8 * R) ^ 2 := by
          have hid : (1 - 8 * R) ^ 2 - 58 * R ^ 2 = (2 * R) * (3 * R - 8) + 1 := by ring
          have hp : 0 ≤ (2 * R) * (3 * R - 8) := mul_nonneg (by linarith) (by linarith)
          linarith
        linarith
      have hc0_alt : t * (1 + 8 * u ^ 2) - 8 * u ^ 2 = (1 + 8 * u ^ 2) * w + 1 := by
        dsimp [w]; ring
      have hc0_3 := normSq_add_lower_bound (by norm_num : (0 : ℝ) < 8)
        ((1 + 8 * u ^ 2) * w) 1
      rw [← hc0_alt, map_mul, map_one] at hc0_3
      have hc0_W : (464 / 9 : ℝ) * (R ^ 2 * W) - 8 ≤
          Complex.normSq (t * (1 + 8 * u ^ 2) - 8 * u ^ 2) := by
        have hmul : 58 * R ^ 2 * W ≤ Complex.normSq (1 + 8 * u ^ 2) * W :=
          mul_le_mul_of_nonneg_right h58 hW_nn
        have hm2 : (58 * R ^ 2) * W = 58 * (R ^ 2 * W) := by ring
        linarith
      have hT_ub : T ≤ (7 / 6 : ℝ) + 7 * W := by
        have htw1 : w + 1 = t := by dsimp [w]; ring
        have h := normSq_add_one_upper_seven w
        rw [htw1] at h
        exact h
      by_cases h3 : R ≤ 37
      · -- Interval 3: `7/2 < R ≤ 37`
        let ε : ℝ := (T + 1 / 12) / 22
        have hε_pos : 0 < ε := by dsimp [ε]; linarith
        have hu3 := normSq_u3_add_z_lower hε_pos u ((5 / 4 : ℂ) * w * t)
        have hz_norm : Complex.normSq ((5 / 4 : ℂ) * w * t) = (25 / 16 : ℝ) * (W * T) := by
          simp [W, T]; ring
        rw [hz_norm] at hu3
        have hT_frac : (1 / ε) * (R * ((25 / 16 : ℝ) * (W * T))) ≤
            (275 / 8 : ℝ) * (R * W) := by
          have hden : 0 < T + 1 / 12 := by linarith
          have h1e : 1 / ε = 22 / (T + 1 / 12) := one_div_div (T + 1 / 12) 22
          rw [h1e]
          have hle1 : T ≤ T + 1 / 12 := by linarith
          have hdiv : T / (T + 1 / 12) ≤ 1 := (div_le_one hden).mpr hle1
          have hprod_nn : 0 ≤ (275 / 8 : ℝ) * (R * W) := by positivity
          calc (22 / (T + 1 / 12)) * (R * ((25 / 16 : ℝ) * (W * T)))
              = ((275 / 8 : ℝ) * (R * W)) * (T / (T + 1 / 12)) := by ring
            _ ≤ ((275 / 8 : ℝ) * (R * W)) * 1 :=
                mul_le_mul_of_nonneg_left hdiv hprod_nn
            _ = (275 / 8 : ℝ) * (R * W) := mul_one _
        have hε_ub : ε ≤ (5 / 88 : ℝ) + (7 / 22 : ℝ) * W := by
          dsimp [ε]; linarith
        have hc4_3a : R ^ 4 - (5 / 88 : ℝ) * R ^ 3 - (7 / 22 : ℝ) * (R ^ 3 * W) -
            (275 / 8 : ℝ) * (R ^ 2 * W) ≤
            R * Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) := by
          have h1' : R ^ 3 - ((5 / 88 : ℝ) + (7 / 22 : ℝ) * W) * R ^ 2 -
              (275 / 8 : ℝ) * (R * W) ≤
              Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) := by
            have hεR2 : ε * R ^ 2 ≤ ((5 / 88 : ℝ) + (7 / 22 : ℝ) * W) * R ^ 2 :=
              mul_le_mul_of_nonneg_right hε_ub (sq_nonneg R)
            change R ^ 3 - ε * R ^ 2 - (1 / ε) * (R * ((25 / 16 : ℝ) * (W * T))) ≤ _ at hu3
            linarith
          have hmul := mul_le_mul_of_nonneg_left h1' (le_of_lt hR_pos)
          have hring : R * (R ^ 3 - ((5 / 88 : ℝ) + (7 / 22 : ℝ) * W) * R ^ 2 -
              (275 / 8 : ℝ) * (R * W)) =
              R ^ 4 - (5 / 88 : ℝ) * R ^ 3 - (7 / 22 : ℝ) * (R ^ 3 * W) -
                (275 / 8 : ℝ) * (R ^ 2 * W) := by ring
          linarith
        have hRT_ub : R * T ≤ (7 / 6 : ℝ) * R + 7 * (R * W) := by
          have hmul := mul_le_mul_of_nonneg_left hT_ub (le_of_lt hR_pos)
          have hring : R * ((7 / 6 : ℝ) + 7 * W) = (7 / 6 : ℝ) * R + 7 * (R * W) := by ring
          linarith
        have hW_coeff : 0 ≤ (1237 / 72 : ℝ) * (R ^ 2 * W) - 14 * (R * W) -
            (7 / 22 : ℝ) * (R ^ 3 * W) := by
          have hid : (1237 / 72 : ℝ) * (R ^ 2 * W) - 14 * (R * W) -
              (7 / 22 : ℝ) * (R ^ 3 * W) =
              (R * W) * ((7 / 22 : ℝ) * ((R - 7 / 2) * (37 - R)) +
                ((3401 / 792 : ℝ) * R + 1197 / 44)) := by ring
          rw [hid]
          have hRW_nn : 0 ≤ R * W := mul_nonneg (le_of_lt hR_pos) hW_nn
          refine mul_nonneg hRW_nn ?_
          have hp : 0 ≤ (R - 7 / 2) * (37 - R) := mul_nonneg (by linarith) (by linarith)
          linarith
        have hR_only : 0 < R ^ 4 - (1589 / 88 : ℝ) * R ^ 3 + 82 * R ^ 2 -
            (7 / 3 : ℝ) * R - 8 := by
          by_cases h9 : R ≤ 9
          · have hid9 : R ^ 4 - (1589 / 88 : ℝ) * R ^ 3 + 82 * R ^ 2 - (7 / 3 : ℝ) * R - 8 =
                (R ^ 2 - (1589 / 176 : ℝ) * R + 1) ^ 2 +
                  (46841 / 30976 : ℝ) * ((R - 7 / 2) * (9 - R)) +
                  ((2393415 / 61952 : ℝ) - (590771 / 185856 : ℝ) * R) := by ring
            rw [hid9]
            have hp : 0 ≤ (R - 7 / 2) * (9 - R) := mul_nonneg (by linarith) (by linarith)
            have hsq : 0 ≤ (R ^ 2 - (1589 / 176 : ℝ) * R + 1) ^ 2 := sq_nonneg _
            linarith
          · push Not at h9
            have hid9'' : R ^ 4 - (1589 / 88 : ℝ) * R ^ 3 + 82 * R ^ 2 - (7 / 3 : ℝ) * R - 8 =
                (R ^ 2 - (1589 / 176 : ℝ) * R) ^ 2 +
                  ((15111 / 30976 : ℝ) * R ^ 2 - (7 / 3 : ℝ) * R - 8) := by ring
            rw [hid9'']
            have hsq1 : 0 ≤ (R ^ 2 - (1589 / 176 : ℝ) * R) ^ 2 := sq_nonneg _
            have hR9_mul : 9 * R ≤ R ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right (le_of_lt h9) (le_of_lt hR_pos)
              simpa [pow_two] using hm
            linarith
        have htot :
            ((464 / 9 : ℝ) * (R ^ 2 * W) - 8) - 2 * ((7 / 6 : ℝ) * R + 7 * (R * W)) +
              82 * R ^ 2 - 18 * R ^ 3 +
              (R ^ 4 - (5 / 88 : ℝ) * R ^ 3 - (7 / 22 : ℝ) * (R ^ 3 * W) -
                (275 / 8 : ℝ) * (R ^ 2 * W)) =
            ((1237 / 72 : ℝ) * (R ^ 2 * W) - 14 * (R * W) - (7 / 22 : ℝ) * (R ^ 3 * W)) +
              (R ^ 4 - (1589 / 88 : ℝ) * R ^ 3 + 82 * R ^ 2 - (7 / 3 : ℝ) * R - 8) := by ring
        linarith
      · -- Interval 4: `R > 37`
        push Not at h3
        have hRT_ub : R * T ≤ (7 / 6 : ℝ) * R + 7 * (R * W) := by
          have hmul := mul_le_mul_of_nonneg_left hT_ub (le_of_lt hR_pos)
          have hring : R * ((7 / 6 : ℝ) + 7 * W) = (7 / 6 : ℝ) * R + 7 * (R * W) := by ring
          linarith
        by_cases hWR : R ≤ W
        · -- Subcase 4a: `W ≥ R > 37` (drop `|c4|^2 ≥ 0`)
          have hc4_nn : 0 ≤ R * Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) :=
            mul_nonneg (le_of_lt hR_pos) (Complex.normSq_nonneg _)
          have hcoeff_nn : 0 ≤ (464 / 9 : ℝ) * R ^ 2 - 14 * R := by
            have hid : (464 / 9 : ℝ) * R ^ 2 - 14 * R = R * ((464 / 9 : ℝ) * R - 14) := by ring
            rw [hid]
            exact mul_nonneg (le_of_lt hR_pos) (by linarith)
          have hW_ge : ((464 / 9 : ℝ) * R ^ 2 - 14 * R) * R ≤
              ((464 / 9 : ℝ) * R ^ 2 - 14 * R) * W :=
            mul_le_mul_of_nonneg_left hWR hcoeff_nn
          have hW_expand : ((464 / 9 : ℝ) * R ^ 2 - 14 * R) * W =
              (464 / 9 : ℝ) * (R ^ 2 * W) - 14 * (R * W) := by ring
          have hR37_pos : 0 < (302 / 9 : ℝ) * R ^ 3 + 68 * R ^ 2 - (7 / 3 : ℝ) * R - 8 := by
            have hR2_ge : 37 * R ≤ R ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right (le_of_lt h3) (le_of_lt hR_pos)
              simpa [pow_two] using hm
            have hR3_pos : 0 < R ^ 3 := pow_pos hR_pos 3
            linarith
          have htot4a :
              ((464 / 9 : ℝ) * R ^ 2 - 14 * R) * R - 8 - 2 * ((7 / 6 : ℝ) * R) +
                82 * R ^ 2 - 18 * R ^ 3 =
              (302 / 9 : ℝ) * R ^ 3 + 68 * R ^ 2 - (7 / 3 : ℝ) * R - 8 := by ring
          linarith
        · -- Subcase 4b: `W < R` and `R > 37`
          push Not at hWR
          have hc4_4b := normSq_add_lower_bound (by norm_num : (0 : ℝ) < 1)
            (u ^ 3) ((5 / 4 : ℂ) * w * t)
          rw [show Complex.normSq (u ^ 3) = R ^ 3 by simp [R, pow_three],
            show Complex.normSq ((5 / 4 : ℂ) * w * t) = (25 / 16 : ℝ) * (W * T) by
              simp [W, T]; ring] at hc4_4b
          have hT_R : T ≤ (7 / 6 : ℝ) + 7 * R := by linarith
          have hWT_R : W * T ≤ (7 / 6 : ℝ) * W + 7 * (R * W) := by
            have hmul := mul_le_mul_of_nonneg_left hT_R hW_nn
            have hr : W * ((7 / 6 : ℝ) + 7 * R) = (7 / 6 : ℝ) * W + 7 * (R * W) := by ring
            linarith
          have hc4_R : (1 / 2 : ℝ) * R ^ 4 - (175 / 96 : ℝ) * (R * W) -
              (175 / 16 : ℝ) * (R ^ 2 * W) ≤
              R * Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) := by
            have h1' : (1 / 2 : ℝ) * R ^ 3 - (175 / 96 : ℝ) * W - (175 / 16 : ℝ) * (R * W) ≤
                Complex.normSq (u ^ 3 + (5 / 4 : ℂ) * w * t) := by linarith
            have hmul := mul_le_mul_of_nonneg_left h1' (le_of_lt hR_pos)
            have hr : R * ((1 / 2 : ℝ) * R ^ 3 - (175 / 96 : ℝ) * W -
                (175 / 16 : ℝ) * (R * W)) =
                (1 / 2 : ℝ) * R ^ 4 - (175 / 96 : ℝ) * (R * W) -
                  (175 / 16 : ℝ) * (R ^ 2 * W) := by ring
            linarith
          have hW_pos : 0 ≤ (5849 / 144 : ℝ) * (R ^ 2 * W) - (1519 / 96 : ℝ) * (R * W) := by
            have hid : (5849 / 144 : ℝ) * (R ^ 2 * W) - (1519 / 96 : ℝ) * (R * W) =
                (R * W) * ((5849 / 144 : ℝ) * R - 1519 / 96) := by ring
            rw [hid]
            exact mul_nonneg (mul_nonneg (le_of_lt hR_pos) hW_nn) (by linarith)
          have hR_pos4 : 0 < (1 / 2 : ℝ) * R ^ 4 - 18 * R ^ 3 + 82 * R ^ 2 -
              (7 / 3 : ℝ) * R - 8 := by
            have hid : (1 / 2 : ℝ) * R ^ 4 - 18 * R ^ 3 + 82 * R ^ 2 - (7 / 3 : ℝ) * R - 8 =
                ((1 / 2 : ℝ) * R ^ 3) * (R - 36) + (82 * R ^ 2 - (7 / 3 : ℝ) * R - 8) := by ring
            rw [hid]
            have hR3_pos : 0 < R ^ 3 := pow_pos hR_pos 3
            have hp1 : 0 < ((1 / 2 : ℝ) * R ^ 3) * (R - 36) :=
              mul_pos (by linarith) (by linarith)
            have hR2_ge : 37 * R ≤ R ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right (le_of_lt h3) (le_of_lt hR_pos)
              simpa [pow_two] using hm
            linarith
          have htot4b :
              ((464 / 9 : ℝ) * (R ^ 2 * W) - 8) - 2 * ((7 / 6 : ℝ) * R + 7 * (R * W)) +
                82 * R ^ 2 - 18 * R ^ 3 +
                ((1 / 2 : ℝ) * R ^ 4 - (175 / 96 : ℝ) * (R * W) -
                  (175 / 16 : ℝ) * (R ^ 2 * W)) =
              ((5849 / 144 : ℝ) * (R ^ 2 * W) - (1519 / 96 : ℝ) * (R * W)) +
                ((1 / 2 : ℝ) * R ^ 4 - 18 * R ^ 3 + 82 * R ^ 2 - (7 / 3 : ℝ) * R - 8) := by ring
          linarith

/-- Singh's diagonal `5 × 5` kernel-PT witness quadratic form
`J_Singh(x) = |x_0|² - 2|x_1|² + 82|x_2|² - 18|x_3|² + |x_4|²`. -/
def singhKernelQuadForm (x : Fin 5 → ℂ) : ℝ :=
  Complex.normSq (x 0) - 2 * Complex.normSq (x 1) + 82 * Complex.normSq (x 2) -
    18 * Complex.normSq (x 3) + Complex.normSq (x 4)

/-- Every nonzero vector `x ∈ ℂ⁵` whose Hankel image `hankelEmbed24.mulVec x` lies in
`ker (aliceKernelMatrix monomialCounterexampleCoupling a₀ a₁ a₂)` for `(a₀, a₁, a₂) ≠ (0, 0, 0)`
satisfies `0 < singhKernelQuadForm x`. -/
theorem singhKernelQuadForm_pos_of_aliceKernel_monomialCounterexample
    {a₀ a₁ a₂ : ℂ} (hne : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0)
    {x : Fin 5 → ℂ} (hx : x ≠ 0)
    (hker : (aliceKernelMatrix monomialCounterexampleCoupling a₀ a₁ a₂).mulVec
      (hankelEmbed24.mulVec x) = 0) :
    0 < singhKernelQuadForm x := by
  have heq0 : a₀ * x 0 + a₁ * x 1 + 8 * a₂ * x 3 = 0 := by
    have h := congrFun hker 0
    rw [Pi.zero_apply, aliceKernelMatrix_mulVec_apply] at h
    simp only [monomialCounterexampleCoupling, hankelEmbed24, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_four, Matrix.conjTranspose_apply, Fin.isValue] at h
    norm_num at h
    linear_combination h
  have heq1 : a₀ * x 1 + (a₁ + a₂) * x 2 = 0 := by
    have h := congrFun hker 1
    rw [Pi.zero_apply, aliceKernelMatrix_mulVec_apply] at h
    simp only [monomialCounterexampleCoupling, hankelEmbed24, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_four, Matrix.conjTranspose_apply, Fin.isValue] at h
    norm_num at h
    linear_combination h
  have heq2 : a₀ * x 2 + a₁ * x 3 = 0 := by
    have h := congrFun hker 2
    rw [Pi.zero_apply, aliceKernelMatrix_mulVec_apply] at h
    simp only [monomialCounterexampleCoupling, hankelEmbed24, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_four, Matrix.conjTranspose_apply, Fin.isValue] at h
    norm_num at h
    linear_combination h
  have heq3 : (5 / 4 : ℂ) * a₂ * x 1 + a₀ * x 3 + a₁ * x 4 = 0 := by
    have h := congrFun hker 3
    rw [Pi.zero_apply, aliceKernelMatrix_mulVec_apply] at h
    simp only [monomialCounterexampleCoupling, hankelEmbed24, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_four, Matrix.conjTranspose_apply, Fin.isValue] at h
    norm_num at h
    linear_combination h
  by_cases ha0 : a₀ = 0
  · by_cases ha1 : a₁ = 0
    · have ha2 : a₂ ≠ 0 := by
        rcases hne with h | h | h
        · exact absurd ha0 h
        · exact absurd ha1 h
        · exact h
      have hx3 : x 3 = 0 := by
        have h : 8 * a₂ * x 3 = 0 := by simpa [ha0, ha1] using heq0
        rcases mul_eq_zero.mp h with h8 | hx3
        · rcases mul_eq_zero.mp h8 with h80 | ha20
          · norm_num at h80
          · exact absurd ha20 ha2
        · exact hx3
      have hx2 : x 2 = 0 := by
        have h : a₂ * x 2 = 0 := by simpa [ha0, ha1] using heq1
        exact (mul_eq_zero.mp h).resolve_left ha2
      have hx1 : x 1 = 0 := by
        have h : (5 / 4 : ℂ) * a₂ * x 1 = 0 := by simpa [ha0, ha1, hx3] using heq3
        rcases mul_eq_zero.mp h with h54 | hx1
        · rcases mul_eq_zero.mp h54 with h540 | ha20
          · norm_num at h540
          · exact absurd ha20 ha2
        · exact hx1
      have h04 : x 0 ≠ 0 ∨ x 4 ≠ 0 := by
        by_contra hnot
        push Not at hnot
        apply hx; ext k; fin_cases k <;> simp [hnot.1, hx1, hx2, hx3, hnot.2]
      unfold singhKernelQuadForm
      rw [hx1, hx2, hx3, map_zero]
      rcases h04 with h0 | h4
      · have hp := Complex.normSq_pos.mpr h0
        have hnn := Complex.normSq_nonneg (x 4)
        linarith
      · have hp := Complex.normSq_pos.mpr h4
        have hnn := Complex.normSq_nonneg (x 0)
        linarith
    · -- `a₀ = 0` and `a₁ ≠ 0`
      have hx3 : x 3 = 0 := by
        have h : a₁ * x 3 = 0 := by simpa [ha0] using heq2
        exact (mul_eq_zero.mp h).resolve_left ha1
      have hx1 : x 1 = 0 := by
        have h : a₁ * x 1 = 0 := by simpa [ha0, hx3] using heq0
        exact (mul_eq_zero.mp h).resolve_left ha1
      have hx4 : x 4 = 0 := by
        have h : a₁ * x 4 = 0 := by simpa [ha0, hx1, hx3] using heq3
        exact (mul_eq_zero.mp h).resolve_left ha1
      have h02 : x 0 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hnot
        push Not at hnot
        apply hx; ext k; fin_cases k <;> simp [hnot.1, hx1, hnot.2, hx3, hx4]
      unfold singhKernelQuadForm
      rw [hx1, hx3, hx4, map_zero]
      rcases h02 with h0 | h2
      · have hp := Complex.normSq_pos.mpr h0
        have hnn := Complex.normSq_nonneg (x 2)
        linarith
      · have hp := Complex.normSq_pos.mpr h2
        have hnn := Complex.normSq_nonneg (x 0)
        linarith
  · by_cases ha1 : a₁ = 0
    · -- `a₀ ≠ 0` and `a₁ = 0`
      have hx2 : x 2 = 0 := by
        have h : a₀ * x 2 = 0 := by simpa [ha1] using heq2
        exact (mul_eq_zero.mp h).resolve_left ha0
      have hx1 : x 1 = 0 := by
        have h : a₀ * x 1 = 0 := by simpa [ha1, hx2] using heq1
        exact (mul_eq_zero.mp h).resolve_left ha0
      have hx3 : x 3 = 0 := by
        have h : a₀ * x 3 = 0 := by simpa [ha1, hx1] using heq3
        exact (mul_eq_zero.mp h).resolve_left ha0
      have hx0 : x 0 = 0 := by
        have h : a₀ * x 0 = 0 := by simpa [ha1, hx1, hx3] using heq0
        exact (mul_eq_zero.mp h).resolve_left ha0
      have hx4 : x 4 ≠ 0 := by
        intro h4
        apply hx; ext k; fin_cases k <;> simp [hx0, hx1, hx2, hx3, h4]
      unfold singhKernelQuadForm
      rw [hx0, hx1, hx2, hx3, map_zero]
      have hp := Complex.normSq_pos.mpr hx4
      linarith
    · -- Generic locus: `a₀ ≠ 0` and `a₁ ≠ 0`
      let u : ℂ := a₀ / a₁
      let w : ℂ := a₂ / a₁
      let t : ℂ := 1 + w
      have hu : u ≠ 0 := div_ne_zero ha0 ha1
      let s : ℂ := x 2 / u ^ 2
      have hx2_eq : x 2 = s * u ^ 2 := by
        dsimp [s]
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu)]
      have hx3_eq : x 3 = s * (-u ^ 3) := by
        have h1 : a₁ * x 3 = -(a₀ * x 2) := eq_neg_of_add_eq_zero_right heq2
        have h2 : x 3 = -(a₀ * x 2) / a₁ := (eq_div_iff ha1).mpr (by rw [mul_comm]; exact h1)
        rw [h2, hx2_eq]; dsimp [u]; field_simp [ha1]
      have hx1_eq : x 1 = s * (-u * t) := by
        have h1 : a₀ * x 1 = -((a₁ + a₂) * x 2) := eq_neg_of_add_eq_zero_left heq1
        have h2 : x 1 = -((a₁ + a₂) * x 2) / a₀ :=
          (eq_div_iff ha0).mpr (by rw [mul_comm]; exact h1)
        rw [h2, hx2_eq]; dsimp [u, t, w]; field_simp [ha0, ha1]
      have hx0_eq : x 0 = s * (t * (1 + 8 * u ^ 2) - 8 * u ^ 2) := by
        have h1 : a₀ * x 0 = -(a₁ * x 1 + 8 * a₂ * x 3) := by
          linear_combination heq0
        have h2 : x 0 = -(a₁ * x 1 + 8 * a₂ * x 3) / a₀ :=
          (eq_div_iff ha0).mpr (by rw [mul_comm]; exact h1)
        rw [h2, hx1_eq, hx3_eq]; dsimp [u, t, w]; field_simp [ha0, ha1]; ring
      have hx4_eq : x 4 = s * (u * (u ^ 3 + (5 / 4 : ℂ) * t * (t - 1))) := by
        have h1 : a₁ * x 4 = -((5 / 4 : ℂ) * a₂ * x 1 + a₀ * x 3) := by
          linear_combination heq3
        have h2 : x 4 = -((5 / 4 : ℂ) * a₂ * x 1 + a₀ * x 3) / a₁ :=
          (eq_div_iff ha1).mpr (by rw [mul_comm]; exact h1)
        rw [h2, hx1_eq, hx3_eq]; dsimp [u, t, w]; field_simp [ha0, ha1]; ring
      have hs_ne : s ≠ 0 := by
        intro hs0
        apply hx; ext k
        fin_cases k <;> simp [hx0_eq, hx1_eq, hx2_eq, hx3_eq, hx4_eq, hs0]
      have hfactor : singhKernelQuadForm x =
          Complex.normSq s *
            (Complex.normSq (t * (1 + 8 * u ^ 2) - 8 * u ^ 2) -
              2 * Complex.normSq (-u * t) +
              82 * Complex.normSq (u ^ 2) -
              18 * Complex.normSq (-u ^ 3) +
              Complex.normSq (u * (u ^ 3 + (5 / 4 : ℂ) * t * (t - 1)))) := by
        unfold singhKernelQuadForm
        rw [hx0_eq, hx1_eq, hx2_eq, hx3_eq, hx4_eq]
        simp only [map_mul]
        ring
      rw [hfactor]
      exact mul_pos (Complex.normSq_pos.mpr hs_ne) (monomial_counterexample_poly_pos hu t)

/-- **Machine-Checked Refutation of Unrestricted `2 ⊗ 4` Schur-Graph Dilation `(𝒮₈)`**:
Singh's birank-`(5, 5)` `2 ⊗ 4` `IsPPT` state `singhTwoByFourState` does **not** dilate into
`InSchmidtCone 2` under `monomialCounterexampleCoupling`. -/
theorem not_inSchmidtCone_two_schurGraphDilate_monomialCounterexample :
    ¬ InSchmidtCone 2
        (schurGraphDilate monomialCounterexampleCoupling singhTwoByFourState) := by
  intro hcone
  obtain ⟨t, ψ, hSR, hEq⟩ :=
    (inSchmidtCone_two_schurGraphDilate_iff_inSchurPullbackCone
      monomialCounterexampleCoupling singhTwoByFourState).mp hcone
  let L : Matrix (Fin 5) (Fin 2 × Fin 4) ℂ := hankelLeftInv24
  let P_perp : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := 1 - hankelEmbed24 * L
  have hP_H : P_perp * hankelEmbed24 = 0 := by
    dsimp [P_perp, L]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      hankelLeftInv24_mul_hankelEmbed24, Matrix.mul_one, sub_self]
  have hP_zero : P_perp * singhTwoByFourState * P_perpᴴ = 0 := by
    unfold singhTwoByFourState
    calc P_perp * (hankelEmbed24 * singhHankelGram * hankelEmbed24ᴴ) * P_perpᴴ
        = (P_perp * hankelEmbed24) * singhHankelGram * (P_perp * hankelEmbed24)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP_H, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
  -- Every `ψ i` lies in `range hankelEmbed24`, i.e. `ψ i = hankelEmbed24.mulVec (L.mulVec (ψ i))`
  let x : Fin t → Fin 5 → ℂ := fun i => L.mulVec (ψ i)
  have hψ_eq : ∀ i : Fin t, ψ i = hankelEmbed24.mulVec (x i) := by
    have hsum_perp : ∑ i : Fin t, pureProj (P_perp.mulVec (ψ i)) = 0 := by
      have h1 : P_perp * (∑ i : Fin t, pureProj (ψ i)) * P_perpᴴ =
          ∑ i : Fin t, pureProj (P_perp.mulVec (ψ i)) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => mul_pureProj_mul_conjTranspose P_perp (ψ i)
      rw [← hEq, hP_zero] at h1
      exact h1.symm
    intro i
    have hnorm0 : ∑ q : Fin 2 × Fin 4, Complex.normSq ((P_perp.mulVec (ψ i)) q) = 0 := by
      have hall0 : ∑ j : Fin t, ∑ q : Fin 2 × Fin 4,
          Complex.normSq ((P_perp.mulVec (ψ j)) q) = 0 := by
        have htr := congrArg (fun M => M.trace.re) hsum_perp
        simp only [Matrix.trace_zero, Complex.zero_re, Matrix.trace_sum, Complex.re_sum] at htr
        have htr_eq : ∀ j : Fin t, (pureProj (P_perp.mulVec (ψ j))).trace.re =
            ∑ q : Fin 2 × Fin 4, Complex.normSq ((P_perp.mulVec (ψ j)) q) := by
          intro j
          rw [pureProj_trace]
          simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun q _ => by
            rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simpa [htr_eq] using htr
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _).mp hall0 i (Finset.mem_univ i)
    have hPψ : P_perp.mulVec (ψ i) = 0 := by
      ext q
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        Complex.normSq_nonneg _).mp hnorm0 q (Finset.mem_univ q))
    dsimp [P_perp] at hPψ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hPψ
    exact hPψ
  -- Pull `singhTwoByFourState = ∑ i, pureProj (ψ i)` back by `L` to `singhHankelGram = ∑ i, pureProj (x i)`
  have hGram_sum : singhHankelGram = ∑ i : Fin t, pureProj (x i) := by
    have hL : L * singhTwoByFourState * Lᴴ = singhHankelGram := by
      unfold singhTwoByFourState
      calc L * (hankelEmbed24 * singhHankelGram * hankelEmbed24ᴴ) * Lᴴ
          = (L * hankelEmbed24) * singhHankelGram * (L * hankelEmbed24)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = singhHankelGram := by
            dsimp [L]
            rw [hankelLeftInv24_mul_hankelEmbed24, Matrix.one_mul,
              Matrix.conjTranspose_one, Matrix.mul_one]
    rw [← hL, hEq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => mul_pureProj_mul_conjTranspose L (ψ i)
  -- Pair `singhHankelGram = ∑ i, pureProj (x i)` against `singhKernelQuadForm`!
  let J : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.diagonal ![(1 : ℂ), -2, 82, -18, 1]
  have htr_zero : (J * singhHankelGram).trace.re = 0 := by
    simp [J, singhHankelGram, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_five]
    norm_num
  have htr_sum : (J * singhHankelGram).trace.re =
      ∑ i : Fin t, singhKernelQuadForm (x i) := by
    rw [hGram_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [J, pureProj, singhKernelQuadForm, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.one_re, Complex.one_im, Complex.normSq_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    norm_num
    ring
  have hnn_all : ∀ i : Fin t, 0 ≤ singhKernelQuadForm (x i) := by
    intro i
    by_cases hxi : x i = 0
    · simp [singhKernelQuadForm, hxi]
    · obtain ⟨a₀, a₁, a₂, hne, hker⟩ :=
        (hasSchurPullbackSRTwo_iff_exists_aliceKernelMatrix
          monomialCounterexampleCoupling (ψ i)).mp (hSR i)
      rw [hψ_eq i] at hker
      exact le_of_lt (singhKernelQuadForm_pos_of_aliceKernel_monomialCounterexample hne hxi hker)
  have hall_zero : ∀ i : Fin t, x i = 0 := by
    intro i
    by_contra hxi
    obtain ⟨a₀, a₁, a₂, hne, hker⟩ :=
      (hasSchurPullbackSRTwo_iff_exists_aliceKernelMatrix
        monomialCounterexampleCoupling (ψ i)).mp (hSR i)
    rw [hψ_eq i] at hker
    have hpos := singhKernelQuadForm_pos_of_aliceKernel_monomialCounterexample hne hxi hker
    have hzero_i : singhKernelQuadForm (x i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn_all j).mp
        (htr_sum.symm.trans htr_zero) i (Finset.mem_univ i)
    linarith
  have hG00 : singhHankelGram 0 0 = 0 := by
    rw [hGram_sum]
    simp [hall_zero]
  have hG00_one : singhHankelGram 0 0 = 1 := rfl
  exact one_ne_zero (hG00_one.symm.trans hG00)

/-- **Disproof of Unrestricted `2 ⊗ 4` Schur-Graph Dilation**:
it is **false** that `InSchmidtCone 2 (schurGraphDilate D τ)` holds for every
`D : Fin 2 → M_4(ℂ)` and every `2 ⊗ 4` `IsPPT` operator `τ`. -/
theorem not_forall_isPPT_twoByFour_schurGraphDilate_inSchmidtCone_two :
    ¬ (∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
        (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
        IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ)) := by
  intro hall
  exact not_inSchmidtCone_two_schurGraphDilate_monomialCounterexample
    (hall monomialCounterexampleCoupling singhTwoByFourState isPPT_singhTwoByFourState)

/-- **Existence of Non-Decomposable Operators in Unrestricted `InAliceKernelDualCone D`**:
there exists an explicit rational coupling `D` (`monomialCounterexampleCoupling`) and a Hermitian
`2 ⊗ 4` operator `C ∈ InAliceKernelDualCone D` that does **not** decompose as
`C = P + partialTransposeB Q` (`P, Q ≥ 0`). -/
theorem exists_inAliceKernelDualCone_not_decomposable :
    ∃ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (C : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      InAliceKernelDualCone D C ∧
      ¬ (∃ P Q : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          P.PosSemidef ∧ Q.PosSemidef ∧ C = P + partialTransposeB Q) := by
  by_contra hnot
  push Not at hnot
  apply not_inSchmidtCone_two_schurGraphDilate_monomialCounterexample
  exact (forall_isPPT_schurGraphDilate_inSchmidtCone_two_iff_aliceKernelDualCone_decomposable
    monomialCounterexampleCoupling).mpr (hnot monomialCounterexampleCoupling)
    singhTwoByFourState isPPT_singhTwoByFourState

/-! ### Section 3: Full-rank perturbation refutes the unrestricted-rank `IsPPTCompatSchurCoupling` reduction -/

theorem not_isSeparable_singhTwoByFourState : ¬ IsSeparable singhTwoByFourState := fun hsep =>
  not_inSchmidtCone_two_schurGraphDilate_monomialCounterexample
    (inSchmidtCone_two_schurGraphDilate_of_isSeparable monomialCounterexampleCoupling hsep)

private theorem isPPT_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    IsPPT (1 : Matrix (m × n) (m × n) ℂ) := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  have hpt : partialTransposeB (1 : Matrix (m × n) (m × n) ℂ) = 1 := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp [partialTransposeB, Matrix.one_apply, Prod.mk.injEq, eq_comm]
  rw [hpt]
  exact Matrix.PosSemidef.one

private theorem isPPT_smul_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPPT ((ε : ℂ) • ρ) := by
  refine ⟨hρ.1.smul (Complex.nonneg_iff.mpr ⟨by simpa using hε, by simp⟩), ?_⟩
  have hpt : partialTransposeB ((ε : ℂ) • ρ) = (ε : ℂ) • partialTransposeB ρ := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩; simp [partialTransposeB]
  rw [hpt]
  exact hρ.2.smul (Complex.nonneg_iff.mpr ⟨by simpa using hε, by simp⟩)

private theorem not_hasOperatorRankAtMost_four_of_strictPos {Q : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hQ : ∀ v : Fin 2 × Fin 4 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ Q.mulVec v).re) :
    ¬ HasOperatorRankAtMost 4 Q := by
  rintro ⟨u, v, hQeq⟩
  let f : (Fin 2 × Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun x a => ∑ j : Fin 2 × Fin 4, star (v a j) * x j
      map_add' := fun x y => by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hlt : Module.finrank ℂ (Fin 4 → ℂ) < Module.finrank ℂ (Fin 2 × Fin 4 → ℂ) := by
    simp [Fintype.card_prod]
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hx_ker
  have hmul : Q.mulVec x = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hQeq i, Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha := congrFun hx_ker a
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ha
    calc (∑ j : Fin 2 × Fin 4, u a i * star (v a j) * x j)
        = u a i * ∑ j : Fin 2 × Fin 4, star (v a j) * x j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [ha, mul_zero]
  have hzero : (star x ⬝ᵥ Q.mulVec x).re = 0 := by simp [hmul]
  exact (hQ x hx_ne).ne' hzero

private lemma hermitian_dotProduct_mulVec_im {α : Type*} [Fintype α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (ψ : α → ℂ) :
    (star ψ ⬝ᵥ H.mulVec ψ).im = 0 := by
  have hconj : star (star ψ ⬝ᵥ H.mulVec ψ) = star ψ ⬝ᵥ H.mulVec ψ := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : star (H i j) = H j i := congrFun (congrFun hH.eq j) i
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

private theorem posSemidef_fromBlocks_diag_shift
    (P : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ) (hP : P.IsHermitian)
    {ε : ℝ} (hε : 0 < ε)
    (hA_lb : ∀ x : Fin 2 × Fin 4 → ℂ,
      ε * (∑ q : Fin 2 × Fin 4, Complex.normSq (x q)) ≤
        (∑ q₁ : Fin 2 × Fin 4, star (x q₁) *
          ∑ q₂ : Fin 2 × Fin 4, P (q₁.1.castSucc, q₁.2) (q₂.1.castSucc, q₂.2) * x q₂).re) :
    let B : Matrix (Fin 2 × Fin 4) (Fin 4) ℂ := fun q c => P (q.1.castSucc, q.2) (2, c)
    let C : Matrix (Fin 4) (Fin 4) ℂ := fun b c => P (2, b) (2, c)
    let M_B : ℝ := ∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, Complex.normSq (B q c)
    let M_C : ℝ := ∑ b : Fin 4, ∑ c : Fin 4, Complex.normSq (C b c)
    let R : ℝ := 4 * M_B / ε + 4 * M_C + 1
    Matrix.PosSemidef (Matrix.of fun p₁ p₂ : Fin 3 × Fin 4 =>
      P p₁ p₂ + if p₁.1 = 2 ∧ p₂.1 = 2 then (if p₁.2 = p₂.2 then (R : ℂ) else 0) else 0) := by
  intro B C M_B M_C R
  let Q : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ := Matrix.of fun p₁ p₂ =>
    P p₁ p₂ + if p₁.1 = 2 ∧ p₂.1 = 2 then (if p₁.2 = p₂.2 then (R : ℂ) else 0) else 0
  change Matrix.PosSemidef Q
  have hQ_herm : Q.IsHermitian := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    rw [Matrix.conjTranspose_apply]
    dsimp only [Q, Matrix.of_apply]
    rw [star_add]
    have hPij : star (P (i₂, b₂) (i₁, b₁)) = P (i₁, b₁) (i₂, b₂) :=
      congrFun (congrFun hP.eq (i₁, b₁)) (i₂, b₂)
    rw [hPij]
    by_cases h1 : i₁ = 2 <;> by_cases h2 : i₂ = 2 <;> by_cases hb : b₁ = b₂ <;>
      simp [h1, h2, hb, eq_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ_herm, fun ψ => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hermitian_dotProduct_mulVec_im hQ_herm ψ).symm⟩
  let x : Fin 2 × Fin 4 → ℂ := fun q => ψ (q.1.castSucc, q.2)
  let y : Fin 4 → ℂ := fun b => ψ (2, b)
  have hB_symm : ∀ (q : Fin 2 × Fin 4) (c : Fin 4),
      P (2, c) (q.1.castSucc, q.2) = star (B q c) := fun q c =>
    (congrFun (congrFun hP.eq (2, c)) (q.1.castSucc, q.2)).symm
  have hsum_34 : ∀ f : Fin 3 × Fin 4 → ℂ,
      (∑ p : Fin 3 × Fin 4, f p) =
        (∑ q : Fin 2 × Fin 4, f (q.1.castSucc, q.2)) + ∑ b : Fin 4, f (2, b) := by
    intro f
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.castSucc_zero, Fin.castSucc_one]
  have hquad_split :
      (star ψ ⬝ᵥ Q.mulVec ψ).re =
        (∑ q₁ : Fin 2 × Fin 4, star (x q₁) *
          ∑ q₂ : Fin 2 × Fin 4, P (q₁.1.castSucc, q₁.2) (q₂.1.castSucc, q₂.2) * x q₂).re +
          2 * (∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, (star (x q) * B q c * y c).re) +
          (∑ b : Fin 4, ∑ c : Fin 4, (star (y b) * C b c * y c).re) +
          R * ∑ b : Fin 4, Complex.normSq (y b) := by
    have h1 : (∑ q₁ : Fin 2 × Fin 4,
        (star (ψ (q₁.1.castSucc, q₁.2)) *
          ((∑ q₂ : Fin 2 × Fin 4, Q (q₁.1.castSucc, q₁.2) (q₂.1.castSucc, q₂.2) *
              ψ (q₂.1.castSucc, q₂.2)) +
           ∑ c : Fin 4, Q (q₁.1.castSucc, q₁.2) (2, c) * ψ (2, c))).re) =
        (∑ q₁ : Fin 2 × Fin 4, star (x q₁) *
          ∑ q₂ : Fin 2 × Fin 4, P (q₁.1.castSucc, q₁.2) (q₂.1.castSucc, q₂.2) * x q₂).re +
        (∑ q₁ : Fin 2 × Fin 4, ∑ c : Fin 4, (star (x q₁) * B q₁ c * y c).re) := by
      rw [Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [mul_add, Complex.add_re]
      congr 1
      · refine congrArg Complex.re (congrArg (star (x q₁) * ·) ?_)
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        simp only [Q, Matrix.of_apply, castSucc_ne_two, false_and, ↓reduceIte, add_zero, x]
      · rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Q, Matrix.of_apply, castSucc_ne_two, false_and, ↓reduceIte, add_zero, B, x, y,
          mul_assoc]
    have hcross : (∑ b : Fin 4, (star (ψ (2, b)) *
        ∑ q : Fin 2 × Fin 4, Q (2, b) (q.1.castSucc, q.2) * ψ (q.1.castSucc, q.2)).re) =
        ∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, (star (x q) * B q c * y c).re := by
      simp_rw [Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => ?_
      simp only [Q, Matrix.of_apply, castSucc_ne_two, and_false, ↓reduceIte, add_zero, hB_symm]
      change (star (y c) * (star (B q c) * x q)).re = (star (x q) * B q c * y c).re
      rw [← Complex.conj_re (star (y c) * (star (B q c) * x q))]
      simp [mul_comm, mul_assoc, mul_left_comm]
    have hdiag : (∑ b : Fin 4, (star (ψ (2, b)) *
        ∑ c : Fin 4, Q (2, b) (2, c) * ψ (2, c)).re) =
        (∑ b : Fin 4, ∑ c : Fin 4, (star (y b) * C b c * y c).re) +
        R * ∑ b : Fin 4, Complex.normSq (y b) := by
      have hsplit : ∀ b : Fin 4, (star (ψ (2, b)) *
          ∑ c : Fin 4, Q (2, b) (2, c) * ψ (2, c)).re =
          (∑ c : Fin 4, (star (y b) * C b c * y c).re) + R * Complex.normSq (y b) := by
        intro b
        rw [Finset.mul_sum, Complex.re_sum]
        have hsub : (∑ c : Fin 4, (star (ψ (2, b)) * (Q (2, b) (2, c) * ψ (2, c))).re) =
            ∑ c : Fin 4, ((star (y b) * C b c * y c).re +
              if b = c then R * Complex.normSq (y b) else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [Q, Matrix.of_apply, ↓reduceIte, and_self, C, y]
          by_cases hbc : b = c
          · subst hbc
            simp only [↓reduceIte]
            have hmul_eq : star (y b) * ((P (2, b) (2, b) + (R : ℂ)) * y b) =
                star (y b) * P (2, b) (2, b) * y b +
                ((R * Complex.normSq (y b) : ℝ) : ℂ) := by
              rw [add_mul, mul_add, Complex.ofReal_mul]
              congr 1
              · ring
              · rw [Complex.star_def, ← mul_assoc, mul_comm ((starRingEnd ℂ) (y b)) (R : ℂ),
                  mul_assoc, mul_comm ((starRingEnd ℂ) (y b)) (y b), Complex.mul_conj]
            rw [hmul_eq, Complex.add_re, Complex.ofReal_re]
          · simp [hbc, mul_assoc]
        rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp [Finset.mem_univ]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : (∑ b : Fin 4,
        (star (ψ (2, b)) *
          ((∑ q : Fin 2 × Fin 4, Q (2, b) (q.1.castSucc, q.2) * ψ (q.1.castSucc, q.2)) +
           ∑ c : Fin 4, Q (2, b) (2, c) * ψ (2, c))).re) =
        (∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, (star (x q) * B q c * y c).re) +
        (∑ b : Fin 4, ∑ c : Fin 4, (star (y b) * C b c * y c).re) +
        R * ∑ b : Fin 4, Complex.normSq (y b) := by
      have h2sum : (∑ b : Fin 4, (star (ψ (2, b)) *
          ((∑ q : Fin 2 × Fin 4, Q (2, b) (q.1.castSucc, q.2) * ψ (q.1.castSucc, q.2)) +
           ∑ c : Fin 4, Q (2, b) (2, c) * ψ (2, c))).re) =
          (∑ b : Fin 4, (star (ψ (2, b)) *
            ∑ q : Fin 2 × Fin 4, Q (2, b) (q.1.castSucc, q.2) * ψ (q.1.castSucc, q.2)).re) +
          (∑ b : Fin 4, (star (ψ (2, b)) *
            ∑ c : Fin 4, Q (2, b) (2, c) * ψ (2, c)).re) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by rw [mul_add, Complex.add_re]
      rw [h2sum, hcross, hdiag]
      ring
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hsum_34, Complex.add_re, Complex.re_sum]
    rw [h1, h2, Complex.re_sum]
    ring
  rw [hquad_split]
  have hB_bound : 0 ≤ ε * (∑ q : Fin 2 × Fin 4, Complex.normSq (x q)) +
      2 * (∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, (star (x q) * B q c * y c).re) +
      (4 * M_B / ε) * (∑ c : Fin 4, Complex.normSq (y c)) := by
    have hptwise : ∀ (q : Fin 2 × Fin 4) (c : Fin 4),
        0 ≤ (ε / 4) * Complex.normSq (x q) + 2 * (star (x q) * B q c * y c).re +
          (4 / ε) * Complex.normSq (B q c) * Complex.normSq (y c) := by
      intro q c
      have hsq : 0 ≤ (4 / ε) * Complex.normSq (((ε / 2 : ℝ) : ℂ) * x q + ((2 : ℝ) : ℂ) * B q c * y c) :=
        mul_nonneg (by positivity) (Complex.normSq_nonneg _)
      have hid : (4 / ε) * Complex.normSq (((ε / 2 : ℝ) : ℂ) * x q + ((2 : ℝ) : ℂ) * B q c * y c) =
          ε * Complex.normSq (x q) + 8 * (star (x q) * B q c * y c).re +
            (16 / ε) * Complex.normSq (B q c) * Complex.normSq (y c) := by
        have hid1 : Complex.normSq (((ε / 2 : ℝ) : ℂ) * x q + ((2 : ℝ) : ℂ) * B q c * y c) =
            (ε / 2) * (ε / 2) * Complex.normSq (x q) +
            2 * ε * (star (x q) * B q c * y c).re +
            4 * Complex.normSq (B q c) * Complex.normSq (y c) := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          ring
        rw [hid1]
        field_simp [ne_of_gt hε]
        ring
      have h4 : 0 ≤ 4 * ((ε / 4) * Complex.normSq (x q) + 2 * (star (x q) * B q c * y c).re +
          (4 / ε) * Complex.normSq (B q c) * Complex.normSq (y c)) := by
        have heq : 4 * ((ε / 4) * Complex.normSq (x q) + 2 * (star (x q) * B q c * y c).re +
            (4 / ε) * Complex.normSq (B q c) * Complex.normSq (y c)) =
            (4 / ε) * Complex.normSq (((ε / 2 : ℝ) : ℂ) * x q + ((2 : ℝ) : ℂ) * B q c * y c) := by
          rw [hid]; ring
        rw [heq]; exact hsq
      linarith
    have hsum := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) =>
      Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hptwise q c
    have h1 : (∑ q : Fin 2 × Fin 4, ∑ _c : Fin 4, (ε / 4) * Complex.normSq (x q)) =
        ε * ∑ q : Fin 2 × Fin 4, Complex.normSq (x q) := by
      refine (Finset.sum_congr rfl fun q _ => ?_).trans (Finset.mul_sum _ _ _).symm
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have h2 : (∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, (4 / ε) * Complex.normSq (B q c) * Complex.normSq (y c)) ≤
        (4 * M_B / ε) * ∑ c : Fin 4, Complex.normSq (y c) := by
      rw [Finset.sum_comm]
      have hsub : ∀ c : Fin 4,
          (∑ q : Fin 2 × Fin 4, (4 / ε) * Complex.normSq (B q c) * Complex.normSq (y c)) ≤
          (4 * M_B / ε) * Complex.normSq (y c) := by
        intro c
        have hle : (∑ q : Fin 2 × Fin 4, Complex.normSq (B q c)) ≤ M_B := by
          have hle' : (∑ q : Fin 2 × Fin 4, Complex.normSq (B q c)) ≤
              ∑ d : Fin 4, ∑ q : Fin 2 × Fin 4, Complex.normSq (B q d) :=
            Finset.single_le_sum (f := fun d => ∑ q : Fin 2 × Fin 4, Complex.normSq (B q d))
              (fun d _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _)
              (Finset.mem_univ c)
          rw [Finset.sum_comm] at hle'
          exact hle'
        calc (∑ q : Fin 2 × Fin 4, (4 / ε) * Complex.normSq (B q c) * Complex.normSq (y c))
            = (4 / ε) * (∑ q : Fin 2 × Fin 4, Complex.normSq (B q c)) * Complex.normSq (y c) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (4 / ε) * M_B * Complex.normSq (y c) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
                  (Complex.normSq_nonneg _)
          _ = (4 * M_B / ε) * Complex.normSq (y c) := by ring
      calc (∑ c : Fin 4, ∑ q : Fin 2 × Fin 4, (4 / ε) * Complex.normSq (B q c) * Complex.normSq (y c))
          ≤ ∑ c : Fin 4, (4 * M_B / ε) * Complex.normSq (y c) := Finset.sum_le_sum fun c _ => hsub c
        _ = (4 * M_B / ε) * ∑ c : Fin 4, Complex.normSq (y c) := by rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib] at hsum
    rw [h1] at hsum
    have hmul2 : (∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, 2 * (star (x q) * B q c * y c).re) =
        2 * ∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, (star (x q) * B q c * y c).re := by
      simp_rw [← Finset.mul_sum]
    rw [hmul2] at hsum
    linarith
  have hC_bound : 0 ≤ (∑ b : Fin 4, ∑ c : Fin 4, (star (y b) * C b c * y c).re) +
      (4 * M_C + 1) * ∑ b : Fin 4, Complex.normSq (y b) := by
    have hptwise : ∀ (b c : Fin 4),
        0 ≤ (1 / 4 : ℝ) * Complex.normSq (y b) + (star (y b) * C b c * y c).re +
          Complex.normSq (C b c) * Complex.normSq (y c) := by
      intro b c
      have hsq : 0 ≤ Complex.normSq ((1 / 2 : ℂ) * y b + C b c * y c) :=
        Complex.normSq_nonneg _
      have hid : Complex.normSq ((1 / 2 : ℂ) * y b + C b c * y c) =
          (1 / 4 : ℝ) * Complex.normSq (y b) + (star (y b) * C b c * y c).re +
            Complex.normSq (C b c) * Complex.normSq (y c) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
          Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      linarith
    have hsum := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) =>
      Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hptwise b c
    have h1 : (∑ b : Fin 4, ∑ _c : Fin 4, (1 / 4 : ℝ) * Complex.normSq (y b)) =
        ∑ b : Fin 4, Complex.normSq (y b) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ b : Fin 4, ∑ c : Fin 4, Complex.normSq (C b c) * Complex.normSq (y c)) ≤
        M_C * ∑ c : Fin 4, Complex.normSq (y c) := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun c _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      have hle' : (∑ b : Fin 4, Complex.normSq (C b c)) ≤
          ∑ d : Fin 4, ∑ b : Fin 4, Complex.normSq (C b d) :=
        Finset.single_le_sum (f := fun d => ∑ b : Fin 4, Complex.normSq (C b d))
          (fun d _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ c)
      rw [Finset.sum_comm] at hle'
      exact hle'
    have hMC_nn : 0 ≤ M_C := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      Complex.normSq_nonneg _
    have hy_nn : 0 ≤ ∑ b : Fin 4, Complex.normSq (y b) :=
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
    simp only [Finset.sum_add_distrib] at hsum
    rw [h1] at hsum
    have h3 : M_C * ∑ b : Fin 4, Complex.normSq (y b) ≤
        (4 * M_C) * ∑ b : Fin 4, Complex.normSq (y b) := by
      nlinarith
    linarith
  have hA := hA_lb x
  have hR_eq : R * ∑ b : Fin 4, Complex.normSq (y b) =
      (4 * M_B / ε) * ∑ c : Fin 4, Complex.normSq (y c) +
      (4 * M_C + 1) * ∑ b : Fin 4, Complex.normSq (y b) := by
    dsimp [R]; ring
  linarith

private theorem isPPTCompatSchurCoupling_of_strictPosPT
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hτ : IsPPT τ)
    {ε : ℝ} (hε : 0 < ε)
    (hPT_lb : ∀ x : Fin 2 × Fin 4 → ℂ,
      ε * (∑ q : Fin 2 × Fin 4, Complex.normSq (x q)) ≤
        (star x ⬝ᵥ (partialTransposeB τ).mulVec x).re) :
    IsPPTCompatSchurCoupling D τ := by
  let ρ₀ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ := schurGraphDilate D τ
  have hρ₀_psd : ρ₀.PosSemidef := by
    unfold ρ₀ schurGraphDilate
    exact hτ.1.mul_mul_conjTranspose_same (schurGraphMatrix D)
  have hPT₀_herm : (partialTransposeB ρ₀).IsHermitian := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    exact congrFun (congrFun hρ₀_psd.1.eq (i₁, b₂)) (i₂, b₁)
  have hA_lb : ∀ x : Fin 2 × Fin 4 → ℂ,
      ε * (∑ q : Fin 2 × Fin 4, Complex.normSq (x q)) ≤
        (∑ q₁ : Fin 2 × Fin 4, star (x q₁) *
          ∑ q₂ : Fin 2 × Fin 4,
            partialTransposeB ρ₀ (q₁.1.castSucc, q₁.2) (q₂.1.castSucc, q₂.2) * x q₂).re := by
    intro x
    have hτ_eq : ∀ q₁ q₂ : Fin 2 × Fin 4,
        partialTransposeB ρ₀ (q₁.1.castSucc, q₁.2) (q₂.1.castSucc, q₂.2) =
          partialTransposeB τ q₁ q₂ := by
      intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
      exact congrFun (congrFun (schurGraphDilate_submatrix_splitEquiv34 D τ)
        (Sum.inl (i₁, b₂))) (Sum.inl (i₂, b₁))
    have hsum_eq : (∑ q₁ : Fin 2 × Fin 4, star (x q₁) *
          ∑ q₂ : Fin 2 × Fin 4,
            partialTransposeB ρ₀ (q₁.1.castSucc, q₁.2) (q₂.1.castSucc, q₂.2) * x q₂) =
        star x ⬝ᵥ (partialTransposeB τ).mulVec x := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      refine congrArg (star (x q₁) * ·) ?_
      refine Finset.sum_congr rfl fun q₂ _ => by rw [hτ_eq]
    rw [hsum_eq]
    exact hPT_lb x
  let B_PT : Matrix (Fin 2 × Fin 4) (Fin 4) ℂ :=
    fun q c => partialTransposeB ρ₀ (q.1.castSucc, q.2) (2, c)
  let C_PT : Matrix (Fin 4) (Fin 4) ℂ :=
    fun b c => partialTransposeB ρ₀ (2, b) (2, c)
  let M_B : ℝ := ∑ q : Fin 2 × Fin 4, ∑ c : Fin 4, Complex.normSq (B_PT q c)
  let M_C : ℝ := ∑ b : Fin 4, ∑ c : Fin 4, Complex.normSq (C_PT b c)
  let R : ℝ := 4 * M_B / ε + 4 * M_C + 1
  have hR_nn : 0 ≤ R := by
    have hMB : 0 ≤ M_B := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun c _ =>
      Complex.normSq_nonneg _
    have hMC : 0 ≤ M_C := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      Complex.normSq_nonneg _
    positivity
  let Δ : Matrix (Fin 4) (Fin 4) ℂ := (R : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hΔ_psd : Δ.PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simpa using hR_nn, by simp⟩)
  refine ⟨Δ, hΔ_psd, hρ₀_psd.add (inSchmidtCone_posSemidef (inSchmidtCone_two_aliceLastCorner34 hΔ_psd)), ?_⟩
  have hPT_eq : partialTransposeB (ρ₀ + aliceLastCorner34 Δ) =
      fun p₁ p₂ : Fin 3 × Fin 4 =>
        partialTransposeB ρ₀ p₁ p₂ +
          if p₁.1 = 2 ∧ p₂.1 = 2 then (if p₁.2 = p₂.2 then (R : ℂ) else 0) else 0 := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [partialTransposeB, Matrix.add_apply, aliceLastCorner34_apply, Δ,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  rw [hPT_eq]
  exact posSemidef_fromBlocks_diag_shift (partialTransposeB ρ₀) hPT₀_herm hε hA_lb

private lemma isPPT_add_smul_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {σ : Matrix (m × n) (m × n) ℂ} (hσ : IsPPT σ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsPPT (σ + (ε : ℂ) • (1 : Matrix (m × n) (m × n) ℂ)) := by
  have h1 : ((ε : ℂ) • (1 : Matrix (m × n) (m × n) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simpa using hε, by simp⟩)
  refine ⟨hσ.1.add h1, ?_⟩
  have hpt : partialTransposeB (σ + (ε : ℂ) • (1 : Matrix (m × n) (m × n) ℂ)) =
      partialTransposeB σ + (ε : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [partialTransposeB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq, eq_comm]
  rw [hpt]
  exact hσ.2.add h1

private lemma strictPos_add_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℂ} (hQ : Q.PosSemidef) {ε : ℝ} (x : α → ℂ) :
    ε * (∑ q : α, Complex.normSq (x q)) ≤
      (star x ⬝ᵥ (Q + (ε : ℂ) • (1 : Matrix α α ℂ)).mulVec x).re := by
  have h0 : 0 ≤ (star x ⬝ᵥ Q.mulVec x).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 x)).1
  have h1 : (star x ⬝ᵥ ((ε : ℂ) • (1 : Matrix α α ℂ)).mulVec x).re =
      ε * ∑ q : α, Complex.normSq (x q) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show star (x q) * ((ε : ℂ) * x q) = ((ε * Complex.normSq (x q) : ℝ) : ℂ) by
      rw [Complex.star_def, ← mul_assoc, mul_comm ((starRingEnd ℂ) (x q)) (ε : ℂ),
        mul_assoc, mul_comm ((starRingEnd ℂ) (x q)) (x q), Complex.mul_conj, Complex.ofReal_mul]]
    rw [Complex.ofReal_re]
  have hadd : (star x ⬝ᵥ (Q + (ε : ℂ) • (1 : Matrix α α ℂ)).mulVec x).re =
      (star x ⬝ᵥ Q.mulVec x).re +
        (star x ⬝ᵥ ((ε : ℂ) • (1 : Matrix α α ℂ)).mulVec x).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  linarith

/-- **Full-Rank Perturbation Refutes the Unrestricted-Rank `IsPPTCompatSchurCoupling` Reduction**:
even restricting `(D, τ)` to `IsPPTCompatSchurCoupling D τ` (with `¬ IsSeparable τ`,
`rank(τ) > 4`, and `rank(τ^{T_B}) > 4`) is **insufficient** to force
`InSchmidtCone 2 (schurGraphDilate D τ)`: for small `ε > 0`, `τ_ε = singhTwoByFourState + ε • 1`
is `IsPPT`, entangled, full-rank `(8, 8)`, and satisfies `IsPPTCompatSchurCoupling` with
`monomialCounterexampleCoupling` (via `Δ = R • 1`), yet `schurGraphDilate D_bad τ_ε ∉ InSchmidtCone 2`. -/
theorem not_forall_isPPTCompat_twoByFour_schurGraphDilate_inSchmidtCone_two :
    ¬ (∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
        (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
        IsPPT τ → IsPPTCompatSchurCoupling D τ →
        ¬ IsSeparable τ →
        ¬ HasOperatorRankAtMost 4 τ →
        ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
        InSchmidtCone 2 (schurGraphDilate D τ)) := by
  intro hall
  let dilMap : ℝ → ((Fin 3 × Fin 4) × (Fin 3 × Fin 4) → ℂ) := fun ε =>
    toFlat (schurGraphDilate monomialCounterexampleCoupling
      (singhTwoByFourState + (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)))
  have hcont_dil : Continuous dilMap := by
    refine continuous_pi fun ⟨p₁, p₂⟩ => ?_
    let S := schurGraphMatrix monomialCounterexampleCoupling
    have hval : (fun ε : ℝ => dilMap ε (p₁, p₂)) = fun ε : ℝ =>
        ∑ q₂ : Fin 2 × Fin 4, ∑ q₁ : Fin 2 × Fin 4,
          S p₁ q₁ * (singhTwoByFourState q₁ q₂ +
            if q₁ = q₂ then (ε : ℂ) else 0) * star (S p₂ q₂) := by
      ext ε
      simp only [dilMap, toFlat, schurGraphDilate, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_mul, S]
    rw [hval]
    refine continuous_finsetSum _ fun q₂ _ => continuous_finsetSum _ fun q₁ _ => ?_
    refine Continuous.mul ?_ continuous_const
    refine Continuous.mul continuous_const ?_
    refine Continuous.add continuous_const ?_
    by_cases hq : q₁ = q₂
    · simp [hq]; exact Complex.continuous_ofReal
    · simp [hq]; exact continuous_const
  have hclosed_dil : IsClosed (dilMap ⁻¹' (toFlat ''
      {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ})) :=
    (isClosed_inSchmidtConeFlat 2).preimage hcont_dil
  have h0_dil : (0 : ℝ) ∉ dilMap ⁻¹' (toFlat ''
      {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ}) := by
    rintro ⟨ρ, hρ, hEq⟩
    have h1 : schurGraphDilate monomialCounterexampleCoupling singhTwoByFourState = ρ :=
      toFlat_injective (by simpa [dilMap] using hEq.symm)
    exact not_inSchmidtCone_two_schurGraphDilate_monomialCounterexample (h1 ▸ hρ)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hclosed_dil.isOpen_compl 0 h0_dil
  let sepMap : ℝ → ((Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ) := fun ε =>
    toFlat (singhTwoByFourState + (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ))
  have hcont_sep : Continuous sepMap := by
    refine continuous_pi fun ⟨q₁, q₂⟩ => ?_
    have hval : (fun ε : ℝ => sepMap ε (q₁, q₂)) = fun ε : ℝ =>
        singhTwoByFourState q₁ q₂ + if q₁ = q₂ then (ε : ℂ) else 0 := by
      ext ε
      simp only [sepMap, toFlat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [hval]
    refine Continuous.add continuous_const ?_
    by_cases hq : q₁ = q₂
    · simp [hq]; exact Complex.continuous_ofReal
    · simp [hq]; exact continuous_const
  have hclosed_sep : IsClosed (sepMap ⁻¹' (toFlat ''
      {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ | IsSeparable τ})) :=
    (isClosed_inSchmidtConeFlat 1).preimage hcont_sep
  have h0_sep : (0 : ℝ) ∉ sepMap ⁻¹' (toFlat ''
      {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ | IsSeparable τ}) := by
    rintro ⟨τ, hτ, hEq⟩
    have h1 : singhTwoByFourState = τ :=
      toFlat_injective (by simpa [sepMap] using hEq.symm)
    exact not_isSeparable_singhTwoByFourState (h1 ▸ hτ)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hclosed_sep.isOpen_compl 0 h0_sep
  let ε : ℝ := min δ₁ δ₂ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_d1 : dist ε 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)
  have hε_d2 : dist ε 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
  let τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    singhTwoByFourState + (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
  have hτ_PPT : IsPPT τ := isPPT_add_smul_one isPPT_singhTwoByFourState (le_of_lt hε_pos)
  have hτ_lb : ∀ x : Fin 2 × Fin 4 → ℂ,
      ε * (∑ q : Fin 2 × Fin 4, Complex.normSq (x q)) ≤ (star x ⬝ᵥ τ.mulVec x).re :=
    fun x => strictPos_add_smul_one isPPT_singhTwoByFourState.1 x
  have hτPT_lb : ∀ x : Fin 2 × Fin 4 → ℂ,
      ε * (∑ q : Fin 2 × Fin 4, Complex.normSq (x q)) ≤
        (star x ⬝ᵥ (partialTransposeB τ).mulVec x).re := by
    intro x
    have hpt : partialTransposeB τ = partialTransposeB singhTwoByFourState +
        (ε : ℂ) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) := by
      ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
      simp only [τ, partialTransposeB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq, eq_comm]
    rw [hpt]
    exact strictPos_add_smul_one isPPT_singhTwoByFourState.2 x
  have hCompat : IsPPTCompatSchurCoupling monomialCounterexampleCoupling τ :=
    isPPTCompatSchurCoupling_of_strictPosPT monomialCounterexampleCoupling hτ_PPT hε_pos hτPT_lb
  have hnot_sep : ¬ IsSeparable τ := fun hsep => hδ₂ hε_d2 ⟨τ, hsep, rfl⟩
  have hr4 : ¬ HasOperatorRankAtMost 4 τ := by
    refine not_hasOperatorRankAtMost_four_of_strictPos fun v hv => ?_
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, v q₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hv (funext hno)
    have hsum_pos : 0 < ∑ q : Fin 2 × Fin 4, Complex.normSq (v q) :=
      Finset.sum_pos' (fun q _ => Complex.normSq_nonneg _)
        ⟨q₀, Finset.mem_univ q₀, Complex.normSq_pos.mpr hq₀⟩
    exact lt_of_lt_of_le (mul_pos hε_pos hsum_pos) (hτ_lb v)
  have hpt4 : ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) := by
    refine not_hasOperatorRankAtMost_four_of_strictPos fun v hv => ?_
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, v q₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hv (funext hno)
    have hsum_pos : 0 < ∑ q : Fin 2 × Fin 4, Complex.normSq (v q) :=
      Finset.sum_pos' (fun q _ => Complex.normSq_nonneg _)
        ⟨q₀, Finset.mem_univ q₀, Complex.normSq_pos.mpr hq₀⟩
    exact lt_of_lt_of_le (mul_pos hε_pos hsum_pos) (hτPT_lb v)
  have hcone := hall monomialCounterexampleCoupling τ hτ_PPT hCompat hnot_sep hr4 hpt4
  exact hδ₁ hε_d1 ⟨schurGraphDilate monomialCounterexampleCoupling τ, hcone, rfl⟩

end TruthMines.QuquartPPTSchmidtNumber
