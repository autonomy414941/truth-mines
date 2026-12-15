import TruthMines.QuquartPPTSchmidtNumber.SchurGraphGaugeAndHyperplane

/-!
# Rank-Assumption-Free `3 ⊗ 4 → 2 ⊗ 4` Projection-Completion Schur-Graph Reduction and Unconditional Woronowicz–Gram Settlement of Hyperplane Couplings

Machine-checked unconditional structural theorems for **Yang–Leung–Tang (2016) Question 3.9**
(*Linear Algebra Appl.* **503**, 233–247, `arXiv:1603.03534`: whether every `2`-positive linear map
`Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable, equivalently whether every `3 ⊗ 4` `IsPPT` state has
Schmidt number at most `2`), directly contrasting the `3 ⊗ 4` threshold against Gurvir Singh's
(`arXiv:2612.20617v1`, Dec 13, 2026) `2 ⊗ 4 ↪ 4 ⊗ 4` counterexample for two ququarts:

1. **Universal Separable Schur-Graph Dilation (`inSchmidtCone_two_schurGraphDilate_of_isSeparable`)**:
   for arbitrary `d`, arbitrary finite `n`, and arbitrary couplings `D : Fin d → M_n(ℂ)`, every
   separable operator `τ` on `ℂ^d ⊗ ℂ^n` satisfies `InSchmidtCone 2 (schurGraphDilate D τ)`
   (yielding immediate unconditional closure for all `2 ⊗ 4` `IsPPT` states with a product kernel
   vector or `min(rank τ, rank τ^{T_B}) ≤ 4`).

2. **Unconditional `2 ⊗ 4` Woronowicz–Gram Settlement of All Scalar-Plus-Rank-One Hyperplane
   Couplings (`inSchmidtCone_two_schurGraphDilate_twoByFour_of_orthog_eigenspace`)**:
   for *every* `2 ⊗ 4` `IsPPT` operator `τ` (of arbitrary birank, including Singh's birank-`(5, 8)`
   and `(5, 6)` states and all Horodecki / Chen–Đoković `2 ⊗ 4` edge states) and *every* coupling
   `D : Fin 2 → M_4(ℂ)` acting as scalars `α_i` on a `3`-dimensional hyperplane `w_0ᗮ ⊂ ℂ⁴`
   (`(D_i - α_i I_4)ᴴ = w_0 ζ_iᴴ` for arbitrary linear functionals `ζ_0, ζ_1 ∈ ℂ⁴`),
   `schurGraphDilate D τ` lies unconditionally in `InSchmidtCone 2`. Because `dim(w_0ᗮ) = 3`,
   projecting `τ` onto `ℂ² ⊗ w_0ᗮ ≅ ℂ² ⊗ ℂ³` yields a `2 ⊗ 3` PPT operator that is separable by
   Woronowicz (`isSeparable_of_isPPT_twoByThree`), and Hughston–Jozsa–Wootters unitary Gram
   lifting confines every dilated ensemble vector to a `2`-dimensional Bob span `span{V w_B, w_0}`.

3. **Rank-Assumption-Free Projection-Completion Reduction of Question 3.9 to Entangled Birank-`≥ (5, 5)`
   `2 ⊗ 4` Schur-Graph Dilation (`isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate`
   & `inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate`)**:
   normalizing `Φ(E_{2,2}) ≥ 0` to `P = canonicalProj 4 r` via Bob `GL_4(ℂ)` congruence and adding
   the complementary completely positive corner map `choiRankLift (1 - P) 0` completes
   `choiRankLift P D` identically to `choiRankLift 1 D` for *every* rank `r ∈ {0, 1, 2, 3, 4}`
   without rank casework, reducing all of Yang–Leung–Tang Question 3.9 unconditionally to
   `InSchmidtCone 2 (schurGraphDilate D τ)` on entangled `2 ⊗ 4` `IsPPT` states of birank `≥ (5, 5)`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Universal separable Schur-graph dilation (`d ⊗ n ↪ (d + 1) ⊗ n`) -/

/-- For every product vector `vecTensor u v` on `Fin d × n`, its Schur-graph image
`(schurGraphMatrix D).mulVec (vecTensor u v)` decomposes into the sum of `(Fin.lastCases 0 u) ⊗ v`
and `e_{last} ⊗ (-(∑ i, u_i (D_i)ᴴ v))`, hence has Schmidt rank at most `2`. -/
theorem hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_vecTensor {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (u : Fin d → ℂ) (v : n → ℂ) :
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (vecTensor u v)) := by
  let uLift : Fin (d + 1) → ℂ := Fin.lastCases 0 u
  let eLast : Fin (d + 1) → ℂ := Pi.single (Fin.last d) (1 : ℂ)
  let wCoupl : n → ℂ := -(∑ i : Fin d, u i • (D i)ᴴ.mulVec v)
  have hEq : (schurGraphMatrix D).mulVec (vecTensor u v) =
      vecTensor uLift v + vecTensor eLast wCoupl := by
    ext ⟨p, c⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ (fun i => ?_) p
    · have he0 : uLift (Fin.last d) = 0 := Fin.lastCases_last
      have he1 : eLast (Fin.last d) = 1 := Pi.single_eq_same (Fin.last d) 1
      simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, vecTensor_apply,
        Pi.add_apply, he0, he1, zero_mul, one_mul, zero_add, wCoupl, Pi.neg_apply,
        Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
        neg_mul, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    · have he0 : uLift i.castSucc = u i := Fin.lastCases_castSucc i
      have he1 : eLast i.castSucc = 0 := Pi.single_eq_of_ne (Fin.castSucc_ne_last i) 1
      simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, vecTensor_apply,
        Pi.add_apply, he0, he1, zero_mul, add_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
  rw [hEq]
  exact hasSchmidtRankAtMost_add (hasSchmidtRankAtMost_vecTensor uLift v)
    (hasSchmidtRankAtMost_vecTensor eLast wCoupl)

/-- **Universal Separable Schur-Graph `InSchmidtCone 2` Theorem**:
for any dimensions `d, n`, any coupling tuple `D : Fin d → M_n(ℂ)`, and any separable operator
`τ` on `Fin d × n`, `schurGraphDilate D τ` lies unconditionally in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_isSeparable {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ)
    {τ : Matrix (Fin d × n) (Fin d × n) ℂ} (hsep : IsSeparable τ) :
    InSchmidtCone 2 (schurGraphDilate D τ) := by
  rcases hsep with ⟨t, ψ, hψ_SR1, hτ_eq⟩
  choose u v huv using fun r => (hasSchmidtRankAtMost_one_iff (ψ r)).mp (hψ_SR1 r)
  let G := schurGraphMatrix D
  refine ⟨t, fun r => G.mulVec (ψ r), ?_, ?_⟩
  · intro r
    dsimp only
    rw [huv r]
    exact hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_vecTensor D (u r) (v r)
  · unfold schurGraphDilate
    rw [hτ_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => mul_pureProj_mul_conjTranspose G (ψ r)

/-- Every `2 ⊗ 4` `IsPPT` operator with a nonzero product vector in `ker τ ∪ ker τ^{T_B}` dilates
under arbitrary `D : Fin 2 → M_4(ℂ)` into `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_twoByFour_of_product_kernel
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) {w : Fin 4 → ℂ} (hw : w ≠ 0)
    (hker : τ.mulVec (vecTensor u w) = 0 ∨ (partialTransposeB τ).mulVec (vecTensor u w) = 0) :
    InSchmidtCone 2 (schurGraphDilate D τ) :=
  inSchmidtCone_two_schurGraphDilate_of_isSeparable D
    (isSeparable_twoByFour_of_product_kernel hPPT hu hw hker)

/-- Every `2 ⊗ 4` `IsPPT` operator with `HasOperatorRankAtMost 4 τ` or
`HasOperatorRankAtMost 4 (partialTransposeB τ)` dilates under arbitrary `D : Fin 2 → M_4(ℂ)` into
`InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    (hrank : HasOperatorRankAtMost 4 τ ∨ HasOperatorRankAtMost 4 (partialTransposeB τ)) :
    InSchmidtCone 2 (schurGraphDilate D τ) :=
  inSchmidtCone_two_schurGraphDilate_of_isSeparable D
    (isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hPPT hrank)

/-! ### Section 2: Unconditional `2 ⊗ 4` Woronowicz–Gram settlement of all scalar-plus-rank-one hyperplane couplings across all entangled `2 ⊗ 4` PPT states -/

private theorem exists_threeFrame_compl_of_ne_zero {w₀ : Fin 4 → ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ (V : Matrix (Fin 4) (Fin 3) ℂ) (q : Fin 4 → ℂ) (c : ℝ),
      0 < c ∧
      Vᴴ * V = 1 ∧
      V * Vᴴ + pureProj q = 1 ∧
      q = (c : ℂ) • w₀ := by
  obtain ⟨U_B, nu, hnu_pos, hUB_R, hUB_L, hUB_last, _⟩ :=
    exists_unitary_mulVec_single_last (d := 3) hw₀
  let E₃₄ : Matrix (Fin 4) (Fin 3) ℂ := embedMatrix (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
  let V : Matrix (Fin 4) (Fin 3) ℂ := U_B * E₃₄
  let q : Fin 4 → ℂ := U_B.mulVec (Pi.single (Fin.last 3) (1 : ℂ))
  have hV_iso : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul]
    calc
      (E₃₄ᴴ * U_Bᴴ) * (U_B * E₃₄) = E₃₄ᴴ * (U_Bᴴ * U_B) * E₃₄ := by simp only [Matrix.mul_assoc]
      _ = E₃₄ᴴ * E₃₄ := by rw [hUB_L, Matrix.mul_one]
      _ = 1 := conjTranspose_embedMatrix_mul_self Fin.castSuccEmb
  have hE_compl : E₃₄ * E₃₄ᴴ + Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) = 1 := by
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [E₃₄, embedMatrix, Fin.last]
  have hVV_compl : V * Vᴴ + pureProj q = 1 := by
    have hq_proj : U_B * Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) * U_Bᴴ = pureProj q := by
      have hsingle : Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) =
          pureProj (Pi.single (Fin.last 3) (1 : ℂ)) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pureProj_apply, Fin.last]
      rw [hsingle, mul_pureProj_mul_conjTranspose]
    dsimp [V]
    rw [Matrix.conjTranspose_mul, ← hq_proj]
    calc
      U_B * E₃₄ * (E₃₄ᴴ * U_Bᴴ) + U_B * Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ) * U_Bᴴ
          = U_B * (E₃₄ * E₃₄ᴴ + Matrix.single (Fin.last 3) (Fin.last 3) (1 : ℂ)) * U_Bᴴ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE_compl, Matrix.mul_one, hUB_R]
  exact ⟨V, q, nu⁻¹, inv_pos.mpr hnu_pos, hV_iso, hVV_compl, hUB_last⟩

/-- If `M : M_4(ℂ)` vanishes on `w_0ᗮ`, and `V * Vᴴ + pureProj q = 1` with `q = c • w_0` (`c > 0`,
`Vᴴ * V = 1`), then `Mᴴ.mulVec y = (star q ⬝ᵥ Mᴴ.mulVec y) • q` for every `y ∈ ℂ⁴`. -/
private theorem conjTranspose_mulVec_eq_smul_of_ker_orthog
    {M : Matrix (Fin 4) (Fin 4) ℂ} {w₀ q : Fin 4 → ℂ} {c : ℝ}
    (hc : 0 < c)
    {V : Matrix (Fin 4) (Fin 3) ℂ}
    (hV_iso : Vᴴ * V = 1)
    (hVV_compl : V * Vᴴ + pureProj q = 1)
    (hq_eq : q = (c : ℂ) • w₀)
    (hker : ∀ u : Fin 4 → ℂ, star w₀ ⬝ᵥ u = 0 → M.mulVec u = 0)
    (y : Fin 4 → ℂ) :
    Mᴴ.mulVec y = (star q ⬝ᵥ Mᴴ.mulVec y) • q := by
  have hqq : star q ⬝ᵥ q = 1 := by
    have htr : (pureProj q).trace = 1 := by
      have ht := congrArg Matrix.trace hVV_compl
      rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at ht
      have htrVV : (V * Vᴴ).trace = 3 := by
        rw [Matrix.trace_mul_comm, hV_iso, Matrix.trace_one, Fintype.card_fin]
        norm_num
      linear_combination ht - htrVV
    simpa [Matrix.trace, pureProj_apply, dotProduct, mul_comm] using htr
  have hVh_q : Vᴴ.mulVec q = 0 := by
    have h1 : Vᴴ.mulVec ((V * Vᴴ + pureProj q).mulVec q) =
        Vᴴ.mulVec ((1 : Matrix (Fin 4) (Fin 4) ℂ).mulVec q) := by rw [hVV_compl]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hV_iso, Matrix.one_mulVec, pureProj_mulVec, hqq, one_smul] at h1
    ext idx
    have hi := congrFun h1 idx
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have hVV_Mhy : (V * Vᴴ).mulVec (Mᴴ.mulVec y) = 0 := by
    have hVh_Mhy : Vᴴ.mulVec (Mᴴ.mulVec y) = 0 := by
      ext j
      let vj : Fin 4 → ℂ := fun a => V a j
      have hvj_w₀ : star w₀ ⬝ᵥ vj = 0 := by
        have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
        have hqvj : star q ⬝ᵥ vj = 0 := by
          have hj0 := congrFun hVh_q j
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at hj0
          have hconj := congrArg star hj0
          simp only [star_sum, star_mul', star_star, star_zero] at hconj
          simpa only [dotProduct, Pi.star_apply, vj, mul_comm] using hconj
        rw [hq_eq, star_smul, smul_dotProduct, smul_eq_mul] at hqvj
        exact (mul_eq_zero.mp hqvj).resolve_left (star_ne_zero.mpr hc_ne)
      have hMvj : M.mulVec vj = 0 := hker vj hvj_w₀
      have hentry : (Vᴴ.mulVec (Mᴴ.mulVec y)) j = star (M.mulVec vj) ⬝ᵥ y := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', vj, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hentry, hMvj, star_zero, zero_dotProduct]
      rfl
    rw [← Matrix.mulVec_mulVec, hVh_Mhy, Matrix.mulVec_zero]
  have hdecomp := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A.mulVec (Mᴴ.mulVec y)) hVV_compl
  rw [Matrix.add_mulVec, Matrix.one_mulVec, hVV_Mhy, zero_add, pureProj_mulVec] at hdecomp
  exact hdecomp.symm

/-- **Unconditional `2 ⊗ 4` Woronowicz–Gram Settlement of All Scalar-Plus-Rank-One Hyperplane
Couplings Across All Entangled `2 ⊗ 4` PPT States** (dimensional obstruction separating `3 ⊗ 4`
from Gurvir Singh's `arXiv:2612.20617v1` `2 ⊗ 4 ↪ 4 ⊗ 4` construction):
for *every* `2 ⊗ 4` `IsPPT` operator `τ` (of arbitrary birank, including Singh's birank-`(5, 8)`
and `(5, 6)` states and all Horodecki / Chen–Đoković `2 ⊗ 4` edge states) and *every* coupling
family `D : Fin 2 → M_4(ℂ)` acting as scalars `α_i` on a `3`-dimensional hyperplane
`w_0ᗮ ⊂ ℂ⁴` (`w_0 ≠ 0`, i.e., `(D_i - α_i I_4)ᴴ = w_0 ζ_iᴴ` for *arbitrary* linear functionals
`ζ_0, ζ_1 ∈ ℂ⁴`), `schurGraphDilate D τ` lies unconditionally in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_twoByFour_of_orthog_eigenspace
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {w₀ : Fin 4 → ℂ} (hw₀ : w₀ ≠ 0)
    (α : Fin 2 → ℂ)
    (heig : ∀ (i : Fin 2) (u : Fin 4 → ℂ), star w₀ ⬝ᵥ u = 0 → (D i).mulVec u = α i • u)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ) :
    InSchmidtCone 2 (schurGraphDilate D τ) := by
  let D₀ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun i => D i + (-α i) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hD₀_ker : ∀ (i : Fin 2) (u : Fin 4 → ℂ), star w₀ ⬝ᵥ u = 0 → (D₀ i).mulVec u = 0 := by
    intro i u hu
    dsimp [D₀]
    rw [Matrix.add_mulVec, heig i u hu, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul,
      add_neg_cancel]
  suffices h0 : InSchmidtCone 2 (schurGraphDilate D₀ τ) by
    exact (inSchmidtCone_schurGraphDilate_add_scalar_iff D (fun i => -α i) τ).mp h0
  obtain ⟨V, q, c, hc_pos, hV_iso, hVV_compl, hq_eq⟩ := exists_threeFrame_compl_of_ne_zero hw₀
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let P_B : Matrix (Fin 4) (Fin 4) ℂ := V * Vᴴ
  -- Compress `τ` onto `ℂ² ⊗ w_0ᗮ ≅ Fin 2 × Fin 3` and apply unconditional `2 ⊗ 3` Woronowicz!
  let τ₂₃ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := localCongruence I₂ Vᴴ τ
  have hτ₂₃_PPT : IsPPT τ₂₃ := isPPT_localCongruence I₂ Vᴴ hPPT
  have hτ₂₃_sep : IsSeparable τ₂₃ := isSeparable_of_isPPT_twoByThree hτ₂₃_PPT
  rcases hτ₂₃_sep with ⟨t₂, φ₂, hφ₂_SR1, hφ₂_sum⟩
  choose uA wB hφ₂_eq using fun r => (hasSchmidtRankAtMost_one_iff (φ₂ r)).mp (hφ₂_SR1 r)
  let cVec : Fin t₂ → Fin 2 × Fin 4 → ℂ := fun r => vecTensor (uA r) (V.mulVec (wB r))
  have hcVec_sum : ∑ r : Fin t₂, pureProj (cVec r) = localCongruence I₂ P_B τ := by
    have hproj_eq : localCongruence I₂ P_B τ = localCongruence I₂ V τ₂₃ := by
      dsimp [τ₂₃, P_B, localCongruence]
      have hK1 : kroneckerMap I₂ V * kroneckerMap I₂ Vᴴ = kroneckerMap I₂ (V * Vᴴ) := by
        rw [kroneckerMap_mul, Matrix.mul_one]
      have hK2 : (kroneckerMap I₂ Vᴴ)ᴴ * (kroneckerMap I₂ V)ᴴ = (kroneckerMap I₂ (V * Vᴴ))ᴴ := by
        rw [← Matrix.conjTranspose_mul, hK1]
      calc
        kroneckerMap I₂ (V * Vᴴ) * τ * (kroneckerMap I₂ (V * Vᴴ))ᴴ
            = (kroneckerMap I₂ V * kroneckerMap I₂ Vᴴ) * τ *
                ((kroneckerMap I₂ Vᴴ)ᴴ * (kroneckerMap I₂ V)ᴴ) := by rw [hK1, hK2]
        _ = kroneckerMap I₂ V * (kroneckerMap I₂ Vᴴ * τ * (kroneckerMap I₂ Vᴴ)ᴴ) *
              (kroneckerMap I₂ V)ᴴ := by simp only [Matrix.mul_assoc]
    rw [hproj_eq]
    dsimp [localCongruence]
    rw [hφ₂_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine (Finset.sum_congr rfl fun r _ => ?_).symm
    rw [mul_pureProj_mul_conjTranspose, hφ₂_eq r, kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec]
  -- Lift back to `τ = ∑ r : Fin N, pureProj (xMix r)` via Hughston–Jozsa–Wootters unitary Gram freedom!
  obtain ⟨t₁, x₁, hx₁_sum⟩ := (posSemidef_iff_exists_sum_pureProj τ).mp hPPT.1
  let N := t₁ + t₂
  let xPad : Fin N → Fin 2 × Fin 4 → ℂ := Fin.append x₁ (fun _ => 0)
  let cPad : Fin N → Fin 2 × Fin 4 → ℂ := Fin.append (fun _ : Fin t₁ => 0) cVec
  let uAPad : Fin N → Fin 2 → ℂ := Fin.append (fun _ : Fin t₁ => 0) uA
  let wBPad : Fin N → Fin 3 → ℂ := Fin.append (fun _ : Fin t₁ => 0) wB
  have hcPad_eq : ∀ j : Fin N, cPad j = vecTensor (uAPad j) (V.mulVec (wBPad j)) := by
    intro j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · ext ⟨a, b⟩
      simp [cPad, uAPad, Fin.append_left, vecTensor_apply]
    · simp [cPad, uAPad, wBPad, cVec, Fin.append_right]
  let yPad : Fin N → Fin 2 × Fin 4 → ℂ := fun j => (kroneckerMap I₂ P_B).mulVec (xPad j)
  have hxPad_sum : ∑ j : Fin N, pureProj (xPad j) = τ := by
    dsimp [N, xPad]
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hx₁_sum]
  have hyc_eq : ∑ j : Fin N, pureProj (yPad j) = ∑ j : Fin N, pureProj (cPad j) := by
    have hL : ∑ j : Fin N, pureProj (yPad j) = localCongruence I₂ P_B τ := by
      unfold localCongruence
      rw [← hxPad_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ =>
        (mul_pureProj_mul_conjTranspose (kroneckerMap I₂ P_B) (xPad j)).symm
    have hR : ∑ j : Fin N, pureProj (cPad j) = localCongruence I₂ P_B τ := by
      dsimp [N, cPad]
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hcVec_sum]
    rw [hL, hR]
  obtain ⟨U, _, hUL, hUmap⟩ := exists_unitary_of_sum_pureProj_eq yPad cPad hyc_eq
  let xMix : Fin N → Fin 2 × Fin 4 → ℂ := fun r => ∑ j : Fin N, U r j • xPad j
  have hxMix_sum : ∑ r : Fin N, pureProj (xMix r) = τ := by
    dsimp [xMix]
    rw [sum_pureProj_unitary_mix U hUL xPad, hxPad_sum]
  have hxMix_split : ∀ r : Fin N,
      xMix r = vecTensor (uAPad r) (V.mulVec (wBPad r)) +
        (kroneckerMap I₂ (pureProj q)).mulVec (xMix r) := by
    intro r
    have hP_part : (kroneckerMap I₂ P_B).mulVec (xMix r) = cPad r := by
      dsimp [xMix]
      rw [Matrix.mulVec_sum]
      calc
        (∑ j : Fin N, (kroneckerMap I₂ P_B).mulVec (U r j • xPad j))
            = ∑ j : Fin N, U r j • yPad j :=
              Finset.sum_congr rfl fun j _ => Matrix.mulVec_smul _ _ _
        _ = cPad r := (hUmap r).symm
    rw [← hcPad_eq r, ← hP_part]
    have hK : kroneckerMap I₂ P_B + kroneckerMap I₂ (pureProj q) = 1 := by
      calc
        kroneckerMap I₂ P_B + kroneckerMap I₂ (pureProj q)
            = kroneckerMap I₂ (P_B + pureProj q) := by
              ext a b; simp only [Matrix.add_apply, kroneckerMap_apply]; ring
        _ = kroneckerMap 1 1 := by rw [hVV_compl]
        _ = 1 := kroneckerMap_one
    have hv := congrArg (fun M => M.mulVec (xMix r)) hK
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
    exact hv.symm
  -- Every `(schurGraphMatrix D₀).mulVec (xMix r)` is explicitly a sum of TWO product vectors
  -- (along `V.mulVec (wBPad r)` and along `q`), hence has Schmidt rank `≤ 2`!
  let G := schurGraphMatrix D₀
  refine ⟨N, fun r => G.mulVec (xMix r), ?_, ?_⟩
  · intro r
    let aPerp : Fin 3 → ℂ := Fin.lastCases 0 (uAPad r)
    let βTop : Fin 2 → ℂ := fun i => star q ⬝ᵥ (fun b => xMix r (i, b))
    let γBot : ℂ := -(∑ i : Fin 2, star q ⬝ᵥ (D₀ i)ᴴ.mulVec (fun b => xMix r (i, b)))
    let aQ : Fin 3 → ℂ := Fin.lastCases γBot βTop
    have hG_eq : G.mulVec (xMix r) =
        vecTensor aPerp (V.mulVec (wBPad r)) + vecTensor aQ q := by
      ext ⟨p, b⟩
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Fin.lastCases ?_ (fun i => ?_) p
      · have ha0 : aPerp (Fin.last 2) = 0 := Fin.lastCases_last
        have haQ : aQ (Fin.last 2) = γBot := Fin.lastCases_last
        simp only [G, schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, Pi.add_apply,
          vecTensor_apply, ha0, haQ, zero_mul, zero_add]
        have hcol : ∀ j : Fin 2,
            (∑ c₂ : Fin 4, (D₀ j)ᴴ b c₂ * xMix r (j, c₂)) =
              (star q ⬝ᵥ (D₀ j)ᴴ.mulVec (fun c₂ => xMix r (j, c₂))) * q b := by
          intro j
          have hDh := conjTranspose_mulVec_eq_smul_of_ker_orthog hc_pos hV_iso hVV_compl hq_eq
            (hD₀_ker j) (fun c₂ => xMix r (j, c₂))
          have hjb := congrFun hDh b
          simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hjb
        simp only [neg_mul, Finset.sum_neg_distrib, hcol, γBot, Finset.sum_mul]
      · have ha0 : aPerp i.castSucc = uAPad r i := Fin.lastCases_castSucc i
        have haQ : aQ i.castSucc = βTop i := Fin.lastCases_castSucc i
        simp only [G, schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Pi.add_apply,
          vecTensor_apply, ha0, haQ]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single b]
          · simp only [and_self, ↓reduceIte, one_mul]
            have hsp := congrFun (hxMix_split r) (i, b)
            rw [Pi.add_apply, vecTensor_apply] at hsp
            have h2 : ((kroneckerMap I₂ (pureProj q)).mulVec (xMix r)) (i, b) = βTop i * q b := by
              simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, I₂, Matrix.one_apply,
                Fintype.sum_prod_type, pureProj_apply, βTop]
              rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, one_mul, Pi.star_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b' _ => by ring
              · intro i' _ hi'
                refine Finset.sum_eq_zero fun b' _ => by simp [hi'.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hsp, h2]
          · intro c₂ _ hc₂; simp [hc₂.symm]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
    dsimp only
    rw [hG_eq]
    exact hasSchmidtRankAtMost_add
      (hasSchmidtRankAtMost_vecTensor aPerp (V.mulVec (wBPad r)))
      (hasSchmidtRankAtMost_vecTensor aQ q)
  · unfold schurGraphDilate
    rw [← hxMix_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => mul_pureProj_mul_conjTranspose G (xMix r)

/-! ### Section 3: Rank-assumption-free projection-completion reduction of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4 → 2 ⊗ 4`) -/

private theorem sub_canonicalProj_isHermitian (n r : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - canonicalProj n r).IsHermitian :=
  Matrix.isHermitian_one.sub (canonicalProj_isHermitian n r)

private theorem sub_canonicalProj_mul_self (n r : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - canonicalProj n r) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) - canonicalProj n r) =
      (1 : Matrix (Fin n) (Fin n) ℂ) - canonicalProj n r := by
  have hP := canonicalProj_mul_self n r
  calc
    (1 - canonicalProj n r) * (1 - canonicalProj n r)
        = 1 - canonicalProj n r - (canonicalProj n r - canonicalProj n r * canonicalProj n r) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    _ = 1 - canonicalProj n r := by
          rw [hP, sub_self, sub_zero]

private theorem sub_canonicalProj_posSemidef (n r : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - canonicalProj n r).PosSemidef := by
  have hQ : (1 - canonicalProj n r) = (1 - canonicalProj n r) * (1 - canonicalProj n r)ᴴ := by
    rw [(sub_canonicalProj_isHermitian n r).eq, sub_canonicalProj_mul_self]
  rw [hQ]
  exact Matrix.posSemidef_self_mul_conjTranspose (1 - canonicalProj n r)

/-- **Exact Orthogonal-Projection Completion Identity for `choiRankLift`**:
for every Hermitian idempotent `P : M_n(ℂ)` and coupling tuple `D : Fin d → M_n(ℂ)` satisfying
`D_i * P = D_i`, adding the complementary corner map `choiRankLift (1 - P) 0` completes
`choiRankLift P D` identically to `choiRankLift 1 D`. -/
theorem choiRankLift_add_compl_projection_eq_choiIdentityLift {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hPH : P.IsHermitian) (hPI : P * P = P)
    {D : Fin d → Matrix n n ℂ} (hDP : ∀ i : Fin d, D i * P = D i) :
    choiRankLift P D + choiRankLift (1 - P) (0 : Fin d → Matrix n n ℂ) =
      choiRankLift (1 : Matrix n n ℂ) D := by
  have hPinP : psdPseudoInv P = P :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent hPH hPI
  have hPin1 : psdPseudoInv (1 : Matrix n n ℂ) = 1 :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent Matrix.isHermitian_one (Matrix.mul_one 1)
  have hchoi : choiMatrix (choiRankLift P D + choiRankLift (1 - P) (0 : Fin d → Matrix n n ℂ)) =
      choiMatrix (choiRankLift (1 : Matrix n n ℂ) D) := by
    rw [choiMatrix_add]
    ext ⟨p₁, b₁⟩ ⟨p₂, b₂⟩
    simp only [choiRankLift, choiMatrix_mapOfChoi, Matrix.add_apply, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun i => ?_) p₁
    · refine Fin.lastCases ?_ (fun j => ?_) p₂
      · simp [Matrix.sub_apply]
      · simp
    · refine Fin.lastCases ?_ (fun j => ?_) p₂
      · simp
      · simp only [Fin.lastCases_castSucc, Pi.zero_apply, Matrix.zero_mul, Matrix.zero_apply,
          add_zero, hPinP, hPin1, hDP i, Matrix.mul_one]
  calc
    choiRankLift P D + choiRankLift (1 - P) (0 : Fin d → Matrix n n ℂ)
        = mapOfChoi (choiMatrix (choiRankLift P D +
            choiRankLift (1 - P) (0 : Fin d → Matrix n n ℂ))) := (mapOfChoi_choiMatrix _).symm
    _ = mapOfChoi (choiMatrix (choiRankLift (1 : Matrix n n ℂ) D)) := by rw [hchoi]
    _ = choiRankLift (1 : Matrix n n ℂ) D := mapOfChoi_choiMatrix _

private theorem isKPositive_add_map {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {k : ℕ} {Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsKPositive k Φ) (hΨ : IsKPositive k Ψ) :
    IsKPositive k (Φ + Ψ) := by
  rw [isKPositive_iff_trace_choiMatrix_mul_nonneg] at hΦ hΨ ⊢
  intro ρ hρ
  rw [choiMatrix_add, Matrix.add_mul, Matrix.trace_add]
  exact add_nonneg (hΦ ρ hρ) (hΨ ρ hρ)

/-- **Rank-Assumption-Free Projection-Completion Schur-Graph Reduction Theorem (`(d + 1) ⊗ n → d ⊗ n`)**:
if every `d ⊗ n` `IsPPT` operator `τ` dilates under arbitrary couplings `D : Fin d → M_n(ℂ)` into
`InSchmidtCone 2 (schurGraphDilate D τ)`, then **every** `2`-positive linear map
`Φ₀ : M_{d+1}(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable (with **zero** pure-output rank side conditions). -/
theorem isDecomposableMap_of_forall_isPPT_schurGraphDilate {d n : ℕ}
    (hall : ∀ (D : Fin d → Matrix (Fin n) (Fin n) ℂ)
      (τ : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ))
    {Φ₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hΦ₀ : IsKPositive 2 Φ₀) :
    IsDecomposableMap Φ₀ := by
  classical
  have hk1 : 1 ≤ 2 := by decide
  let A₀ : Matrix (Fin n) (Fin n) ℂ := Φ₀ (Matrix.single (Fin.last d) (Fin.last d) 1)
  have hA₀ : A₀.PosSemidef :=
    apply_single_self_posSemidef_of_isKPositive hk1 hΦ₀ (Fin.last d)
  obtain ⟨G, G_inv, _, hGL, hGA⟩ := exists_invertible_conj_eq_canonicalProj hA₀
  let r : ℕ := (Finset.univ.filter (fun b : Fin n => hA₀.1.eigenvalues b ≠ 0)).card
  let P : Matrix (Fin n) (Fin n) ℂ := canonicalProj n r
  have hP_eq : G * A₀ * Gᴴ = P := hGA
  let Φ₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    codomainCongruenceMap G Φ₀
  have hΦ₁ : IsKPositive 2 Φ₁ := isKPositive_codomainCongruenceMap G hΦ₀
  have hΦ₁_last : Φ₁ (Matrix.single (Fin.last d) (Fin.last d) 1) = P := hP_eq
  have hcover : ∀ i : Fin (d + 1), i ≠ Fin.last d →
      i ∈ Set.range (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)) := by
    intro i hi
    refine ⟨⟨i.1, ?_⟩, Fin.ext rfl⟩
    exact lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h => hi (Fin.ext h)
  obtain ⟨hCP_peel, _, hκ1, hEq⟩ :=
    choi_peelOff_kPositive (le_refl 1) hΦ₁ (Fin.last d) Fin.castSuccEmb hcover
  let κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    congruenceMap (embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1)))
      (Φ₁ - choiPeelMap Φ₁ (Fin.last d))
  let D : Fin d → Matrix (Fin n) (Fin n) ℂ :=
    fun i => Φ₁ (Matrix.single i.castSucc (Fin.last d) 1)
  obtain ⟨hDrange, hPeelEq⟩ := choiPeelMap_last_eq_choiRankLift_of_isTwoPositive hΦ₁
  have hPH : P.IsHermitian := canonicalProj_isHermitian n r
  have hPI : P * P = P := canonicalProj_mul_self n r
  have hPinP : psdPseudoInv P = P :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent hPH hPI
  have hDP : ∀ i : Fin d, D i * P = D i := by
    intro i
    have hi := hDrange i
    change D i * psdPseudoInv (Φ₁ (Matrix.single (Fin.last d) (Fin.last d) 1)) *
      Φ₁ (Matrix.single (Fin.last d) (Fin.last d) 1) = D i at hi
    rw [hΦ₁_last, hPinP, Matrix.mul_assoc, hPI] at hi
    exact hi
  have hΦ₁_sum : trivialLift Fin.castSuccEmb κ + choiRankLift P D = Φ₁ := by
    calc
      trivialLift Fin.castSuccEmb κ + choiRankLift P D
          = choiRankLift (Φ₁ (Matrix.single (Fin.last d) (Fin.last d) 1)) D +
              trivialLift Fin.castSuccEmb κ := by
            rw [hΦ₁_last]; exact add_comm _ _
      _ = choiPeelMap Φ₁ (Fin.last d) + trivialLift Fin.castSuccEmb κ := by rw [← hPeelEq]
      _ = Φ₁ := hEq.symm
  -- Complete `choiRankLift P D` to `choiRankLift 1 D` by adding `choiRankLift (1 - P) 0`!
  let Ψ_compl := choiRankLift (1 - P) (0 : Fin d → Matrix (Fin n) (Fin n) ℂ)
  have hΨ_compl_CP : IsCompletelyPositive Ψ_compl :=
    isCompletelyPositive_choiRankLift (sub_canonicalProj_posSemidef n r) (fun _ => by simp)
  let Φ₂ := trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix (Fin n) (Fin n) ℂ) D
  have hΦ₂_eq : Φ₂ = Φ₁ + Ψ_compl := by
    dsimp [Φ₂, Ψ_compl]
    rw [← hΦ₁_sum, add_assoc, choiRankLift_add_compl_projection_eq_choiIdentityLift hPH hPI hDP]
  have hΦ₂_2 : IsKPositive 2 Φ₂ := by
    rw [hΦ₂_eq]
    exact isKPositive_add_map hΦ₁ (isKPositive_of_isCompletelyPositive hΨ_compl_CP 2)
  -- Pair `Φ₂` against `schurGraphDilate D τ` for every `τ ∈ PPT(d, n)` to deduce `IsDecomposableMap κ`!
  have hκ_dec : IsDecomposableMap κ := by
    rw [isDecomposableMap_iff_forall_isPPT_trace_nonneg
      (isHermitian_choiMatrix_of_isKPositive (le_refl 1) hκ1)]
    intro τ hτ
    rw [← trace_choiIdentityLift_mul_schurGraphDilate κ D τ]
    exact trace_choiMatrix_mul_nonneg_of_isKPositive hΦ₂_2 (hall D τ hτ)
  have hΦ₁_dec : IsDecomposableMap Φ₁ := by
    rw [hEq]
    exact isDecomposableMap_add (isDecomposableMap_of_isCompletelyPositive hCP_peel)
      ((isDecomposableMap_trivialLift_iff Fin.castSuccEmb κ).mpr hκ_dec)
  exact (isDecomposableMap_codomainCongruenceMap_iff_of_mul_eq_one hGL Φ₀).mp hΦ₁_dec

/-- **Rank-Assumption-Free Reduction of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4` Map Side) to
Entangled Birank-`≥ (5, 5)` `2 ⊗ 4` Schur-Graph Dilation**:
if every entangled `2 ⊗ 4` `IsPPT` state `τ` (with `¬ IsSeparable τ`, `¬ HasOperatorRankAtMost 4 τ`,
and `¬ HasOperatorRankAtMost 4 (partialTransposeB τ)`) satisfies
`InSchmidtCone 2 (schurGraphDilate D τ)` for all `D : Fin 2 → M_4(ℂ)`, then **every** `2`-positive
linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable. -/
theorem isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
    (hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    ∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ := by
  have hall_full : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := by
    intro D τ hPPT
    by_cases hsep : IsSeparable τ
    · exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep
    · by_cases hr4 : HasOperatorRankAtMost 4 τ
      · exact inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D hPPT
          (Or.inl hr4)
      · by_cases hpt4 : HasOperatorRankAtMost 4 (partialTransposeB τ)
        · exact inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D hPPT
            (Or.inr hpt4)
        · exact hall D τ hPPT hsep hr4 hpt4
  exact fun _ hΦ => isDecomposableMap_of_forall_isPPT_schurGraphDilate hall_full hΦ

/-- **Rank-Assumption-Free State-Side Reduction of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4` PPT States)
to Entangled Birank-`≥ (5, 5)` `2 ⊗ 4` Schur-Graph Dilation**:
if every entangled `2 ⊗ 4` `IsPPT` state `τ` of birank `≥ (5, 5)` satisfies
`InSchmidtCone 2 (schurGraphDilate D τ)` for all `D : Fin 2 → M_4(ℂ)`, then **every** `3 ⊗ 4`
`IsPPT` operator `ρ` lies unconditionally in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
    (hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    ∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ, IsPPT ρ → InSchmidtCone 2 ρ :=
  (forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (by decide : 1 ≤ 2)).mp
    (isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate hall)

end TruthMines.QuquartPPTSchmidtNumber
