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

/-! ### Section 4: Minimum-trace PPT compactness descent and explicit `2`-parameter adjugate-determinant `SR ≤ 2` kernel family -/

/-- Top-block retraction identity for `schurGraphDilate`: compressing `schurGraphDilate D M` by
`(embedMatrix Fin.castSuccEmb)ᴴ ⊗ I_n` recovers `M` identically, so
`(schurGraphDilate D M).PosSemidef → M.PosSemidef`. -/
theorem posSemidef_of_schurGraphDilate_posSemidef {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ)
    {M : Matrix (Fin d × n) (Fin d × n) ℂ}
    (h : (schurGraphDilate D M).PosSemidef) :
    M.PosSemidef := by
  let E_d : Matrix (Fin (d + 1)) (Fin d) ℂ := embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))
  let I_n : Matrix n n ℂ := 1
  have hret : kroneckerMap E_dᴴ I_n * schurGraphMatrix D = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    simp only [kroneckerMap_apply, Matrix.conjTranspose_apply, E_d, embedMatrix,
      Fin.castSuccEmb_apply, Fin.castSucc_ne_last, ↓reduceIte, star_zero, zero_mul,
      Finset.sum_const_zero, add_zero, schurGraphMatrix, Matrix.of_apply,
      Fin.lastCases_castSucc, I_n, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]
      · intro c _ hc; simp [hc.symm]
      · intro h'; exact absurd (Finset.mem_univ a) h'
    · intro k _ hk
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hk.symm]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have hEq : localCongruence E_dᴴ I_n (schurGraphDilate D M) = M := by
    unfold localCongruence schurGraphDilate
    have h1 : kroneckerMap E_dᴴ I_n * (schurGraphMatrix D * M * (schurGraphMatrix D)ᴴ) *
        (kroneckerMap E_dᴴ I_n)ᴴ =
        (kroneckerMap E_dᴴ I_n * schurGraphMatrix D) * M *
          (kroneckerMap E_dᴴ I_n * schurGraphMatrix D)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, hret, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [← hEq]
  exact localCongruence_posSemidef E_dᴴ I_n h

theorem schurGraphDilate_add {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ)
    (A B : Matrix (Fin d × n) (Fin d × n) ℂ) :
    schurGraphDilate D (A + B) = schurGraphDilate D A + schurGraphDilate D B := by
  unfold schurGraphDilate
  rw [Matrix.mul_add, Matrix.add_mul]

/-- **Minimum-Trace PPT Compactness Descent Theorem on `2 ⊗ 4`**:
if every nonzero entangled `2 ⊗ 4` `IsPPT` operator `τ` of birank `≥ (5, 5)` admits a nonzero
`σ` such that `InSchmidtCone 2 (schurGraphDilate D σ)` and `IsPPT (τ - σ)`, then **every**
`2 ⊗ 4` `IsPPT` operator `τ₀` satisfies `InSchmidtCone 2 (schurGraphDilate D τ₀)`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_forall_ppt_descent
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (hdesc : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ))
    {τ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT₀ : IsPPT τ₀) :
    InSchmidtCone 2 (schurGraphDilate D τ₀) := by
  let Flat24 := (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ
  let Flat34 := (Fin 3 × Fin 4) × (Fin 3 × Fin 4) → ℂ
  let PSD24 : Set Flat24 := toFlat '' {P : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ | P.PosSemidef}
  let Cone34 : Set Flat34 := toFlat '' {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ}
  let ptMap : Flat24 → Flat24 := fun f => toFlat (partialTransposeB (ofFlat f))
  let dilMap : Flat24 → Flat34 := fun f => toFlat (schurGraphDilate D (τ₀ - ofFlat f))
  have hcont_pt : Continuous ptMap := by
    refine continuous_pi fun ⟨⟨i₁, b₁⟩, ⟨i₂, b₂⟩⟩ => ?_
    change Continuous (fun f : Flat24 => f ((i₁, b₂), (i₂, b₁)))
    exact continuous_apply _
  have hcont_dil : Continuous dilMap := by
    refine continuous_pi fun ⟨p₁, p₂⟩ => ?_
    let G := schurGraphMatrix D
    have hval : (fun f : Flat24 => dilMap f (p₁, p₂)) =
        fun f => ∑ q₂ : Fin 2 × Fin 4, ∑ q₁ : Fin 2 × Fin 4,
          G p₁ q₁ * (τ₀ q₁ q₂ - f (q₁, q₂)) * star (G p₂ q₂) := by
      ext f
      simp only [dilMap, toFlat, ofFlat, schurGraphDilate, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, Finset.sum_mul, G]
    rw [hval]
    refine continuous_finsetSum _ fun q₂ _ => continuous_finsetSum _ fun q₁ _ => ?_
    exact (continuous_const.mul (continuous_const.sub (continuous_apply (q₁, q₂)))).mul
      continuous_const
  let Kflat : Set Flat24 := PSD24 ∩ (ptMap ⁻¹' PSD24) ∩ (dilMap ⁻¹' Cone34)
  have hK_closed : IsClosed Kflat :=
    ((isClosed_posSemidefFlat.inter (isClosed_posSemidefFlat.preimage hcont_pt)).inter
      ((isClosed_inSchmidtConeFlat 2).preimage hcont_dil))
  have hmem_iff : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      toFlat τ ∈ Kflat ↔ IsPPT τ ∧ InSchmidtCone 2 (schurGraphDilate D (τ₀ - τ)) := by
    intro τ
    constructor
    · rintro ⟨⟨⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩, ⟨R, hR, h3⟩⟩
      have hτ1 : τ = P₁ := toFlat_injective h1.symm
      have hτ2 : partialTransposeB τ = P₂ := by
        have : toFlat (partialTransposeB τ) = toFlat P₂ := by simpa [ptMap] using h2.symm
        exact toFlat_injective this
      have hτ3 : schurGraphDilate D (τ₀ - τ) = R := by
        have : toFlat (schurGraphDilate D (τ₀ - τ)) = toFlat R := by simpa [dilMap] using h3.symm
        exact toFlat_injective this
      exact ⟨⟨hτ1 ▸ hP₁, hτ2 ▸ hP₂⟩, hτ3 ▸ hR⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨⟨τ, h1, rfl⟩, ⟨partialTransposeB τ, h2, ?_⟩⟩, ⟨_, h3, ?_⟩⟩
      · simp [ptMap]
      · simp [dilMap]
  let R₀ : ℝ := max 0 τ₀.trace.re
  have hK_sub_ball : Kflat ⊆ Metric.closedBall 0 R₀ := by
    intro f hf
    rw [ ← toFlat_ofFlat f ] at hf ⊢
    obtain ⟨hτ_ppt, hτ_dil⟩ := (hmem_iff (ofFlat f)).mp hf
    have hdiff_psd : (τ₀ - ofFlat f).PosSemidef :=
      posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hτ_dil)
    have hdiff_tr : 0 ≤ (τ₀ - ofFlat f).trace.re := (Complex.nonneg_iff.mp hdiff_psd.trace_nonneg).1
    have htr_le : (ofFlat f).trace.re ≤ R₀ := by
      have hsub : (τ₀ - ofFlat f).trace.re = τ₀.trace.re - (ofFlat f).trace.re := by
        rw [Matrix.trace_sub, Complex.sub_re]
      have h1 : (ofFlat f).trace.re ≤ τ₀.trace.re := by linarith
      exact h1.trans (le_max_right 0 τ₀.trace.re)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_toFlat_le_trace_re_of_posSemidef hτ_ppt.1).trans htr_le
  have hK_eq : Kflat = Kflat ∩ Metric.closedBall 0 R₀ :=
    (Set.inter_eq_self_of_subset_left hK_sub_ball).symm
  have hK_comp : IsCompact Kflat := by
    rw [hK_eq]
    exact (isCompact_closedBall (0 : Flat24) R₀).inter_left hK_closed
  have hτ₀_mem : toFlat τ₀ ∈ Kflat := by
    rw [hmem_iff]
    refine ⟨hPPT₀, ?_⟩
    have h0 : schurGraphDilate D (τ₀ - τ₀) = 0 := by
      rw [sub_self]; unfold schurGraphDilate; simp
    rw [h0]; exact inSchmidtCone_zero 2
  let trFun : Flat24 → ℝ := fun f => (ofFlat f).trace.re
  have hcont_tr : Continuous trFun := by
    have hval : trFun = fun f : Flat24 => ∑ p : Fin 2 × Fin 4, (f (p, p)).re := by
      ext f; simp [trFun, ofFlat, Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [hval]
    exact continuous_finsetSum _ fun p _ => Complex.continuous_re.comp (continuous_apply (p, p))
  obtain ⟨f_min, hf_min_mem, hf_min_le⟩ :=
    hK_comp.exists_isMinOn ⟨toFlat τ₀, hτ₀_mem⟩ hcont_tr.continuousOn
  let τ := ofFlat f_min
  have hτ_mem : toFlat τ ∈ Kflat := by simpa [τ] using hf_min_mem
  obtain ⟨hτ_ppt, hτ_dil⟩ := (hmem_iff τ).mp hτ_mem
  by_cases hτ0 : τ = 0
  · rw [hτ0, sub_zero] at hτ_dil
    exact hτ_dil
  · exfalso
    have hpos_tr : ∀ {M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ},
        M.PosSemidef → M ≠ 0 → 0 < M.trace.re := by
      intro M hM hne
      have hnn := Complex.nonneg_iff.mp hM.trace_nonneg
      refine lt_of_le_of_ne hnn.1 fun h0 => hne ?_
      obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
      have hsum0 : (∑ i : Fin t, ∑ p : Fin 2 × Fin 4, Complex.normSq (ψ i p)) = 0 := by
        have h1 : (∑ i : Fin t, pureProj (ψ i)).trace.re =
            ∑ i : Fin t, ∑ p : Fin 2 × Fin 4, Complex.normSq (ψ i p) := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pureProj_trace]
          unfold dotProduct
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ => by
            rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        linarith
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (∑ p : Fin 2 × Fin 4, Complex.normSq (ψ i p)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hψ0 : ψ i = 0 := funext fun p =>
        Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
          Complex.normSq_nonneg _).mp hi p (Finset.mem_univ p))
      rw [hψ0, pureProj_zero]
    have hkill_self : InSchmidtCone 2 (schurGraphDilate D τ) → False := by
      intro hτ_cone
      have h0_mem : toFlat (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) ∈ Kflat := by
        rw [hmem_iff]
        refine ⟨⟨Matrix.PosSemidef.zero, by rw [partialTransposeB_zero]; exact Matrix.PosSemidef.zero⟩, ?_⟩
        have hsplit : τ₀ - 0 = (τ₀ - τ) + τ := by simp
        rw [hsplit, schurGraphDilate_add]
        exact inSchmidtCone_add hτ_dil hτ_cone
      have hle : trFun (toFlat 0) ≥ trFun f_min := hf_min_le h0_mem
      have h0_tr : trFun (toFlat 0) = 0 := by
        change (ofFlat (toFlat (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ))).trace.re = 0
        rw [ofFlat_toFlat, Matrix.trace_zero, Complex.zero_re]
      have hτ_tr : 0 < trFun f_min := by
        change 0 < τ.trace.re
        exact hpos_tr hτ_ppt.1 hτ0
      linarith
    by_cases hsep : IsSeparable τ
    · exact hkill_self (inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep)
    · by_cases hr4 : HasOperatorRankAtMost 4 τ
      · exact hkill_self (inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D
          hτ_ppt (Or.inl hr4))
      · by_cases hpt4 : HasOperatorRankAtMost 4 (partialTransposeB τ)
        · exact hkill_self (inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D
            hτ_ppt (Or.inr hpt4))
        · obtain ⟨σ, hσ_ne, hσ_cone, hτσ_ppt⟩ := hdesc τ hτ_ppt hsep hr4 hpt4
          have hσ_psd : σ.PosSemidef :=
            posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hσ_cone)
          have hσ_tr : 0 < σ.trace.re := hpos_tr hσ_psd hσ_ne
          have hτσ_mem : toFlat (τ - σ) ∈ Kflat := by
            rw [hmem_iff]
            refine ⟨hτσ_ppt, ?_⟩
            have hsplit : τ₀ - (τ - σ) = (τ₀ - τ) + σ := by abel
            rw [hsplit, schurGraphDilate_add]
            exact inSchmidtCone_add hτ_dil hσ_cone
          have hle : trFun (toFlat (τ - σ)) ≥ trFun f_min := hf_min_le hτσ_mem
          have hsub_tr : trFun (toFlat (τ - σ)) = trFun f_min - σ.trace.re := by
            change (τ - σ).trace.re = τ.trace.re - σ.trace.re
            rw [Matrix.trace_sub, Complex.sub_re]
          linarith

/-- **Explicit `2`-Parameter Adjugate-Determinant `2 ⊗ 4` Kernel Family (`adjugateSchurVec`)**:
for any `B : M_4(ℂ)`, inhomogeneity `δ_0 ∈ ℂ⁴`, couplings `D : Fin 2 → M_4(ℂ)`, and complex
parameters `(s_0, s_1) ∈ ℂ²`, constructs the polynomial vector
`ψ = (B * adj(s_1 I_4 - ((D_0ᴴ - s_0 I_4) B + D_1ᴴ)) ((D_0ᴴ - s_0 I_4) δ_0) + det(...) δ_0,
      adj(...) ((D_0ᴴ - s_0 I_4) δ_0))` on `Fin 2 × Fin 4`. -/
noncomputable def adjugateSchurVec
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (B : Matrix (Fin 4) (Fin 4) ℂ) (δ₀ : Fin 4 → ℂ)
    (s₀ s₁ : ℂ) : Fin 2 × Fin 4 → ℂ :=
  let T : Matrix (Fin 4) (Fin 4) ℂ := ((D 0)ᴴ - s₀ • 1) * B + (D 1)ᴴ
  let M : Matrix (Fin 4) (Fin 4) ℂ := s₁ • 1 - T
  let rhs : Fin 4 → ℂ := ((D 0)ᴴ - s₀ • 1).mulVec δ₀
  let v : Fin 4 → ℂ := M.adjugate.mulVec rhs
  let ψ₀ : Fin 4 → ℂ := B.mulVec v + M.det • δ₀
  fun p => if p.1 = 0 then ψ₀ p.2 else v p.2

/-- **Universal `HasSchmidtRankAtMost 2` Theorem for `adjugateSchurVec`**:
by Cramer's adjugate identity `M * M.adjugate = M.det • 1`, the Schur-graph image
`(schurGraphMatrix D).mulVec (adjugateSchurVec D B δ₀ s₀ s₁)` equals
`![1, 0, -s₀] ⊗ ψ_0 + ![0, 1, -s₁] ⊗ v` and therefore has Schmidt rank at most `2` for *every*
`(s_0, s_1) ∈ ℂ²`. -/
theorem hasSchmidtRankAtMost_two_schurGraphMatrix_adjugateSchurVec
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (B : Matrix (Fin 4) (Fin 4) ℂ) (δ₀ : Fin 4 → ℂ)
    (s₀ s₁ : ℂ) :
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (adjugateSchurVec D B δ₀ s₀ s₁)) := by
  let T : Matrix (Fin 4) (Fin 4) ℂ := ((D 0)ᴴ - s₀ • 1) * B + (D 1)ᴴ
  let M : Matrix (Fin 4) (Fin 4) ℂ := s₁ • 1 - T
  let rhs : Fin 4 → ℂ := ((D 0)ᴴ - s₀ • 1).mulVec δ₀
  let v : Fin 4 → ℂ := M.adjugate.mulVec rhs
  let ψ₀ : Fin 4 → ℂ := B.mulVec v + M.det • δ₀
  let ψ : Fin 2 × Fin 4 → ℂ := adjugateSchurVec D B δ₀ s₀ s₁
  have hrel : (D 0)ᴴ.mulVec ψ₀ + (D 1)ᴴ.mulVec v = s₀ • ψ₀ + s₁ • v := by
    have hMv : M.mulVec v = M.det • rhs := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hexpand : ((D 0)ᴴ.mulVec ψ₀ + (D 1)ᴴ.mulVec v) - (s₀ • ψ₀ + s₁ • v) =
        M.det • rhs - M.mulVec v := by
      dsimp [ψ₀, M, T, rhs]
      ext b
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_add, smul_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hzero : ((D 0)ᴴ.mulVec ψ₀ + (D 1)ᴴ.mulVec v) - (s₀ • ψ₀ + s₁ • v) = 0 := by
      rw [hexpand, hMv, sub_self]
    exact sub_eq_zero.mp hzero
  let a₀ : Fin 3 → ℂ := ![1, 0, -s₀]
  let a₁ : Fin 3 → ℂ := ![0, 1, -s₁]
  have hG_eq : (schurGraphMatrix D).mulVec ψ = vecTensor a₀ ψ₀ + vecTensor a₁ v := by
    ext ⟨p, b⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases p
    · simp only [schurGraphMatrix, Matrix.of_apply, Pi.add_apply, vecTensor_apply, a₀, a₁]
      change (∑ x : Fin 4, (if (0 : Fin 2) = 0 ∧ b = x then (1 : ℂ) else 0) * ψ (0, x)) +
          (∑ x : Fin 4, (if (0 : Fin 2) = 1 ∧ b = x then (1 : ℂ) else 0) * ψ (1, x)) =
        1 * ψ₀ b + 0 * v b
      rw [Finset.sum_eq_single b]
      · simp [ψ, adjugateSchurVec, ψ₀, v, rhs, M, T]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · simp only [schurGraphMatrix, Matrix.of_apply, Pi.add_apply, vecTensor_apply, a₀, a₁]
      change (∑ x : Fin 4, (if (1 : Fin 2) = 0 ∧ b = x then (1 : ℂ) else 0) * ψ (0, x)) +
          (∑ x : Fin 4, (if (1 : Fin 2) = 1 ∧ b = x then (1 : ℂ) else 0) * ψ (1, x)) =
        0 * ψ₀ b + 1 * v b
      have h0 : (∑ x : Fin 4, (if (1 : Fin 2) = 0 ∧ b = x then (1 : ℂ) else 0) * ψ (0, x)) = 0 := by
        simp
      rw [h0, zero_add, Finset.sum_eq_single b]
      · simp [ψ, adjugateSchurVec, ψ₀, v, rhs, M, T]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · have hb_rel := congrFun hrel b
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb_rel
      change (∑ x : Fin 4, -(D 0)ᴴ b x * ψ₀ x) + (∑ x : Fin 4, -(D 1)ᴴ b x * v x) =
        -s₀ * ψ₀ b + -s₁ * v b
      simp only [neg_mul, Finset.sum_neg_distrib]
      linear_combination -hb_rel
  rw [hG_eq]
  exact hasSchmidtRankAtMost_add
    (hasSchmidtRankAtMost_vecTensor a₀ ψ₀)
    (hasSchmidtRankAtMost_vecTensor a₁ v)

end TruthMines.QuquartPPTSchmidtNumber
