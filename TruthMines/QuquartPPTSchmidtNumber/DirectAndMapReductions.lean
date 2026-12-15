import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection

/-!
# `k`-Positive Matrix Compressions and `2 ⊗ n` Product-Kernel Schur Peeling

Provides `k × k` completely positive matrix compressions characterizing `IsKPositive k` and
`2 ⊗ n` positive-partial-transpose product-kernel Schur peeling (`isSeparable_twoByTwo_of_product_kernel`).
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 2: `k`-Positive maps via `k × k` completely positive compressions -/

/-- Compression `Y ↦ Φ(V Y Vᴴ)` of a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` by an operator
`V : Matrix m (Fin k) ℂ`, producing a linear map `M_k(ℂ) →ₗ[ℂ] M_n(ℂ)`. -/
def compressMap {m n : Type*} [Fintype m] {k : ℕ}
    (V : Matrix m (Fin k) ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Φ (V * Y * Vᴴ)
  map_add' Y₁ Y₂ := by
    rw [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c Y := by
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

@[simp]
theorem compressMap_apply {m n : Type*} [Fintype m] {k : ℕ}
    (V : Matrix m (Fin k) ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Y : Matrix (Fin k) (Fin k) ℂ) :
    compressMap V Φ Y = Φ (V * Y * Vᴴ) := rfl

/-- The Choi matrix of `compressMap V Φ` is the local congruence `(Vᵀ ⊗ I) C_Φ (Vᵀ ⊗ I)ᴴ`. -/
theorem choiMatrix_compressMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ}
    (V : Matrix m (Fin k) ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (compressMap V Φ) =
      localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ) := by
  ext ⟨r, j₁⟩ ⟨s, j₂⟩
  rw [choiMatrix_apply, compressMap_apply, apply_eq_sum_choiMatrix]
  have hsingle : ∀ i₁ i₂ : m,
      (V * Matrix.single r s (1 : ℂ) * Vᴴ) i₁ i₂ = V i₁ r * star (V i₂ s) := by
    intro i₁ i₂
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single s]
    · simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro b _ hb
      have h0 : (∑ x : Fin k, V i₁ x * (if r = x ∧ s = b then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => by simp [hb.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp_rw [hsingle]
  unfold localCongruence
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, star_mul']
  calc
    (∑ i₁ : m, ∑ i₂ : m, V i₁ r * star (V i₂ s) * choiMatrix Φ (i₁, j₁) (i₂, j₂))
        = ∑ i₂ : m, (∑ i₁ : m, V i₁ r * choiMatrix Φ (i₁, j₁) (i₂, j₂)) * star (V i₂ s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => by ring
    _ = ∑ x : m × n,
          (∑ y : m × n, (V y.1 r * if j₁ = y.2 then (1 : ℂ) else 0) * choiMatrix Φ y x) *
            (star (V x.1 s) * star (if j₂ = x.2 then (1 : ℂ) else 0)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_eq_single j₂]
          · simp only [↓reduceIte, star_one, mul_one]
            congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            rw [Finset.sum_eq_single j₁]
            · simp
            · intro b₁ _ hb₁; simp [hb₁.symm]
            · intro h; exact absurd (Finset.mem_univ j₁) h
          · intro b₂ _ hb₂; simp [hb₂.symm]
          · intro h; exact absurd (Finset.mem_univ j₂) h

/-- **Choi / Yang–Leung–Tang Compression Characterization of `k`-Positive Maps**
(`arXiv:1603.03534`, Proposition 2.1): a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` is `k`-positive if
and only if every `k × k` compression `compressMap V Φ : M_k(ℂ) →ₗ[ℂ] M_n(ℂ)` is completely
positive. In particular, at `k = 2`, testing `2`-positivity on `M_4(ℂ)` or `M_3(ℂ) → M_4(ℂ)`
reduces to complete positivity of all `2 × 2` compressions `Y ↦ Φ(V Y Vᴴ)`. -/
theorem isKPositive_iff_forall_compressMap_isCompletelyPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositive k Φ ↔
      ∀ V : Matrix m (Fin k) ℂ, IsCompletelyPositive (compressMap V Φ) := by
  rw [isKPositive_iff_choiMatrix_dotProduct_nonneg]
  constructor
  · intro hΦ V
    rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_compressMap]
    refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
    let K : Matrix (Fin k × n) (m × n) ℂ := kroneckerMap Vᵀ (1 : Matrix n n ℂ)
    let ψ : m × n → ℂ := Kᴴ.mulVec ξ
    have hquad : star ξ ⬝ᵥ (localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ)).mulVec ξ =
        star ψ ⬝ᵥ (choiMatrix Φ).mulVec ψ := by
      unfold localCongruence
      change star ξ ⬝ᵥ (K * choiMatrix Φ * Kᴴ).mulVec ξ =
        star (Kᴴ.mulVec ξ) ⬝ᵥ (choiMatrix Φ).mulVec (Kᴴ.mulVec ξ)
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hquad]
    have hξSR : HasSchmidtRankAtMost k ξ := by
      simpa using hasSchmidtRankAtMost_card_left (m := Fin k) (n := n) ξ
    have hψSR : HasSchmidtRankAtMost k ψ := by
      have hK : Kᴴ = kroneckerMap (Vᵀ)ᴴ (1 : Matrix n n ℂ) := by
        dsimp [K]
        rw [kroneckerMap_conjTranspose, Matrix.conjTranspose_one]
      dsimp [ψ]
      rw [hK]
      exact hasSchmidtRankAtMost_kroneckerMap_mulVec (Vᵀ)ᴴ (1 : Matrix n n ℂ) hξSR
    exact hΦ ψ hψSR
  · intro hall ψ hSR
    rcases hSR with ⟨u, v, rfl⟩
    let V : Matrix m (Fin k) ℂ := fun i r => star (u r i)
    let ξ : Fin k × n → ℂ := fun p => v p.1 p.2
    have hCP := (isCompletelyPositive_iff_choiMatrix_posSemidef (compressMap V Φ)).mp (hall V)
    rw [choiMatrix_compressMap] at hCP
    have hnn : 0 ≤ star ξ ⬝ᵥ (localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ)).mulVec ξ :=
      hCP.dotProduct_mulVec_nonneg ξ
    let K : Matrix (Fin k × n) (m × n) ℂ := kroneckerMap Vᵀ (1 : Matrix n n ℂ)
    have hKξ : Kᴴ.mulVec ξ = ∑ r : Fin k, vecTensor (u r) (v r) := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, K, kroneckerMap_apply,
        Matrix.one_apply, star_mul', V, ξ, Finset.sum_apply, vecTensor_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
        left
        exact Complex.conj_conj (u r i)
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hquad : star ξ ⬝ᵥ (localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ)).mulVec ξ =
        star (Kᴴ.mulVec ξ) ⬝ᵥ (choiMatrix Φ).mulVec (Kᴴ.mulVec ξ) := by
      unfold localCongruence
      change star ξ ⬝ᵥ (K * choiMatrix Φ * Kᴴ).mulVec ξ =
        star (Kᴴ.mulVec ξ) ⬝ᵥ (choiMatrix Φ).mulVec (Kᴴ.mulVec ξ)
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
    rwa [hquad, hKξ] at hnn


/-! ### Section 3: Arbitrary nonzero product-kernel `2 ⊗ n` PPT Schur peeling and `2 ⊗ 2` kernel separability -/

/-- Explicit `2 × 2` complex unitary matrix rotating a nonzero vector `u : Fin 2 → ℂ` into a
positive real multiple of `|0⟩ = Pi.single 0 1`. -/
private theorem exists_twoByTwo_unitary_align {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ),
      0 < r ∧ U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ u = (r : ℂ) • (Uᴴ.mulVec (Pi.single 0 1)) := by
  let s : ℝ := Complex.normSq (u 0) + Complex.normSq (u 1)
  have hs_pos : 0 < s := by
    by_contra hle
    have hs0 : s = 0 :=
      le_antisymm (not_lt.mp hle) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    have h0 : Complex.normSq (u 0) = 0 := by
      have := Complex.normSq_nonneg (u 1); linarith [Complex.normSq_nonneg (u 0)]
    have h1 : Complex.normSq (u 1) = 0 := by
      have := Complex.normSq_nonneg (u 0); linarith [Complex.normSq_nonneg (u 1)]
    apply hu
    ext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp h0
    · exact Complex.normSq_eq_zero.mp h1
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  let u₀ : Fin 2 → ℂ := ((r : ℂ)⁻¹) • u
  have hu₀_norm : u₀ 0 * (starRingEnd ℂ) (u₀ 0) + u₀ 1 * (starRingEnd ℂ) (u₀ 1) = 1 := by
    have hns : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((Complex.normSq z : ℝ) : ℂ) :=
      Complex.mul_conj
    have h1 : u₀ 0 * (starRingEnd ℂ) (u₀ 0) + u₀ 1 * (starRingEnd ℂ) (u₀ 1) =
        ((r : ℂ) ^ 2)⁻¹ * (u 0 * (starRingEnd ℂ) (u 0) + u 1 * (starRingEnd ℂ) (u 1)) := by
      dsimp [u₀]
      rw [map_mul, map_mul, map_inv₀, Complex.conj_ofReal]
      ring
    rw [h1, hns (u 0), hns (u 1)]
    have hr2 : (r : ℂ) ^ 2 = (s : ℂ) := by
      norm_cast
      rw [sq, Real.mul_self_sqrt (le_of_lt hs_pos)]
    rw [hr2]
    have hs_c : ((Complex.normSq (u 0) : ℝ) : ℂ) + ((Complex.normSq (u 1) : ℝ) : ℂ) = (s : ℂ) :=
      (Complex.ofReal_add (Complex.normSq (u 0)) (Complex.normSq (u 1))).symm
    rw [hs_c, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))]
  let U : Matrix (Fin 2) (Fin 2) ℂ := fun a b =>
    if a = 0 then (if b = 0 then star (u₀ 0) else star (u₀ 1))
    else (if b = 0 then -u₀ 1 else u₀ 0)
  have hUR : U * Uᴴ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> dsimp [U] <;>
      simp only [Complex.conj_conj, map_neg]
    · linear_combination hu₀_norm
    · ring
    · ring
    · linear_combination hu₀_norm
  have hUL : Uᴴ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> dsimp [U] <;>
      simp only [Complex.conj_conj, map_neg]
    · linear_combination hu₀_norm
    · ring
    · ring
    · linear_combination hu₀_norm
  refine ⟨U, r, hr_pos, hUR, hUL, ?_⟩
  ext i
  fin_cases i
  · change u 0 = (r : ℂ) * ((Uᴴ.mulVec (Pi.single 0 1)) 0)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Pi.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero]
    dsimp [U, u₀]
    simp [mul_inv_cancel_left₀ hr_ne]
  · change u 1 = (r : ℂ) * ((Uᴴ.mulVec (Pi.single 0 1)) 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Pi.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero]
    dsimp [U, u₀]
    simp [mul_inv_cancel_left₀ hr_ne]

/-- **Arbitrary Nonzero Product-Kernel `2 ⊗ n` PPT Schur Peeling**:
if a `2 ⊗ n` PPT operator `ρ` annihilates *any* product vector `u ⊗ w` with `u ≠ 0`, then there
exists a separable operator `D` (`IsSeparable D`) such that `ρ - D` remains `IsPPT` and annihilates
the entire subspace `ℂ² ⊗ span{w}` (`∀ x : Fin 2 → ℂ, (ρ - D).mulVec (vecTensor x w) = 0`). -/
theorem twoByN_ppt_product_kernel_peel {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hPPT : IsPPT ρ)
    {u : Fin 2 → ℂ} (hu : u ≠ 0) (w : n → ℂ)
    (hker : ρ.mulVec (vecTensor u w) = 0) :
    ∃ D : Matrix (Fin 2 × n) (Fin 2 × n) ℂ,
      IsSeparable D ∧ IsPPT (ρ - D) ∧
        ∀ x : Fin 2 → ℂ, (ρ - D).mulVec (vecTensor x w) = 0 := by
  obtain ⟨U, r, hr_pos, hUR, hUL, hu_eq⟩ := exists_twoByTwo_unitary_align hu
  let Iₙ : Matrix n n ℂ := 1
  let H : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := localCongruence U Iₙ ρ
  have hH_PPT : IsPPT H := isPPT_localCongruence U Iₙ hPPT
  have hH_ker0 : H.mulVec (vecTensor (Pi.single 0 1) w) = 0 := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hker0 : ρ.mulVec (vecTensor (Uᴴ.mulVec (Pi.single 0 1)) w) = 0 := by
      have h1 : vecTensor u w = (r : ℂ) • vecTensor (Uᴴ.mulVec (Pi.single 0 1)) w := by
        rw [hu_eq, vecTensor_smul_left]
      rw [h1, Matrix.mulVec_smul] at hker
      exact (smul_eq_zero.mp hker).resolve_left hr_ne
    dsimp [H, localCongruence]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [kroneckerMap_conjTranspose, Matrix.conjTranspose_one,
      kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hker0, Matrix.mulVec_zero]
  have hoff :=
    offDiagBlock_common_kernel_of_product_kernel hH_PPT (Pi.single 0 1) (Pi.single 1 1) w hH_ker0
  obtain ⟨hDSep, hK_PPT, hKe₀, hKe₁⟩ :=
    twoByN_ppt_schur_reduction hH_PPT w hoff.2 hoff.1
  let D_H := schurTerm H (vecTensor (Pi.single 0 1) w) +
    schurTerm H (vecTensor (Pi.single 1 1) w)
  let D : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := localCongruence Uᴴ Iₙ D_H
  have hback : localCongruence Uᴴ Iₙ H = ρ := by
    dsimp [H, localCongruence]
    have hK1 : kroneckerMap Uᴴ Iₙ * kroneckerMap U Iₙ = 1 := by
      rw [kroneckerMap_mul, hUL]; simp [Iₙ]
    have hK2 : (kroneckerMap U Iₙ)ᴴ * (kroneckerMap Uᴴ Iₙ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hK1, Matrix.conjTranspose_one]
    calc
      kroneckerMap Uᴴ Iₙ * (kroneckerMap U Iₙ * ρ * (kroneckerMap U Iₙ)ᴴ) *
          (kroneckerMap Uᴴ Iₙ)ᴴ
          = (kroneckerMap Uᴴ Iₙ * kroneckerMap U Iₙ) * ρ *
              ((kroneckerMap U Iₙ)ᴴ * (kroneckerMap Uᴴ Iₙ)ᴴ) := by
            simp [Matrix.mul_assoc]
      _ = ρ := by rw [hK1, hK2, Matrix.one_mul, Matrix.mul_one]
  have hsub_eq : ρ - D = localCongruence Uᴴ Iₙ (H - D_H) := by
    conv_lhs => rw [← hback]
    dsimp [D, localCongruence]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨D, inSchmidtCone_localCongruence Uᴴ Iₙ hDSep, ?_, fun x => ?_⟩
  · rw [hsub_eq]
    exact isPPT_localCongruence Uᴴ Iₙ hK_PPT
  · rw [hsub_eq]
    dsimp [localCongruence]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [kroneckerMap_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
      kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec]
    let y : Fin 2 → ℂ := U.mulVec x
    have hy_decomp : vecTensor y w =
        y 0 • vecTensor (Pi.single 0 1) w + y 1 • vecTensor (Pi.single 1 1) w := by
      have hy : y = y 0 • Pi.single (0 : Fin 2) 1 + y 1 • Pi.single (1 : Fin 2) 1 := by
        ext a; fin_cases a <;> simp
      conv_lhs => rw [hy]
      rw [vecTensor_add_left, vecTensor_smul_left, vecTensor_smul_left]
    change (kroneckerMap Uᴴ Iₙ).mulVec ((H - D_H).mulVec (vecTensor y w)) = 0
    rw [hy_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hKe₀, hKe₁, smul_zero, smul_zero, add_zero, Matrix.mulVec_zero]

/-- **Product-Kernel `2 ⊗ 2` PPT Separability**: every `2 ⊗ 2` PPT operator `ρ` having a nonzero
product vector `u ⊗ w` (`u ≠ 0`, `w ≠ 0`) in its kernel is separable (`IsSeparable ρ`). -/
theorem isSeparable_twoByTwo_of_product_kernel
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hPPT : IsPPT ρ)
    {u w : Fin 2 → ℂ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hker : ρ.mulVec (vecTensor u w) = 0) :
    IsSeparable ρ := by
  obtain ⟨D, hDSep, hKPPT, hKker⟩ := twoByN_ppt_product_kernel_peel hPPT hu w hker
  obtain ⟨V, r, hr_pos, hVR, hVL, hw_eq⟩ := exists_twoByTwo_unitary_align hw
  let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ρ - D
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := localCongruence I₂ V K
  have hL_psd : L.PosSemidef := localCongruence_posSemidef I₂ V hKPPT.1
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  have hL_col0 : ∀ x : Fin 2 → ℂ, L.mulVec (vecTensor x (Pi.single 0 1)) = 0 := by
    intro x
    have hKw0 : K.mulVec (vecTensor x (Vᴴ.mulVec (Pi.single 0 1))) = 0 := by
      have hx := hKker x
      rw [hw_eq, vecTensor_smul_right, Matrix.mulVec_smul] at hx
      exact (smul_eq_zero.mp hx).resolve_left hr_ne
    dsimp [L, localCongruence]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [kroneckerMap_conjTranspose, Matrix.conjTranspose_one,
      kroneckerMap_mulVec_vecTensor, Matrix.one_mulVec, hKw0, Matrix.mulVec_zero]
  obtain ⟨t, φ, hL_sum⟩ := (posSemidef_iff_exists_sum_pureProj L).mp hL_psd
  have hφ_zero0 : ∀ (a : Fin t) (i : Fin 2), φ a (i, 0) = 0 := by
    intro a i
    let eᵢ₀ : Fin 2 × Fin 2 → ℂ := vecTensor (Pi.single i 1) (Pi.single 0 1)
    have hL0 : L.mulVec eᵢ₀ = 0 := hL_col0 (Pi.single i 1)
    have hquad0 : star eᵢ₀ ⬝ᵥ L.mulVec eᵢ₀ = 0 := by rw [hL0, dotProduct_zero]
    rw [hL_sum, Matrix.sum_mulVec, dotProduct_sum] at hquad0
    have hsum_real : (∑ b : Fin t, Complex.normSq (star (φ b) ⬝ᵥ eᵢ₀)) = 0 := by
      have h1 : (∑ b : Fin t, star eᵢ₀ ⬝ᵥ (pureProj (φ b)).mulVec eᵢ₀) =
          ∑ b : Fin t, ((Complex.normSq (star (φ b) ⬝ᵥ eᵢ₀) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_dotProduct_pureProj_mulVec, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hquad0] at h1
      exact_mod_cast h1.symm
    have ha0 : Complex.normSq (star (φ a) ⬝ᵥ eᵢ₀) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hsum_real a
        (Finset.mem_univ a)
    have hdot : star (φ a) ⬝ᵥ eᵢ₀ = star (φ a (i, 0)) := by
      unfold dotProduct
      rw [Finset.sum_eq_single (i, 0)]
      · simp [eᵢ₀]
      · rintro ⟨i', j'⟩ _ hne
        simp only [eᵢ₀, vecTensor_apply, Pi.single_apply, Pi.star_apply]
        by_cases hi' : i' = i
        · subst hi'
          have hj' : j' ≠ 0 := fun h => hne (by subst h; rfl)
          simp [hj']
        · simp [hi']
      · intro h; exact absurd (Finset.mem_univ (i, 0)) h
    have hst0 := Complex.normSq_eq_zero.mp ha0
    rw [hdot] at hst0
    exact star_eq_zero.mp hst0
  have hLSep : IsSeparable L := by
    rw [hL_sum]
    refine ⟨t, φ, fun a => ?_, rfl⟩
    rw [hasSchmidtRankAtMost_one_iff]
    refine ⟨fun i => φ a (i, 1), Pi.single 1 1, ?_⟩
    ext ⟨i, j⟩
    fin_cases j
    · simp [vecTensor, hφ_zero0 a i]
    · simp [vecTensor]
  have hKSep : IsSeparable K := by
    have hback : localCongruence I₂ Vᴴ L = K := by
      dsimp [L, localCongruence]
      have hK1 : kroneckerMap I₂ Vᴴ * kroneckerMap I₂ V = 1 := by
        rw [kroneckerMap_mul, hVL]; simp [I₂]
      have hK2 : (kroneckerMap I₂ V)ᴴ * (kroneckerMap I₂ Vᴴ)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hK1, Matrix.conjTranspose_one]
      calc
        kroneckerMap I₂ Vᴴ * (kroneckerMap I₂ V * K * (kroneckerMap I₂ V)ᴴ) *
            (kroneckerMap I₂ Vᴴ)ᴴ
            = (kroneckerMap I₂ Vᴴ * kroneckerMap I₂ V) * K *
                ((kroneckerMap I₂ V)ᴴ * (kroneckerMap I₂ Vᴴ)ᴴ) := by
              simp [Matrix.mul_assoc]
        _ = K := by rw [hK1, hK2, Matrix.one_mul, Matrix.mul_one]
    rw [← hback]
    exact inSchmidtCone_localCongruence I₂ Vᴴ hLSep
  have hρ_eq : ρ = K + D := by dsimp [K]; abel
  rw [hρ_eq]
  exact inSchmidtCone_add hKSep hDSep


end TruthMines.QuquartPPTSchmidtNumber
