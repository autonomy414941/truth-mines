import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection

/-!
# Direct Rank-`2` Decomposition Obstructions, `k × k` CP Compressions, and Collective Cancellation

Advances both the **positive-map compression / `2 ⊗ n` product-kernel route** and the **direct
rank-`2` decomposition route** for **Open Quantum Problems E35**
(`https://openquantumproblems.com/p/E35`):

## Main results
1. **Peres' Pure-State PPT Separability Theorem**
   (`isPPT_pureProj_iff_hasSchmidtRankAtMost_one`, `isPPT_pureProj_iff_isSeparable`):
   a rank-at-most-one projection `pureProj ψ` has positive partial transpose if and only if `ψ` has
   Schmidt rank at most `1`. Consequently, *no* pure vector of Schmidt rank `2` has a positive
   partial transpose—every rank-`2` decomposition of an entangled PPT state must achieve positive
   partial transposition via **collective cancellation** of negative partial-transpose eigenvalues.
2. **Exact Characterization of `k`-Positive Maps via `k × k` Completely Positive Compressions**
   (`compressMap`, `choiMatrix_compressMap`, `isKPositive_iff_forall_compressMap_isCompletelyPositive`,
   `isDecomposableMap_compressMap`; Choi / Yang–Leung–Tang `arXiv:1603.03534`, Proposition 2.1):
   a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` is `k`-positive if and only if every `k × k` compression
   `Y ↦ Φ(V Y Vᴴ)` (`V : Matrix m (Fin k) ℂ`) is completely positive (`choiMatrix ≥ 0`).
3. **Arbitrary Nonzero Product-Kernel `2 ⊗ n` PPT Schur Peeling and `2 ⊗ 2` Kernel Separability**
   (`twoByN_ppt_product_kernel_peel`, `isSeparable_twoByTwo_of_product_kernel`):
   lifts Lee's computational-basis `2 ⊗ n` two-block Schur reduction (`LocalProjection.lean`) via
   an explicit `2 × 2` complex unitary rotation to peel *any* nonzero product kernel vector
   `u ⊗ w ∈ ker ρ` (`u : Fin 2 → ℂ`, `u ≠ 0`) onto `ℂ² ⊗ wᗮ`, and deduces separability of every
   `2 ⊗ 2` PPT operator with a nonzero product vector in its kernel.
4. **Universal Pure-State Unsubtractability of UPB States vs. Exact Collective Rank-`2`
   Decomposition on `ℂ⁴ ⊗ ℂ⁴`**
   (`IsUnextendibleProductFamily`, `IsPureUnsubtractablePPT`,
   `not_isSeparable_of_unextendible_product_kernel`,
   `isPureUnsubtractablePPT_of_unextendible_product_kernel`, `genTiles2QuquartState_theorem`):
   proves that *every* bipartite PPT operator whose kernel contains an unextendible product family
   is strictly pure-state unsubtractable (`ρ - t |ψ⟩⟨ψ|` is never PPT for any `t > 0` and `ψ ≠ 0`
   of arbitrary Schmidt rank `1, 2, 3, …`), ruling out all iterative pure-state PPT peeling schemes,
   yet constructs and machine-checks an explicit `18`-term `ℤ₄`-orbit integer Schmidt-rank-`2`
   decomposition of the birank-`(7, 7)` `4 ⊗ 4` real UPB state `genTiles2QuquartState`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Peres' pure-state PPT separability theorem -/

private theorem single_dotProduct_mulVec_single {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (p q : α) :
    star (Pi.single p (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single q (1 : ℂ)) = M p q := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- **Peres' Pure-State `2 × 2` Minor Vanishing Lemma**: if `pureProj ψ` has positive partial
transpose (`(partialTransposeB (pureProj ψ)).PosSemidef`), then every `2 × 2` minor of `ψ`
vanishes (`ψ (i₀, j₀) * ψ (i, j) = ψ (i₀, j) * ψ (i, j₀)`). -/
theorem pureProj_isPPT_two_by_two_minor_eq {m n : Type*} [Fintype m] [Fintype n]
    {ψ : m × n → ℂ} (hPT : (partialTransposeB (pureProj ψ)).PosSemidef)
    (i₀ i : m) (j₀ j : n) :
    ψ (i₀, j₀) * ψ (i, j) = ψ (i₀, j) * ψ (i, j₀) := by
  classical
  let M : Matrix (m × n) (m × n) ℂ := partialTransposeB (pureProj ψ)
  let e : m × n → (m × n → ℂ) := fun p => Pi.single p (1 : ℂ)
  let c₁ : ℂ := star (ψ (i, j₀))
  let c₂ : ℂ := -star (ψ (i₀, j₀))
  let c₃ : ℂ := star (ψ (i, j))
  let c₄ : ℂ := -star (ψ (i₀, j))
  let x : m × n → ℂ :=
    (c₁ • e (i₀, j₀) + c₂ • e (i, j₀)) + (c₃ • e (i₀, j) + c₄ • e (i, j))
  have hnn : 0 ≤ star x ⬝ᵥ M.mulVec x := hPT.dotProduct_mulVec_nonneg x
  have hB : ∀ p q : m × n, star (e p) ⬝ᵥ M.mulVec (e q) = ψ (p.1, q.2) * star (ψ (q.1, p.2)) := by
    intro p q
    rw [single_dotProduct_mulVec_single]
    rfl
  have hexp : star x ⬝ᵥ M.mulVec x =
      -((2 : ℂ) * ((Complex.normSq (ψ (i₀, j₀) * ψ (i, j) - ψ (i₀, j) * ψ (i, j₀)) : ℝ) : ℂ)) := by
    dsimp [x]
    simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hB]
    dsimp [c₁, c₂, c₃, c₄]
    have hns : ((Complex.normSq (ψ (i₀, j₀) * ψ (i, j) - ψ (i₀, j) * ψ (i, j₀)) : ℝ) : ℂ) =
        (ψ (i₀, j₀) * ψ (i, j) - ψ (i₀, j) * ψ (i, j₀)) *
          star (ψ (i₀, j₀) * ψ (i, j) - ψ (i₀, j) * ψ (i, j₀)) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hns]
    simp only [Complex.star_def, map_neg, map_sub, map_mul, Complex.conj_conj]
    ring
  rw [hexp] at hnn
  have hre : 0 ≤ -(2 * Complex.normSq (ψ (i₀, j₀) * ψ (i, j) - ψ (i₀, j) * ψ (i, j₀))) := by
    have h1 := (Complex.nonneg_iff.mp hnn).1
    simpa using h1
  have hle : Complex.normSq (ψ (i₀, j₀) * ψ (i, j) - ψ (i₀, j) * ψ (i, j₀)) ≤ 0 := by
    linarith
  have hzero : Complex.normSq (ψ (i₀, j₀) * ψ (i, j) - ψ (i₀, j) * ψ (i, j₀)) = 0 :=
    le_antisymm hle (Complex.normSq_nonneg _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hzero)

/-- **Peres' Pure-State PPT Separability Theorem**: a pure projection `pureProj ψ` has positive
partial transpose (`IsPPT (pureProj ψ)`) if and only if `ψ` has Schmidt rank at most `1`. -/
theorem isPPT_pureProj_iff_hasSchmidtRankAtMost_one {m n : Type*} [Fintype m] [Fintype n]
    (ψ : m × n → ℂ) :
    IsPPT (pureProj ψ) ↔ HasSchmidtRankAtMost 1 ψ := by
  constructor
  · intro hPPT
    by_cases hψ : ψ = 0
    · subst hψ; exact hasSchmidtRankAtMost_zero 1
    · have hex : ∃ p : m × n, ψ p ≠ 0 := by
        by_contra hall
        apply hψ
        ext p
        by_contra hp
        exact hall ⟨p, hp⟩
      rcases hex with ⟨⟨i₀, j₀⟩, h0⟩
      rw [hasSchmidtRankAtMost_one_iff]
      refine ⟨fun i => ψ (i, j₀), fun j => (ψ (i₀, j₀))⁻¹ * ψ (i₀, j), ?_⟩
      ext ⟨i, j⟩
      rw [vecTensor_apply]
      have hminor := pureProj_isPPT_two_by_two_minor_eq hPPT.2 i₀ i j₀ j
      calc
        ψ (i, j) = (ψ (i₀, j₀))⁻¹ * (ψ (i₀, j₀) * ψ (i, j)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        _ = (ψ (i₀, j₀))⁻¹ * (ψ (i₀, j) * ψ (i, j₀)) := by rw [hminor]
        _ = ψ (i, j₀) * ((ψ (i₀, j₀))⁻¹ * ψ (i₀, j)) := by ring
  · intro hSR
    exact isSeparable_isPPT (inSchmidtCone_pureProj hSR)

/-- A rank-at-most-one outer product `pureProj ψ` is `IsPPT` if and only if it is `IsSeparable`. -/
theorem isPPT_pureProj_iff_isSeparable {m n : Type*} [Fintype m] [Fintype n]
    (ψ : m × n → ℂ) :
    IsPPT (pureProj ψ) ↔ IsSeparable (pureProj ψ) := by
  constructor
  · intro h
    exact inSchmidtCone_pureProj ((isPPT_pureProj_iff_hasSchmidtRankAtMost_one ψ).mp h)
  · exact isSeparable_isPPT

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

/-- Decomposability is preserved under every `k × k` compression `compressMap V Φ`. -/
theorem isDecomposableMap_compressMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k : ℕ}
    (V : Matrix m (Fin k) ℂ)
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsDecomposableMap Φ) :
    IsDecomposableMap (compressMap V Φ) := by
  rcases hΦ with ⟨Φ₁, Φ₂, hCP₁, hCP₂, rfl⟩
  refine ⟨compressMap V Φ₁, compressMap (Vᴴ)ᵀ Φ₂, ?_, ?_, ?_⟩
  · exact (isKPositive_iff_forall_compressMap_isCompletelyPositive k Φ₁).mp
      (isKPositive_of_isCompletelyPositive hCP₁ k) V
  · exact (isKPositive_iff_forall_compressMap_isCompletelyPositive k Φ₂).mp
      (isKPositive_of_isCompletelyPositive hCP₂ k) (Vᴴ)ᵀ
  · ext Y j₁ j₂
    have hmat : (V * Y * Vᴴ)ᵀ = (Vᴴ)ᵀ * Yᵀ * ((Vᴴ)ᵀ)ᴴ := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        star_star]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    change Φ₁ (V * Y * Vᴴ) j₁ j₂ + Φ₂ (V * Y * Vᴴ)ᵀ j₁ j₂ =
      Φ₁ (V * Y * Vᴴ) j₁ j₂ + Φ₂ ((Vᴴ)ᵀ * Yᵀ * ((Vᴴ)ᵀ)ᴴ) j₁ j₂
    rw [hmat]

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

/-! ### Section 4: Universal pure-state unsubtractability of UPB states vs. collective rank-`2` cancellation -/

/-- An indexed family of product vectors `{x_a ⊗ y_a}_{a ∈ ι}` is **unextendible** if no nonzero
product vector `u ⊗ v` is orthogonal to every member of the family. -/
def IsUnextendibleProductFamily {m n ι : Type*} [Fintype m] [Fintype n]
    (x : ι → m → ℂ) (y : ι → n → ℂ) : Prop :=
  ∀ (u : m → ℂ) (v : n → ℂ),
    (∀ a : ι, star (vecTensor (x a) (y a)) ⬝ᵥ vecTensor u v = 0) → vecTensor u v = 0

/-- A PPT operator `ρ` is a **PPT edge state** (Lewenstein–Kraus–Cirac–Horodecki 2000) if no
nonzero product projection `t • |u ⊗ v⟩⟨u ⊗ v|` (`t > 0`) can be subtracted from `ρ` while keeping
`ρ - t • |u ⊗ v⟩⟨u ⊗ v|` inside `IsPPT`. -/
def IsPPTEdgeState {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∀ (t : ℝ) (u : m → ℂ) (v : n → ℂ),
    0 < t → IsPPT (ρ - (t : ℂ) • pureProj (vecTensor u v)) → vecTensor u v = 0

/-- A PPT operator `ρ` is **pure-state unsubtractable** if *no* nonzero pure projection
`t • |ψ⟩⟨ψ|` (`t > 0`) of *any* Schmidt rank (`1, 2, 3, …`) can be subtracted from `ρ` while
keeping `ρ - t • |ψ⟩⟨ψ|` inside `IsPPT`. -/
def IsPureUnsubtractablePPT {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∀ (t : ℝ) (ψ : m × n → ℂ),
    0 < t → IsPPT (ρ - (t : ℂ) • pureProj ψ) → ψ = 0

theorem isPPTEdgeState_of_isPureUnsubtractablePPT {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (h : IsPureUnsubtractablePPT ρ) :
    IsPPTEdgeState ρ :=
  fun t u v ht hsub => h t (vecTensor u v) ht hsub

/-- **UPB Bound-Entanglement Theorem** (Bennett et al., *Phys. Rev. Lett.* **82**, 5385, 1999):
any nonzero positive semidefinite operator `ρ` whose kernel contains an unextendible product
family `{x_a ⊗ y_a}` is entangled (`¬ IsSeparable ρ`). -/
theorem not_isSeparable_of_unextendible_product_kernel {m n ι : Type*}
    [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ_ne : ρ ≠ 0)
    {x : ι → m → ℂ} {y : ι → n → ℂ}
    (hunext : IsUnextendibleProductFamily x y)
    (hker : ∀ a : ι, ρ.mulVec (vecTensor (x a) (y a)) = 0) :
    ¬ IsSeparable ρ := by
  intro hsep
  obtain ⟨t, u, v, hsum⟩ := (isSeparable_iff_exists_sum_product ρ).mp hsep
  have hall_zero : ∀ r : Fin t, vecTensor (u r) (v r) = 0 := by
    intro r
    refine hunext (u r) (v r) fun a => ?_
    let z : m × n → ℂ := vecTensor (x a) (y a)
    have hz0 : star z ⬝ᵥ ρ.mulVec z = 0 := by rw [hker a, dotProduct_zero]
    rw [hsum, Matrix.sum_mulVec, dotProduct_sum] at hz0
    have hreal : (∑ s : Fin t, Complex.normSq (star (vecTensor (u s) (v s)) ⬝ᵥ z)) = 0 := by
      have h1 : (∑ s : Fin t, star z ⬝ᵥ (pureProj (vecTensor (u s) (v s))).mulVec z) =
          ∑ s : Fin t, ((Complex.normSq (star (vecTensor (u s) (v s)) ⬝ᵥ z) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [star_dotProduct_pureProj_mulVec, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hz0] at h1
      exact_mod_cast h1.symm
    have hr0 : Complex.normSq (star (vecTensor (u r) (v r)) ⬝ᵥ z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Complex.normSq_nonneg _).mp hreal r
        (Finset.mem_univ r)
    have hconj : star z ⬝ᵥ vecTensor (u r) (v r) =
        star (star (vecTensor (u r) (v r)) ⬝ᵥ z) := by
      simp [dotProduct, mul_comm]
    rw [hconj, Complex.normSq_eq_zero.mp hr0, star_zero]
  apply hρ_ne
  rw [hsum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [hall_zero r, pureProj_zero]

/-- **Partial-Transpose Rank-One Action on Conjugate Product Vectors**:
`((pureProj ψ)^{T_B} (x ⊗ star y)) (i₀, j₀) = (⟨y, ψ(i₀, ·)⟩) * star (⟨x, ψ(·, j₀)⟩)`. -/
theorem partialTransposeB_pureProj_mulVec_conj_product {m n : Type*} [Fintype m] [Fintype n]
    (ψ : m × n → ℂ) (x : m → ℂ) (y : n → ℂ) (i₀ : m) (j₀ : n) :
    ((partialTransposeB (pureProj ψ)).mulVec (vecTensor x (star y))) (i₀, j₀) =
      (star y ⬝ᵥ fun j => ψ (i₀, j)) * star (star x ⬝ᵥ fun i => ψ (i, j₀)) := by
  simp only [Matrix.mulVec, dotProduct, partialTransposeB, pureProj_apply, vecTensor_apply,
    Pi.star_apply, star_star, star_sum, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  calc
    (∑ i₂ : m, ∑ j₂ : n, ψ (i₀, j₂) * star (ψ (i₂, j₀)) * (x i₂ * star (y j₂)))
        = ∑ j₂ : n, ∑ i₂ : m, (star (y j₂) * ψ (i₀, j₂)) * (x i₂ * star (ψ (i₂, j₀))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i₂ _ => by ring
    _ = ∑ j₂ : n, (star (y j₂) * ψ (i₀, j₂)) * ∑ i₂ : m, x i₂ * star (ψ (i₂, j₀)) := by
          refine Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm

/-- **Universal Pure-State Unsubtractability of UPB States**:
if a bipartite `IsPPT` operator `ρ` has an unextendible product family `{x_a ⊗ y_a}` in its
kernel, then `ρ` is strictly pure-state unsubtractable (`IsPureUnsubtractablePPT ρ`): for every
`t > 0` and every nonzero vector `ψ` of *arbitrary* Schmidt rank `1, 2, 3, …`,
`ρ - (t : ℂ) • pureProj ψ` is *never* `IsPPT`. -/
theorem isPureUnsubtractablePPT_of_unextendible_product_kernel {m n ι : Type*}
    [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hPPT : IsPPT ρ)
    {x : ι → m → ℂ} {y : ι → n → ℂ}
    (hunext : IsUnextendibleProductFamily x y)
    (hker : ∀ a : ι, ρ.mulVec (vecTensor (x a) (y a)) = 0) :
    IsPureUnsubtractablePPT ρ := by
  intro t ψ ht hsub
  by_contra hψ
  have hex : ∃ p : m × n, ψ p ≠ 0 := by
    by_contra hall
    apply hψ
    ext p
    by_contra hp
    exact hall ⟨p, hp⟩
  rcases hex with ⟨⟨i₀, j₀⟩, h0⟩
  let u : m → ℂ := fun i => ψ (i, j₀)
  let v : n → ℂ := fun j => ψ (i₀, j)
  have huv_ne : vecTensor u v ≠ 0 := by
    intro hzero
    have := congrFun hzero (i₀, j₀)
    simp only [vecTensor_apply, Pi.zero_apply, u, v] at this
    exact mul_ne_zero h0 h0 this
  apply huv_ne
  refine hunext u v fun a => ?_
  let z : m × n → ℂ := vecTensor (x a) (y a)
  let w : m × n → ℂ := vecTensor (x a) (star (y a))
  -- Step 1: `ψ ⊥ z` from `(ρ - t |ψ⟩⟨ψ|).PosSemidef` and `z ∈ ker ρ`.
  have hψz : star ψ ⬝ᵥ z = 0 := by
    have hnn := hsub.1.dotProduct_mulVec_nonneg z
    rw [Matrix.sub_mulVec, hker a, zero_sub, dotProduct_neg, Matrix.smul_mulVec,
      dotProduct_smul, star_dotProduct_pureProj_mulVec, smul_eq_mul] at hnn
    have hre : 0 ≤ -(t * Complex.normSq (star ψ ⬝ᵥ z)) := by
      have hns : star (star ψ ⬝ᵥ z) * (star ψ ⬝ᵥ z) =
          ((Complex.normSq (star ψ ⬝ᵥ z) : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hns] at hnn
      have h1 := (Complex.nonneg_iff.mp hnn).1
      simpa using h1
    have hns_le : Complex.normSq (star ψ ⬝ᵥ z) ≤ 0 := by
      nlinarith
    exact Complex.normSq_eq_zero.mp (le_antisymm hns_le (Complex.normSq_nonneg _))
  have hzx : star z ⬝ᵥ ψ = 0 := by
    have hconj : star z ⬝ᵥ ψ = star (star ψ ⬝ᵥ z) := by simp [dotProduct, mul_comm]
    rw [hconj, hψz, star_zero]
  -- Step 2: `w ∈ ker (partialTransposeB ρ)` and `w ∈ ker (partialTransposeB (ρ - t |ψ⟩⟨ψ|))`.
  have hPTρ_w : (partialTransposeB ρ).mulVec w = 0 :=
    partialTransposeB_mulVec_conj_product_zero hPPT (x a) (y a) (hker a)
  have hPTψ_quad : star w ⬝ᵥ (partialTransposeB (pureProj ψ)).mulVec w = 0 := by
    have hEq : star w ⬝ᵥ (partialTransposeB (pureProj ψ)).mulVec w =
        (star z ⬝ᵥ ψ) * star (star z ⬝ᵥ ψ) := by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      have hpw : ∀ i₁ : m, ∀ j₁ : n,
          ((partialTransposeB (pureProj ψ)).mulVec w) (i₁, j₁) =
            (star (y a) ⬝ᵥ fun j => ψ (i₁, j)) * star (star (x a) ⬝ᵥ fun i => ψ (i, j₁)) :=
        fun i₁ j₁ => partialTransposeB_pureProj_mulVec_conj_product ψ (x a) (y a) i₁ j₁
      simp_rw [hpw]
      have hL : (∑ i₁ : m, ∑ j₁ : n,
          star w (i₁, j₁) *
            ((star (y a) ⬝ᵥ fun j => ψ (i₁, j)) * star (star (x a) ⬝ᵥ fun i => ψ (i, j₁)))) =
          (∑ i₁ : m, star (x a i₁) * (star (y a) ⬝ᵥ fun j => ψ (i₁, j))) *
            (∑ j₁ : n, y a j₁ * star (star (x a) ⬝ᵥ fun i => ψ (i, j₁))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        simp only [w, vecTensor_apply, Pi.star_apply, star_mul', star_star]
        ring
      rw [hL]
      have hfac1 : (∑ i₁ : m, star (x a i₁) * (star (y a) ⬝ᵥ fun j => ψ (i₁, j))) =
          star z ⬝ᵥ ψ := by
        simp only [dotProduct, z, vecTensor_apply, Pi.star_apply, star_mul', Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => by ring
      have hfac2 : (∑ j₁ : n, y a j₁ * star (star (x a) ⬝ᵥ fun i => ψ (i, j₁))) =
          star (star z ⬝ᵥ ψ) := by
        simp only [dotProduct, z, vecTensor_apply, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₁ _ => by ring
      rw [hfac1, hfac2]
      rfl
    rw [hEq, hzx, zero_mul]
  have hM_quad0 : star w ⬝ᵥ (partialTransposeB (ρ - (t : ℂ) • pureProj ψ)).mulVec w = 0 := by
    rw [partialTransposeB_sub, partialTransposeB_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      hPTρ_w, zero_sub, dotProduct_neg, dotProduct_smul, hPTψ_quad, smul_zero, neg_zero]
  have hM_w0 : (partialTransposeB (ρ - (t : ℂ) • pureProj ψ)).mulVec w = 0 :=
    (posSemidef_dotProduct_mulVec_eq_zero_iff hsub.2 w).mp hM_quad0
  have hPTψ_w0 : (partialTransposeB (pureProj ψ)).mulVec w = 0 := by
    rw [partialTransposeB_sub, partialTransposeB_smul, Matrix.sub_mulVec, hPTρ_w, zero_sub,
      neg_eq_zero, Matrix.smul_mulVec] at hM_w0
    exact (smul_eq_zero.mp hM_w0).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  -- Step 3: Evaluate `((pureProj ψ)^{T_B} w) (i₀, j₀) = 0` to get `⟨x_a ⊗ y_a, u ⊗ v⟩ = 0`!
  have hentry := congrFun hPTψ_w0 (i₀, j₀)
  rw [Pi.zero_apply, partialTransposeB_pureProj_mulVec_conj_product] at hentry
  rw [star_vecTensor_dotProduct_vecTensor]
  rcases mul_eq_zero.mp hentry with hR | hL
  · change (star (x a) ⬝ᵥ u) * (star (y a) ⬝ᵥ v) = 0
    have hv0 : star (y a) ⬝ᵥ v = 0 := hR
    rw [hv0, mul_zero]
  · change (star (x a) ⬝ᵥ u) * (star (y a) ⬝ᵥ v) = 0
    have hu0 : star (x a) ⬝ᵥ u = 0 := star_eq_zero.mp hL
    rw [hu0, zero_mul]

/-! ### Concrete `4 ⊗ 4` real UPB state `genTiles2QuquartState`: unsubtractable yet exact `SR ≤ 2` -/

/-- Cyclic `ℤ₄`-shift `(shift4 s u) i = u (i - s)` on `Fin 4`. -/
def shift4 {α : Type*} (s : Fin 4) (u : Fin 4 → α) : Fin 4 → α :=
  fun i => u (i - s)

/-- Integer left factors `x_a : Fin 4 → ℤ` (`a : Fin 9`) of the `9`-vector real `4 ⊗ 4` UPB
`{H_0, H_1, H_2, H_3, V_0, V_1, V_2, V_3, S}`. -/
def genTiles2UPBXZ (a : Fin 9) : Fin 4 → ℤ :=
  if h1 : a.1 < 4 then
    let k : Fin 4 := ⟨a.1, h1⟩
    fun i => if i = k then 1 else 0
  else if h2 : a.1 < 8 then
    let k : Fin 4 := ⟨a.1 - 4, by omega⟩
    fun i => (if i = k then 1 else 0) - (if i = k + 1 then 1 else 0)
  else
    fun _ => 1

/-- Integer right factors `y_a : Fin 4 → ℤ` (`a : Fin 9`) of the `9`-vector real `4 ⊗ 4` UPB
`{H_0, H_1, H_2, H_3, V_0, V_1, V_2, V_3, S}`. -/
def genTiles2UPBYZ (a : Fin 9) : Fin 4 → ℤ :=
  if h1 : a.1 < 4 then
    let k : Fin 4 := ⟨a.1, h1⟩
    fun j => (if j = k + 1 then 1 else 0) - (if j = k + 2 then 1 else 0)
  else if h2 : a.1 < 8 then
    let k : Fin 4 := ⟨a.1 - 4, by omega⟩
    fun j => if j = k then 1 else 0
  else
    fun _ => 1

/-- Complex left factors `genTiles2UPBX : Fin 9 → Fin 4 → ℂ` of the `4 ⊗ 4` real UPB. -/
def genTiles2UPBX (a : Fin 9) : Fin 4 → ℂ :=
  fun i => (genTiles2UPBXZ a i : ℂ)

/-- Complex right factors `genTiles2UPBY : Fin 9 → Fin 4 → ℂ` of the `4 ⊗ 4` real UPB. -/
def genTiles2UPBY (a : Fin 9) : Fin 4 → ℂ :=
  fun j => (genTiles2UPBYZ a j : ℂ)

/-- Integer weight `8` on each length-`2` domino vector `H_k, V_k` and `1` on the norm-`16`
stopper `S`, so `16 I - ∑_a w_a |z_a⟩⟨z_a| = 16 (I - P_UPB)`. -/
def genTiles2UPBWeightZ (a : Fin 9) : ℤ :=
  if a.1 < 8 then 8 else 1

/-- Unnormalized integer matrix `R_int = 16 I_{16} - 8 ∑_{k=0}^3 (|H_k⟩⟨H_k| + |V_k⟩⟨V_k|) - |S⟩⟨S|`
of the birank-`(7, 7)` two-ququart UPB complement state (`Tr R_int = 112`). -/
def genTiles2IntZ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℤ :=
  fun p q =>
    (if p = q then 16 else 0) -
      ∑ a : Fin 9,
        genTiles2UPBWeightZ a *
          (genTiles2UPBXZ a p.1 * genTiles2UPBYZ a p.2) *
          (genTiles2UPBXZ a q.1 * genTiles2UPBYZ a q.2)

/-- Positive integer weights `(3, 4, 56, 56, 168)` across the `18` `ℤ₄`-orbit terms of the exact
Schmidt-rank-`2` decomposition of `84 • genTiles2IntZ`. -/
def genTiles2SR2WeightZ (idx : Fin 18) : ℤ :=
  if idx.1 < 4 then 3
  else if idx.1 < 8 then 4
  else if idx.1 < 10 then 56
  else if idx.1 < 14 then 56
  else 168

/-- First local factor `u₁` (`Fin 18 → Fin 4 → ℤ`) of the `18` rank-`2` integer orbit vectors. -/
def genTiles2SR2U1Z (idx : Fin 18) : Fin 4 → ℤ :=
  if h1 : idx.1 < 4 then shift4 ⟨idx.1, h1⟩ ![1, 1, 1, 1]
  else if h2 : idx.1 < 8 then shift4 ⟨idx.1 - 4, by omega⟩ ![1, 0, 0, 1]
  else if h3 : idx.1 < 10 then shift4 ⟨idx.1 - 8, by omega⟩ ![1, 0, 0, -1]
  else if h4 : idx.1 < 14 then shift4 ⟨idx.1 - 10, by omega⟩ ![1, 0, 0, 0]
  else shift4 ⟨idx.1 - 14, by omega⟩ ![1, 0, 0, 0]

/-- First local factor `v₁` (`Fin 18 → Fin 4 → ℤ`) of the `18` rank-`2` integer orbit vectors. -/
def genTiles2SR2V1Z (idx : Fin 18) : Fin 4 → ℤ :=
  if h1 : idx.1 < 4 then shift4 ⟨idx.1, h1⟩ ![-1, -1, -1, -1]
  else if h2 : idx.1 < 8 then shift4 ⟨idx.1 - 4, by omega⟩ ![-1, -1, -1, 6]
  else if h3 : idx.1 < 10 then shift4 ⟨idx.1 - 8, by omega⟩ ![-1, -1, -1, 0]
  else if h4 : idx.1 < 14 then shift4 ⟨idx.1 - 10, by omega⟩ ![0, -1, -1, 2]
  else shift4 ⟨idx.1 - 14, by omega⟩ ![0, -1, -1, 0]

/-- Second local factor `u₂` (`Fin 18 → Fin 4 → ℤ`) of the `18` rank-`2` integer orbit vectors. -/
def genTiles2SR2U2Z (idx : Fin 18) : Fin 4 → ℤ :=
  if h1 : idx.1 < 4 then shift4 ⟨idx.1, h1⟩ ![1, 0, 0, 1]
  else if h2 : idx.1 < 8 then shift4 ⟨idx.1 - 4, by omega⟩ ![0, 1, 1, 0]
  else if h3 : idx.1 < 10 then shift4 ⟨idx.1 - 8, by omega⟩ ![0, 1, -1, 0]
  else if h4 : idx.1 < 14 then shift4 ⟨idx.1 - 10, by omega⟩ ![0, 0, 0, 1]
  else shift4 ⟨idx.1 - 14, by omega⟩ ![0, 0, 0, 1]

/-- Second local factor `v₂` (`Fin 18 → Fin 4 → ℤ`) of the `18` rank-`2` integer orbit vectors. -/
def genTiles2SR2V2Z (idx : Fin 18) : Fin 4 → ℤ :=
  if h1 : idx.1 < 4 then shift4 ⟨idx.1, h1⟩ ![0, 0, 0, 8]
  else if h2 : idx.1 < 8 then shift4 ⟨idx.1 - 4, by omega⟩ ![-1, 0, -1, -1]
  else if h3 : idx.1 < 10 then shift4 ⟨idx.1 - 8, by omega⟩ ![-1, 0, -1, -1]
  else if h4 : idx.1 < 14 then shift4 ⟨idx.1 - 10, by omega⟩ ![-1, -1, 0, 2]
  else shift4 ⟨idx.1 - 14, by omega⟩ ![1, 1, 0, 0]

/-- The `18` integer Schmidt-rank-`2` vectors `ψ_j = u₁_j ⊗ v₁_j + u₂_j ⊗ v₂_j` on `Fin 4 × Fin 4`. -/
def genTiles2SR2VecZ (idx : Fin 18) (p : Fin 4 × Fin 4) : ℤ :=
  genTiles2SR2U1Z idx p.1 * genTiles2SR2V1Z idx p.2 +
    genTiles2SR2U2Z idx p.1 * genTiles2SR2V2Z idx p.2

/-- Integer matrix `∑_{j=0}^{17} w_j |ψ_j⟩⟨ψ_j|` of the `18`-term Schmidt-rank-`2` ensemble. -/
def genTiles2SR2SumZ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℤ :=
  fun p q => ∑ idx : Fin 18, genTiles2SR2WeightZ idx * genTiles2SR2VecZ idx p * genTiles2SR2VecZ idx q

private theorem genTiles2IntZ_eq_sr2SumZ :
    ∀ (i₁ j₁ i₂ j₂ : Fin 4),
      (84 : ℤ) * genTiles2IntZ (i₁, j₁) (i₂, j₂) = genTiles2SR2SumZ (i₁, j₁) (i₂, j₂) := by
  decide

private theorem genTiles2IntZ_trace :
    (∑ p : Fin 4 × Fin 4, genTiles2IntZ p p) = 112 := by
  decide

private theorem genTiles2IntZ_pt_self :
    ∀ (i₁ j₁ i₂ j₂ : Fin 4),
      genTiles2IntZ (i₁, j₂) (i₂, j₁) = genTiles2IntZ (i₁, j₁) (i₂, j₂) := by
  decide

private theorem genTiles2IntZ_mulVec_upb_zero :
    ∀ (a : Fin 9) (p : Fin 4 × Fin 4),
      (∑ q : Fin 4 × Fin 4, genTiles2IntZ p q * (genTiles2UPBXZ a q.1 * genTiles2UPBYZ a q.2)) = 0 := by
  decide

/-- Complex unnormalized matrix `genTiles2Raw : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ`. -/
def genTiles2Raw : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  fun p q => (genTiles2IntZ p q : ℂ)

/-- Normalized birank-`(7, 7)` two-ququart real UPB density state
`genTiles2QuquartState = (1 / 112) • genTiles2Raw`. -/
noncomputable def genTiles2QuquartState : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  (((112 : ℝ)⁻¹ : ℝ) : ℂ) • genTiles2Raw

private theorem genTiles2_step_contradiction
    {u v : Fin 4 → ℂ} (hv_ne : v ≠ 0)
    (hH : ∀ k : Fin 4, u k * (v (k + 1) - v (k + 2)) = 0)
    (hV : ∀ k : Fin 4, (u k - u (k + 1)) * v k = 0)
    (hS : (u 0 + u 1 + u 2 + u 3) * (v 0 + v 1 + v 2 + v 3) = 0)
    (hu0 : u 0 ≠ 0) (hu1 : u 1 = 0) : False := by
  have hv0 : v 0 = 0 := by
    have h := hV 0
    have h01 : (0 : Fin 4) + 1 = 1 := rfl
    rw [h01, hu1, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hu0
  have hv12 : v 1 = v 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hH 0)).resolve_left hu0)
  by_cases hu3 : u 3 = 0
  · have hv3 : v 3 = 0 := by
      have h := hV 3
      have h31 : (3 : Fin 4) + 1 = 0 := rfl
      rw [h31, hu3, zero_sub, neg_mul, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hu0
    have hv1_ne : v 1 ≠ 0 := by
      intro hv1
      apply hv_ne
      ext j
      fin_cases j
      · exact hv0
      · exact hv1
      · exact hv12.symm.trans hv1
      · exact hv3
    have hu2 : u 2 = 0 := by
      have h := hV 1
      have h12 : (1 : Fin 4) + 1 = 2 := rfl
      rw [h12, hu1, zero_sub, neg_mul, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hv1_ne
    have hsum_u : u 0 + u 1 + u 2 + u 3 = u 0 := by rw [hu1, hu2, hu3]; ring
    have hsum_v : v 0 + v 1 + v 2 + v 3 = (2 : ℂ) * v 1 := by rw [hv0, ← hv12, hv3]; ring
    rw [hsum_u, hsum_v] at hS
    exact mul_ne_zero hu0 (mul_ne_zero (by norm_num) hv1_ne) hS
  · have hv01 : v 0 = v 1 := by
      have h := hH 3
      have h31 : (3 : Fin 4) + 1 = 0 := rfl
      have h32 : (3 : Fin 4) + 2 = 1 := rfl
      rw [h31, h32] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hu3)
    have hv1 : v 1 = 0 := hv01.symm.trans hv0
    have hv2 : v 2 = 0 := hv12.symm.trans hv1
    have hv3_ne : v 3 ≠ 0 := by
      intro hv3
      apply hv_ne
      ext j
      fin_cases j
      · exact hv0
      · exact hv1
      · exact hv2
      · exact hv3
    have hu2 : u 2 = 0 := by
      have h := hH 2
      have h21 : (2 : Fin 4) + 1 = 3 := rfl
      have h22 : (2 : Fin 4) + 2 = 0 := rfl
      rw [h21, h22, hv0, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hv3_ne
    have hu30 : u 3 = u 0 := by
      have h := hV 3
      have h31 : (3 : Fin 4) + 1 = 0 := rfl
      rw [h31] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv3_ne)
    have hsum_u : u 0 + u 1 + u 2 + u 3 = (2 : ℂ) * u 0 := by rw [hu1, hu2, hu30]; ring
    have hsum_v : v 0 + v 1 + v 2 + v 3 = v 3 := by rw [hv0, hv1, hv2]; ring
    rw [hsum_u, hsum_v] at hS
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu0) hv3_ne hS

/-- The `9`-vector real `4 ⊗ 4` UPB `(genTiles2UPBX, genTiles2UPBY)` is unextendible over `ℂ`. -/
theorem genTiles2_isUnextendibleProductFamily :
    IsUnextendibleProductFamily genTiles2UPBX genTiles2UPBY := by
  intro u v horth
  by_cases hu : u = 0
  · subst hu; exact vecTensor_zero_left v
  by_cases hv : v = 0
  · subst hv; exact vecTensor_zero_right u
  exfalso
  have hdot : ∀ a : Fin 9, (star (genTiles2UPBX a) ⬝ᵥ u) * (star (genTiles2UPBY a) ⬝ᵥ v) = 0 := by
    intro a
    simpa [star_vecTensor_dotProduct_vecTensor] using horth a
  have hH : ∀ k : Fin 4, u k * (v (k + 1) - v (k + 2)) = 0 := by
    intro k
    fin_cases k
    · have h := hdot 0
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change u 0 * (v 1 - v 2) = 0
      norm_num at h
      rcases h with h1 | h2
      · simp [h1]
      · rw [show v 1 - v 2 = v 1 + -v 2 by ring, h2, mul_zero]
    · have h := hdot 1
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change u 1 * (v 2 - v 3) = 0
      norm_num at h
      rcases h with h1 | h2
      · simp [h1]
      · rw [show v 2 - v 3 = v 2 + -v 3 by ring, h2, mul_zero]
    · have h := hdot 2
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change u 2 * (v 3 - v 0) = 0
      norm_num at h
      rcases h with h1 | h2
      · simp [h1]
      · rw [show v 3 - v 0 = -v 0 + v 3 by ring, h2, mul_zero]
    · have h := hdot 3
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change u 3 * (v 0 - v 1) = 0
      norm_num at h
      rcases h with h1 | h2
      · simp [h1]
      · rw [show v 0 - v 1 = v 0 + -v 1 by ring, h2, mul_zero]
  have hV : ∀ k : Fin 4, (u k - u (k + 1)) * v k = 0 := by
    intro k
    fin_cases k
    · have h := hdot 4
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change (u 0 - u 1) * v 0 = 0
      norm_num at h
      rcases h with h1 | h2
      · rw [show u 0 - u 1 = u 0 + -u 1 by ring, h1, zero_mul]
      · simp [h2]
    · have h := hdot 5
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change (u 1 - u 2) * v 1 = 0
      norm_num at h
      rcases h with h1 | h2
      · rw [show u 1 - u 2 = u 1 + -u 2 by ring, h1, zero_mul]
      · simp [h2]
    · have h := hdot 6
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change (u 2 - u 3) * v 2 = 0
      norm_num at h
      rcases h with h1 | h2
      · rw [show u 2 - u 3 = u 2 + -u 3 by ring, h1, zero_mul]
      · simp [h2]
    · have h := hdot 7
      simp only [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
        genTiles2UPBXZ, genTiles2UPBYZ, Pi.star_apply] at h
      change (u 3 - u 0) * v 3 = 0
      norm_num at h
      rcases h with h1 | h2
      · rw [show u 3 - u 0 = -u 0 + u 3 by ring, h1, zero_mul]
      · simp [h2]
  have hS : (u 0 + u 1 + u 2 + u 3) * (v 0 + v 1 + v 2 + v 3) = 0 := by
    have h := hdot 8
    simpa [dotProduct, Fin.sum_univ_four, genTiles2UPBX, genTiles2UPBY,
      genTiles2UPBXZ, genTiles2UPBYZ, add_assoc] using h
  have hshift : ∀ s : Fin 4, u s ≠ 0 → u (s + 1) = 0 → False := by
    intro s hus hus1
    let u' : Fin 4 → ℂ := fun i => u (i + s)
    let v' : Fin 4 → ℂ := fun j => v (j + s)
    have hv'_ne : v' ≠ 0 := by
      intro h0
      apply hv
      ext j
      have := congrFun h0 (j - s)
      simpa [v'] using this
    have hH' : ∀ k : Fin 4, u' k * (v' (k + 1) - v' (k + 2)) = 0 := by
      intro k
      dsimp [u', v']
      have hk1 : k + 1 + s = (k + s) + 1 := by abel
      have hk2 : k + 2 + s = (k + s) + 2 := by abel
      rw [hk1, hk2]
      exact hH (k + s)
    have hV' : ∀ k : Fin 4, (u' k - u' (k + 1)) * v' k = 0 := by
      intro k
      dsimp [u', v']
      have hk1 : k + 1 + s = (k + s) + 1 := by abel
      rw [hk1]
      exact hV (k + s)
    have hS' : (u' 0 + u' 1 + u' 2 + u' 3) * (v' 0 + v' 1 + v' 2 + v' 3) = 0 := by
      have hu_sum : u' 0 + u' 1 + u' 2 + u' 3 = u 0 + u 1 + u 2 + u 3 := by
        fin_cases s <;> dsimp [u'] <;> ring
      have hv_sum : v' 0 + v' 1 + v' 2 + v' 3 = v 0 + v 1 + v 2 + v 3 := by
        fin_cases s <;> dsimp [v'] <;> ring
      rw [hu_sum, hv_sum]
      exact hS
    have hu'0 : u' 0 ≠ 0 := by simpa [u'] using hus
    have hu'1 : u' 1 = 0 := by simpa [u', add_comm] using hus1
    exact genTiles2_step_contradiction hv'_ne hH' hV' hS' hu'0 hu'1
  by_cases h0 : u 0 = 0
  · by_cases h3 : u 3 = 0
    · by_cases h2 : u 2 = 0
      · have h1 : u 1 ≠ 0 := by
          intro h1
          apply hu
          ext i; fin_cases i <;> assumption
        exact hshift 1 h1 h2
      · exact hshift 2 h2 h3
    · exact hshift 3 h3 h0
  · by_cases h1 : u 1 = 0
    · exact hshift 0 h0 h1
    · by_cases h2 : u 2 = 0
      · exact hshift 1 h1 h2
      · by_cases h3 : u 3 = 0
        · exact hshift 2 h2 h3
        · -- All four `u 0, u 1, u 2, u 3 ≠ 0`:
          have hv12 : v 1 = v 2 := sub_eq_zero.mp ((mul_eq_zero.mp (hH 0)).resolve_left h0)
          have hv23 : v 2 = v 3 := sub_eq_zero.mp ((mul_eq_zero.mp (hH 1)).resolve_left h1)
          have hv30 : v 3 = v 0 := sub_eq_zero.mp ((mul_eq_zero.mp (hH 2)).resolve_left h2)
          have hv10 : v 1 = v 0 := hv12.trans (hv23.trans hv30)
          have hv20 : v 2 = v 0 := hv23.trans hv30
          have hv0_ne : v 0 ≠ 0 := by
            intro hv0
            apply hv
            ext j
            fin_cases j
            · exact hv0
            · exact hv10.trans hv0
            · exact hv20.trans hv0
            · exact hv30.trans hv0
          have hu01 : u 0 = u 1 := sub_eq_zero.mp ((mul_eq_zero.mp (hV 0)).resolve_right hv0_ne)
          have hu12 : u 1 = u 2 :=
            sub_eq_zero.mp ((mul_eq_zero.mp (hV 1)).resolve_right (by rwa [hv10]))
          have hu23 : u 2 = u 3 :=
            sub_eq_zero.mp ((mul_eq_zero.mp (hV 2)).resolve_right (by rwa [hv20]))
          have hsum_u : u 0 + u 1 + u 2 + u 3 = (4 : ℂ) * u 0 := by
            rw [← hu23, ← hu12, ← hu01]; ring
          have hsum_v : v 0 + v 1 + v 2 + v 3 = (4 : ℂ) * v 0 := by
            rw [hv10, hv20, hv30]; ring
          rw [hsum_u, hsum_v] at hS
          exact mul_ne_zero (mul_ne_zero (by norm_num) h0) (mul_ne_zero (by norm_num) hv0_ne) hS

theorem genTiles2Raw_inSchmidtCone_two :
    InSchmidtCone 2 genTiles2Raw := by
  let ψ : Fin 18 → Fin 4 × Fin 4 → ℂ := fun idx p =>
    (((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ)) * (genTiles2SR2VecZ idx p : ℂ)
  have h84 : ((84 : ℝ) : ℂ) • genTiles2Raw = ∑ idx : Fin 18, pureProj (ψ idx) := by
    ext p q
    have hZ := congrArg (Int.cast : ℤ → ℂ) (genTiles2IntZ_eq_sr2SumZ p.1 p.2 q.1 q.2)
    simp only [genTiles2SR2SumZ, Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at hZ
    simp only [Matrix.smul_apply, genTiles2Raw, Matrix.sum_apply, pureProj_apply, ψ, smul_eq_mul]
    have h84_eq : ((84 : ℝ) : ℂ) * (genTiles2IntZ p q : ℂ) =
        (84 : ℂ) * (genTiles2IntZ p q : ℂ) := by norm_num
    rw [h84_eq, hZ]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hw_nn : (0 : ℝ) ≤ (genTiles2SR2WeightZ idx : ℝ) := by
      have hwZ : 0 ≤ genTiles2SR2WeightZ idx := by revert idx; decide
      exact_mod_cast hwZ
    have hsq : (((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ)) =
        (genTiles2SR2WeightZ idx : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hw_nn
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_intCast]
    calc
      ((genTiles2SR2WeightZ idx : ℝ) : ℂ) * ((genTiles2SR2VecZ idx p : ℝ) : ℂ) *
          ((genTiles2SR2VecZ idx q : ℝ) : ℂ)
          = (((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ)) *
            (((genTiles2SR2VecZ idx p : ℝ) : ℂ) * ((genTiles2SR2VecZ idx q : ℝ) : ℂ)) := by
              rw [hsq]; push_cast; ring
      _ = ((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ) *
            ((genTiles2SR2VecZ idx p : ℝ) : ℂ) *
            (((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ) *
              ((genTiles2SR2VecZ idx q : ℝ) : ℂ)) := by
              ring
  have hS2_84 : InSchmidtCone 2 (((84 : ℝ) : ℂ) • genTiles2Raw) := by
    rw [h84]
    refine ⟨18, ψ, fun idx => ?_, rfl⟩
    let c : ℂ := ((Real.sqrt (genTiles2SR2WeightZ idx : ℝ) : ℝ) : ℂ)
    have hvec : ψ idx = c • (vecTensor (fun i => (genTiles2SR2U1Z idx i : ℂ))
          (fun j => (genTiles2SR2V1Z idx j : ℂ)) +
        vecTensor (fun i => (genTiles2SR2U2Z idx i : ℂ))
          (fun j => (genTiles2SR2V2Z idx j : ℂ))) := by
      ext ⟨i, j⟩
      simp [ψ, c, genTiles2SR2VecZ, vecTensor_apply]
    rw [hvec]
    exact hasSchmidtRankAtMost_smul c
      (hasSchmidtRankAtMost_add (hasSchmidtRankAtMost_vecTensor _ _)
        (hasSchmidtRankAtMost_vecTensor _ _))
  have hrec : genTiles2Raw = (((84 : ℝ)⁻¹ : ℝ) : ℂ) • (((84 : ℝ) : ℂ) • genTiles2Raw) := by
    rw [smul_smul]
    norm_num
  rw [hrec]
  exact inSchmidtCone_smul_of_nonneg (by positivity) hS2_84

/-- **Collective Cancellation vs. Pure-State Unsubtractability on `ℂ⁴ ⊗ ℂ⁴`**:
the normalized birank-`(7, 7)` two-ququart real UPB density state `genTiles2QuquartState`
1. is a normalized `IsPPT` density state (`IsDensityState` and `IsPPT`),
2. is bound-entangled (`¬ IsSeparable`),
3. is strictly **pure-state unsubtractable** (`IsPureUnsubtractablePPT`: no nonzero pure state of
   *any* Schmidt rank `1, 2, 3, 4` can be subtracted while remaining `IsPPT`, ruling out all
   one-vector-at-a-time rank-`2` PPT peeling algorithms), and
4. nevertheless lies in **`InSchmidtCone 2`** (hence has exact complex Schmidt number `2`) via the
   `18`-term `ℤ₄`-orbit integer rank-`2` ensemble whose indefinite partial transposes cancel
   collectively. -/
theorem genTiles2QuquartState_theorem :
    IsDensityState genTiles2QuquartState ∧
      IsPPT genTiles2QuquartState ∧
      ¬ IsSeparable genTiles2QuquartState ∧
      IsPureUnsubtractablePPT genTiles2QuquartState ∧
      InSchmidtCone 2 genTiles2QuquartState := by
  have hRaw_S2 : InSchmidtCone 2 genTiles2Raw := genTiles2Raw_inSchmidtCone_two
  have hRaw_psd : genTiles2Raw.PosSemidef := inSchmidtCone_posSemidef hRaw_S2
  have hRaw_pt : partialTransposeB genTiles2Raw = genTiles2Raw := by
    ext p q
    simpa [partialTransposeB, genTiles2Raw] using
      congrArg (Int.cast : ℤ → ℂ) (genTiles2IntZ_pt_self p.1 p.2 q.1 q.2)
  have hRaw_PPT : IsPPT genTiles2Raw := ⟨hRaw_psd, by rw [hRaw_pt]; exact hRaw_psd⟩
  have hRaw_tr : genTiles2Raw.trace = 112 := by
    have hZ := congrArg (Int.cast : ℤ → ℂ) genTiles2IntZ_trace
    simpa [Matrix.trace, Matrix.diag, genTiles2Raw] using hZ
  have hState_S2 : InSchmidtCone 2 genTiles2QuquartState :=
    inSchmidtCone_smul_of_nonneg (by positivity) hRaw_S2
  have hState_psd : genTiles2QuquartState.PosSemidef := inSchmidtCone_posSemidef hState_S2
  have hState_tr : genTiles2QuquartState.trace = 1 := by
    dsimp [genTiles2QuquartState]
    rw [Matrix.trace_smul, hRaw_tr]
    norm_num
  have hState_pt : partialTransposeB genTiles2QuquartState = genTiles2QuquartState := by
    change partialTransposeB ((((112 : ℝ)⁻¹ : ℝ) : ℂ) • genTiles2Raw) =
      (((112 : ℝ)⁻¹ : ℝ) : ℂ) • genTiles2Raw
    rw [partialTransposeB_smul, hRaw_pt]
  have hState_PPT : IsPPT genTiles2QuquartState :=
    ⟨hState_psd, by rw [hState_pt]; exact hState_psd⟩
  have hState_ker : ∀ a : Fin 9,
      genTiles2QuquartState.mulVec (vecTensor (genTiles2UPBX a) (genTiles2UPBY a)) = 0 := by
    intro a
    dsimp [genTiles2QuquartState]
    rw [Matrix.smul_mulVec]
    have hRaw0 : genTiles2Raw.mulVec (vecTensor (genTiles2UPBX a) (genTiles2UPBY a)) = 0 := by
      ext p
      have hZ := congrArg (Int.cast : ℤ → ℂ) (genTiles2IntZ_mulVec_upb_zero a p)
      simpa [Matrix.mulVec, dotProduct, genTiles2Raw, vecTensor_apply,
        genTiles2UPBX, genTiles2UPBY] using hZ
    rw [hRaw0, smul_zero]
  have hState_ne : genTiles2QuquartState ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero] at hState_tr
    norm_num at hState_tr
  refine ⟨⟨hState_psd, hState_tr⟩, hState_PPT,
    not_isSeparable_of_unextendible_product_kernel hState_ne
      genTiles2_isUnextendibleProductFamily hState_ker,
    isPureUnsubtractablePPT_of_unextendible_product_kernel hState_PPT
      genTiles2_isUnextendibleProductFamily hState_ker,
    hState_S2⟩

end TruthMines.QuquartPPTSchmidtNumber
