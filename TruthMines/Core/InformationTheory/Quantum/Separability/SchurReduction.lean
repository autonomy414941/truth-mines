module

public import TruthMines.Core.InformationTheory.Quantum.Separability.Duality

/-!
# `k`-Positive Matrix Compressions and `2 ⊗ n` PPT Schur Reduction

Provides:
* `congruenceMap V Φ`, `compressMap V Φ`, and
  `isKPositive_iff_forall_compressMap_isCompletelyPositive`: matrix-algebra congruences
  `Y ↦ Φ(V Y Vᴴ)` and characterization of `k`-positivity via complete positivity of all
  `k × k` compressions.
* `offDiagBlock`, `schurTerm`, and `twoByN_ppt_schur_reduction`: `2 ⊗ n` PPT product-kernel
  Schur-complement subtraction preserving positivity, partial-transpose positivity, and existing
  kernels while eliminating a product vector.
* `exists_twoByTwo_unitary_align`, `twoByN_ppt_product_kernel_peel`, and
  `isSeparable_twoByTwo_of_product_kernel`: unitary alignment and base-case `2 ⊗ 2` separability
  from a nonzero product kernel vector.
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder Matrix BigOperators Kronecker
open TruthMines.Core.NumberTheory.Transcendence.Groups
  (vecTensor vecTensor_apply vecTensor_add_left vecTensor_smul_left
    dotProduct_vecTensor_vecTensor kronecker_mulVec_vecTensor)

namespace TruthMines.Core.InformationTheory.Quantum

/-! ### `2 ⊗ n` PPT product-kernel Schur reduction -/

/-- Local block `R_{uv} = (⟨u| ⊗ I) ρ (|v⟩ ⊗ I) : Matrix n n ℂ` associated to `u, v : m → ℂ`. -/
def offDiagBlock {m n : Type*} [Fintype m]
    (ρ : Matrix (m × n) (m × n) ℂ) (u v : m → ℂ) : Matrix n n ℂ :=
  fun j₁ j₂ => ∑ i₁ : m, ∑ i₂ : m, star (u i₁) * v i₂ * ρ (i₁, j₁) (i₂, j₂)


theorem partialTransposeB_mulVec_conj_product_zero {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hPPT : IsPPT ρ) (u : m → ℂ) (w : n → ℂ)
    (hker : ρ.mulVec (vecTensor u w) = 0) :
    (partialTransposeB ρ).mulVec (vecTensor u (star w)) = 0 := by
  rw [← hPPT.2.dotProduct_mulVec_zero_iff]
  have hquad :
      star (vecTensor u (star w)) ⬝ᵥ (partialTransposeB ρ).mulVec (vecTensor u (star w)) =
        star (vecTensor u w) ⬝ᵥ ρ.mulVec (vecTensor u w) := by
    simp only [dotProduct, Matrix.mulVec, partialTransposeB, vecTensor_apply, Pi.star_apply, star_mul',
      star_star]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    calc
      (∑ j₁ : n, (star (u i₁) * w j₁) *
          ∑ q : m × n, ρ (i₁, q.2) (q.1, j₁) * (u q.1 * star (w q.2)))
          = ∑ j₁ : n, ∑ i₂ : m, ∑ j₂ : n,
              (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
      _ = ∑ j₂ : n, ∑ i₂ : m, ∑ j₁ : n,
            (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
            calc
              (∑ j₁ : n, ∑ i₂ : m, ∑ j₂ : n,
                  (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)))
                  = ∑ j₁ : n, ∑ j₂ : n, ∑ i₂ : m,
                      (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
                    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
              _ = ∑ j₂ : n, ∑ j₁ : n, ∑ i₂ : m,
                    (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) :=
                    Finset.sum_comm
              _ = ∑ j₂ : n, ∑ i₂ : m, ∑ j₁ : n,
                    (star (u i₁) * star (w j₂)) * (ρ (i₁, j₂) (i₂, j₁) * (u i₂ * w j₁)) := by
                    refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_comm
      _ = ∑ j₂ : n, (star (u i₁) * star (w j₂)) *
            ∑ q : m × n, ρ (i₁, j₂) q * (u q.1 * w q.2) := by
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i₂ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  rw [hquad, hker, dotProduct_zero]

/-- **Product-Kernel Common-Annihilation Lemma**:
if `u ⊗ w ∈ ker ρ` for a PPT state `ρ`, then for every `v : m → ℂ` (even without `v ⊥ u`), both
off-diagonal blocks `R_{vu}` and `R_{uv}` annihilate `w` (`(offDiagBlock ρ v u).mulVec w = 0` and
`(offDiagBlock ρ u v).mulVec w = 0`). -/
theorem offDiagBlock_common_kernel_of_product_kernel {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hPPT : IsPPT ρ) (u v : m → ℂ) (w : n → ℂ)
    (hker : ρ.mulVec (vecTensor u w) = 0) :
    (offDiagBlock ρ v u).mulVec w = 0 ∧ (offDiagBlock ρ u v).mulVec w = 0 := by
  constructor
  · ext j₁
    have h1 : ((offDiagBlock ρ v u).mulVec w) j₁ =
        ∑ i₁ : m, star (v i₁) * (ρ.mulVec (vecTensor u w)) (i₁, j₁) := by
      simp only [Matrix.mulVec, dotProduct, offDiagBlock, vecTensor_apply]
      calc
        (∑ j₂ : n, (∑ i₁ : m, ∑ i₂ : m, star (v i₁) * u i₂ * ρ (i₁, j₁) (i₂, j₂)) * w j₂)
            = ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m, star (v i₁) * (ρ (i₁, j₁) (i₂, j₂) * (u i₂ * w j₂)) := by
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₂ _ => by ring
        _ = ∑ i₁ : m, star (v i₁) * ∑ q : m × n, ρ (i₁, j₁) q * (u q.1 * w q.2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₁ _ => ?_
              rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
    rw [h1, hker]
    simp
  · have hkerA : (partialTransposeA ρ).mulVec (vecTensor (star u) w) = 0 := by
      have hB := partialTransposeB_mulVec_conj_product_zero hPPT u w hker
      ext ⟨i₁, j₁⟩
      have hconj := congrArg star (congrFun hB (i₁, j₁))
      simp only [Pi.zero_apply, star_zero, Matrix.mulVec, dotProduct, partialTransposeB,
        vecTensor_apply, star_sum, star_mul'] at hconj
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, partialTransposeA, vecTensor_apply,
        Pi.star_apply]
      rw [← hconj]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hHerm : star (ρ (i₁, q.2) (q.1, j₁)) = ρ (q.1, j₁) (i₁, q.2) :=
        congrFun (congrFun hPPT.1.1 (q.1, j₁)) (i₁, q.2)
      have hww : star (star w q.2) = w q.2 := star_star (w q.2)
      rw [hHerm, hww]
    ext j₁
    have h2 : ((offDiagBlock ρ u v).mulVec w) j₁ =
        ∑ i₂ : m, v i₂ * ((partialTransposeA ρ).mulVec (vecTensor (star u) w)) (i₂, j₁) := by
      simp only [Matrix.mulVec, dotProduct, offDiagBlock, partialTransposeA, vecTensor_apply,
        Pi.star_apply]
      calc
        (∑ j₂ : n, (∑ i₁ : m, ∑ i₂ : m, star (u i₁) * v i₂ * ρ (i₁, j₁) (i₂, j₂)) * w j₂)
            = ∑ j₂ : n, ∑ i₂ : m, ∑ i₁ : m, v i₂ * (ρ (i₁, j₁) (i₂, j₂) * (star (u i₁) * w j₂)) := by
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [Finset.sum_mul, Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => by ring
        _ = ∑ i₂ : m, v i₂ * ∑ q : m × n, ρ (q.1, j₁) (i₂, q.2) * (star (u q.1) * w q.2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
    rw [h2, hkerA]
    simp

/-- Rank-one Schur subtraction term along vector `e` (`0` if `⟨e, M e⟩ = 0`, and
`⟨e, M e⟩⁻¹ |M e⟩⟨M e|` otherwise). -/
noncomputable def schurTerm {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (e : α → ℂ) : Matrix α α ℂ :=
  if star e ⬝ᵥ M.mulVec e = 0 then 0
  else (star e ⬝ᵥ M.mulVec e)⁻¹ • pureProj (M.mulVec e)

theorem schurTerm_eq_of_mulVec_eq {α : Type*} [Fintype α]
    {M₁ M₂ : Matrix α α ℂ} {e : α → ℂ} (h : M₁.mulVec e = M₂.mulVec e) :
    schurTerm M₁ e = schurTerm M₂ e := by
  unfold schurTerm
  rw [h]

theorem posSemidef_sub_schurTerm {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (e : α → ℂ) :
    (M - schurTerm M e).PosSemidef ∧ (M - schurTerm M e).mulVec e = 0 := by
  unfold schurTerm
  by_cases he : star e ⬝ᵥ M.mulVec e = 0
  · simp only [he, ↓reduceIte, sub_zero]
    exact ⟨hM, hM.dotProduct_mulVec_zero_iff.mp he⟩
  · simp only [he, ↓reduceIte]
    exact ⟨posSemidef_sub_schur_rankOne hM e he, sub_schur_rankOne_mulVec_self hM.1 e he⟩

/-- **`2 ⊗ n` Two-Block PPT Schur Reduction**:
let `H` be a `Fin 2 × n` PPT operator whose off-diagonal block `R_{0,1}` and its adjoint `R_{1,0}`
both annihilate `w : n → ℂ`. Then subtracting the two separable rank-at-most-one product operators
`schurTerm H (|0⟩ ⊗ w)` and `schurTerm H (|1⟩ ⊗ w)` yields a PPT operator `K` annihilating both
`|0⟩ ⊗ w` and `|1⟩ ⊗ w` (hence supported on `ℂ² ⊗ wᗮ`; when `w ≠ 0`, this strictly reduces
`2 ⊗ (d + 1)` PPT separability to `2 ⊗ d`). -/
theorem twoByN_ppt_schur_reduction {n : Type*} [Fintype n]
    {H : Matrix (Fin 2 × n) (Fin 2 × n) ℂ} (hH : IsPPT H) (w : n → ℂ)
    (h01 : (offDiagBlock H (Pi.single 0 1) (Pi.single 1 1)).mulVec w = 0)
    (h10 : (offDiagBlock H (Pi.single 1 1) (Pi.single 0 1)).mulVec w = 0) :
    let e₀ := vecTensor (Pi.single (0 : Fin 2) (1 : ℂ)) w
    let e₁ := vecTensor (Pi.single (1 : Fin 2) (1 : ℂ)) w
    let D := schurTerm H e₀ + schurTerm H e₁
    IsSeparable D ∧ IsPPT (H - D) ∧ (H - D).mulVec e₀ = 0 ∧ (H - D).mulVec e₁ = 0 := by
  classical
  intro e₀ e₁ D
  let d₀ : n → ℂ := fun j => (H.mulVec e₀) (0, j)
  let d₁ : n → ℂ := fun j => (H.mulVec e₁) (1, j)
  have hHe₀ : H.mulVec e₀ = vecTensor (Pi.single 0 1) d₀ := by
    ext ⟨b, j⟩
    fin_cases b
    · change (H.mulVec e₀) (0, j) = vecTensor (Pi.single 0 1) d₀ (0, j)
      simp [vecTensor_apply, d₀]
    · change (H.mulVec e₀) (1, j) = vecTensor (Pi.single 0 1) d₀ (1, j)
      have hrow : (H.mulVec e₀) (1, j) =
          ((offDiagBlock H (Pi.single 1 1) (Pi.single 0 1)).mulVec w) j := by
        simp only [Matrix.mulVec, dotProduct, offDiagBlock, e₀, vecTensor_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
        · refine Finset.sum_congr rfl fun j₂ _ => ?_
          dsimp only
          congr 1
          · rw [Finset.sum_eq_single (1 : Fin 2)]
            · rw [Finset.sum_eq_single (0 : Fin 2)]
              · simp
              · intro a _ ha; simp [Pi.single_eq_of_ne ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp
        · intro a _ ha
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrow, h10]
      simp [vecTensor_apply]
  have hHe₁ : H.mulVec e₁ = vecTensor (Pi.single 1 1) d₁ := by
    ext ⟨b, j⟩
    fin_cases b
    · change (H.mulVec e₁) (0, j) = vecTensor (Pi.single 1 1) d₁ (0, j)
      have hrow : (H.mulVec e₁) (0, j) =
          ((offDiagBlock H (Pi.single 0 1) (Pi.single 1 1)).mulVec w) j := by
        simp only [Matrix.mulVec, dotProduct, offDiagBlock, e₁, vecTensor_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 2)]
        · refine Finset.sum_congr rfl fun j₂ _ => ?_
          dsimp only
          congr 1
          · rw [Finset.sum_eq_single (0 : Fin 2)]
            · rw [Finset.sum_eq_single (1 : Fin 2)]
              · simp
              · intro a _ ha; simp [Pi.single_eq_of_ne ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp
        · intro a _ ha
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrow, h01]
      simp [vecTensor_apply]
    · change (H.mulVec e₁) (1, j) = vecTensor (Pi.single 1 1) d₁ (1, j)
      simp [vecTensor_apply, d₁]
  have hPA : (partialTransposeA H).PosSemidef := ((isPPT_iff_partialTransposeA H).mp hH).2
  have hPAe₀ : (partialTransposeA H).mulVec e₀ = H.mulVec e₀ := by
    ext ⟨b, j⟩
    fin_cases b
    · change ((partialTransposeA H).mulVec e₀) (0, j) = (H.mulVec e₀) (0, j)
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₀, vecTensor_apply]
      refine Finset.sum_congr rfl fun ⟨a, y⟩ _ => by fin_cases a <;> simp
    · change ((partialTransposeA H).mulVec e₀) (1, j) = (H.mulVec e₀) (1, j)
      rw [hHe₀]
      have hRHS : vecTensor (Pi.single (0 : Fin 2) (1 : ℂ)) d₀ (1, j) = 0 := by
        simp [vecTensor_apply]
      rw [hRHS]
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₀, vecTensor_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
      · dsimp only
        simp only [Pi.single_eq_same]
        have hrow : (∑ j₂ : n, H (0, j) (1, j₂) * (1 * w j₂)) =
            ((offDiagBlock H (Pi.single 0 1) (Pi.single 1 1)).mulVec w) j := by
          simp only [Matrix.mulVec, dotProduct, offDiagBlock]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.sum_eq_single (0 : Fin 2)]
          · rw [Finset.sum_eq_single (1 : Fin 2)]
            · simp
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; simp [Pi.single_eq_of_ne ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrow, h01, Pi.zero_apply]
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne ha]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hPAe₁ : (partialTransposeA H).mulVec e₁ = H.mulVec e₁ := by
    ext ⟨b, j⟩
    fin_cases b
    · change ((partialTransposeA H).mulVec e₁) (0, j) = (H.mulVec e₁) (0, j)
      rw [hHe₁]
      have hRHS : vecTensor (Pi.single (1 : Fin 2) (1 : ℂ)) d₁ (0, j) = 0 := by
        simp [vecTensor_apply]
      rw [hRHS]
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₁, vecTensor_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 2)]
      · dsimp only
        simp only [Pi.single_eq_same]
        have hrow : (∑ j₂ : n, H (1, j) (0, j₂) * (1 * w j₂)) =
            ((offDiagBlock H (Pi.single 1 1) (Pi.single 0 1)).mulVec w) j := by
          simp only [Matrix.mulVec, dotProduct, offDiagBlock]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.sum_eq_single (1 : Fin 2)]
          · rw [Finset.sum_eq_single (0 : Fin 2)]
            · simp
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; simp [Pi.single_eq_of_ne ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrow, h10, Pi.zero_apply]
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · change ((partialTransposeA H).mulVec e₁) (1, j) = (H.mulVec e₁) (1, j)
      simp only [Matrix.mulVec, dotProduct, partialTransposeA, e₁, vecTensor_apply]
      refine Finset.sum_congr rfl fun ⟨a, y⟩ _ => by fin_cases a <;> simp
  -- Orthogonality between `H e₀` and `e₁`:
  have horth : star (H.mulVec e₀) ⬝ᵥ e₁ = 0 := by
    rw [hHe₀, star_vecTensor_dotProduct_vecTensor]
    have h01_orth : star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ Pi.single (1 : Fin 2) (1 : ℂ) = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [h01_orth, zero_mul]
  have hS0_e1 : (schurTerm H e₀).mulVec e₁ = 0 := by
    unfold schurTerm
    by_cases h : star e₀ ⬝ᵥ H.mulVec e₀ = 0
    · simp [h]
    · simp [h, Matrix.smul_mulVec, pureProj_mulVec, horth]
  have horth' : star (H.mulVec e₁) ⬝ᵥ e₀ = 0 := by
    rw [hHe₁, star_vecTensor_dotProduct_vecTensor]
    have h10_orth : star (Pi.single (1 : Fin 2) (1 : ℂ)) ⬝ᵥ Pi.single (0 : Fin 2) (1 : ℂ) = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [h10_orth, zero_mul]
  have hS1_e0 : (schurTerm H e₁).mulVec e₀ = 0 := by
    unfold schurTerm
    by_cases h : star e₁ ⬝ᵥ H.mulVec e₁ = 0
    · simp [h]
    · simp [h, Matrix.smul_mulVec, pureProj_mulVec, horth']
  -- Separability of `schurTerm H e₀` and `schurTerm H e₁`:
  have hSep0 : IsSeparable (schurTerm H e₀) := by
    unfold IsSeparable schurTerm
    by_cases h : star e₀ ⬝ᵥ H.mulVec e₀ = 0
    · simp [h]; exact inSchmidtCone_zero 1
    · simp only [h, ↓reduceIte]
      have ha_nn : 0 ≤ star e₀ ⬝ᵥ H.mulVec e₀ := hH.1.dotProduct_mulVec_nonneg e₀
      have ha_im : (star e₀ ⬝ᵥ H.mulVec e₀).im = 0 := (Complex.nonneg_iff.mp ha_nn).2.symm
      have ha_re : 0 ≤ (star e₀ ⬝ᵥ H.mulVec e₀).re := (Complex.nonneg_iff.mp ha_nn).1
      have ha_eq : (star e₀ ⬝ᵥ H.mulVec e₀)⁻¹ =
          ((((star e₀ ⬝ᵥ H.mulVec e₀).re)⁻¹ : ℝ) : ℂ) := by
        have h1 : star e₀ ⬝ᵥ H.mulVec e₀ = ((star e₀ ⬝ᵥ H.mulVec e₀).re : ℂ) :=
          Complex.ext rfl (by simpa using ha_im)
        rw [h1]; norm_cast
      rw [ha_eq]
      have hpure : InSchmidtCone 1 (pureProj (H.mulVec e₀)) := by
        rw [hHe₀]
        exact inSchmidtCone_pureProj (hasSchmidtRankAtMost_vecTensor _ _)
      exact inSchmidtCone_smul_of_nonneg (inv_nonneg.mpr ha_re) hpure
  have hSep1 : IsSeparable (schurTerm H e₁) := by
    unfold IsSeparable schurTerm
    by_cases h : star e₁ ⬝ᵥ H.mulVec e₁ = 0
    · simp [h]; exact inSchmidtCone_zero 1
    · simp only [h, ↓reduceIte]
      have ha_nn : 0 ≤ star e₁ ⬝ᵥ H.mulVec e₁ := hH.1.dotProduct_mulVec_nonneg e₁
      have ha_im : (star e₁ ⬝ᵥ H.mulVec e₁).im = 0 := (Complex.nonneg_iff.mp ha_nn).2.symm
      have ha_re : 0 ≤ (star e₁ ⬝ᵥ H.mulVec e₁).re := (Complex.nonneg_iff.mp ha_nn).1
      have ha_eq : (star e₁ ⬝ᵥ H.mulVec e₁)⁻¹ =
          ((((star e₁ ⬝ᵥ H.mulVec e₁).re)⁻¹ : ℝ) : ℂ) := by
        have h1 : star e₁ ⬝ᵥ H.mulVec e₁ = ((star e₁ ⬝ᵥ H.mulVec e₁).re : ℂ) :=
          Complex.ext rfl (by simpa using ha_im)
        rw [h1]; norm_cast
      rw [ha_eq]
      have hpure : InSchmidtCone 1 (pureProj (H.mulVec e₁)) := by
        rw [hHe₁]
        exact inSchmidtCone_pureProj (hasSchmidtRankAtMost_vecTensor _ _)
      exact inSchmidtCone_smul_of_nonneg (inv_nonneg.mpr ha_re) hpure
  -- Sequential Schur subtraction on `H` and `partialTransposeA H`:
  have hH1 := posSemidef_sub_schurTerm hH.1 e₀
  have hH1_e1 : (H - schurTerm H e₀).mulVec e₁ = H.mulVec e₁ := by
    rw [Matrix.sub_mulVec, hS0_e1, sub_zero]
  have hS1_eq : schurTerm (H - schurTerm H e₀) e₁ = schurTerm H e₁ :=
    schurTerm_eq_of_mulVec_eq hH1_e1
  have hH2 := posSemidef_sub_schurTerm hH1.1 e₁
  rw [hS1_eq, sub_sub] at hH2
  have hPTAS0_self : partialTransposeA (schurTerm H e₀) = schurTerm H e₀ := by
    unfold schurTerm
    split_ifs with h
    · ext p q; rfl
    · rw [hHe₀]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [partialTransposeA, Matrix.smul_apply, pureProj_apply, vecTensor_apply]
      fin_cases a₁ <;> fin_cases a₂ <;> simp
  have hPTAS1_self : partialTransposeA (schurTerm H e₁) = schurTerm H e₁ := by
    unfold schurTerm
    split_ifs with h
    · ext p q; rfl
    · rw [hHe₁]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [partialTransposeA, Matrix.smul_apply, pureProj_apply, vecTensor_apply]
      fin_cases a₁ <;> fin_cases a₂ <;> simp
  have hPTA_S0 : partialTransposeA (schurTerm H e₀) = schurTerm (partialTransposeA H) e₀ := by
    rw [hPTAS0_self]
    exact (schurTerm_eq_of_mulVec_eq hPAe₀).symm
  have hPTA_S1 : partialTransposeA (schurTerm H e₁) = schurTerm (partialTransposeA H) e₁ := by
    rw [hPTAS1_self]
    exact (schurTerm_eq_of_mulVec_eq hPAe₁).symm
  have hPA1 := posSemidef_sub_schurTerm hPA e₀
  have hPA1_e1 : (partialTransposeA H - schurTerm (partialTransposeA H) e₀).mulVec e₁ =
      (partialTransposeA H).mulVec e₁ := by
    rw [Matrix.sub_mulVec, ← hPTA_S0, hPTAS0_self, hS0_e1, sub_zero]
  have hPAS1_eq :
      schurTerm (partialTransposeA H - schurTerm (partialTransposeA H) e₀) e₁ =
        schurTerm (partialTransposeA H) e₁ :=
    schurTerm_eq_of_mulVec_eq hPA1_e1
  have hPA2 := posSemidef_sub_schurTerm hPA1.1 e₁
  rw [hPAS1_eq, sub_sub, ← hPTA_S0, ← hPTA_S1] at hPA2
  have hPTAD : partialTransposeA (H - D) =
      partialTransposeA H - (partialTransposeA (schurTerm H e₀) + partialTransposeA (schurTerm H e₁)) := by
    ext p q; simp [partialTransposeA, D, sub_add_eq_sub_sub]
  refine ⟨inSchmidtCone_add hSep0 hSep1, ?_, ?_, hH2.2⟩
  · rw [isPPT_iff_partialTransposeA]
    refine ⟨hH2.1, ?_⟩
    rw [hPTAD]
    exact hPA2.1
  · dsimp [D]
    rw [← sub_sub, Matrix.sub_mulVec, hH1.2, hS1_e0, sub_zero]


/-! ### Matrix-algebra congruences and `k`-positivity via `k × k` compressions -/

/-- Matrix-algebra congruence `Y ↦ Φ(V Y Vᴴ)` between arbitrary finite matrix algebras. -/
def congruenceMap {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (V : Matrix m₁ m₂ ℂ)
    (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Φ (V * Y * Vᴴ)
  map_add' Y₁ Y₂ := by rw [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c Y := by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

@[simp]
theorem congruenceMap_apply {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (V : Matrix m₁ m₂ ℂ) (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix m₂ m₂ ℂ) :
    congruenceMap V Φ Y = Φ (V * Y * Vᴴ) := rfl

/-- The Choi matrix of `congruenceMap V Φ` is the local congruence `(Vᵀ ⊗ I) C_Φ (Vᵀ ⊗ I)ᴴ`. -/
theorem choiMatrix_congruenceMap {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]
    (V : Matrix m₁ m₂ ℂ) (Φ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (congruenceMap V Φ) =
      localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ) := by
  ext ⟨r, j₁⟩ ⟨s, j₂⟩
  rw [choiMatrix_apply, congruenceMap_apply, apply_eq_sum_choiMatrix]
  have hsingle : ∀ i₁ i₂ : m₁,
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
      have h0 : (∑ x : m₂, V i₁ x * (if r = x ∧ s = b then (1 : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hb.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp_rw [hsingle]
  unfold localCongruence
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, star_mul']
  calc
    (∑ i₁ : m₁, ∑ i₂ : m₁, V i₁ r * star (V i₂ s) * choiMatrix Φ (i₁, j₁) (i₂, j₂))
        = ∑ i₂ : m₁, (∑ i₁ : m₁, V i₁ r * choiMatrix Φ (i₁, j₁) (i₂, j₂)) * star (V i₂ s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => by ring
    _ = ∑ x : m₁ × n,
          (∑ y : m₁ × n, (V y.1 r * if j₁ = y.2 then (1 : ℂ) else 0) * choiMatrix Φ y x) *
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

/-- Compression `Y ↦ Φ(V Y Vᴴ)` of a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` by an operator
`V : Matrix m (Fin k) ℂ`, producing a linear map `M_k(ℂ) →ₗ[ℂ] M_n(ℂ)`. -/
def compressMap {m n : Type*} [Fintype m] {k : ℕ}
    (V : Matrix m (Fin k) ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix n n ℂ :=
  congruenceMap V Φ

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
      localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ) :=
  choiMatrix_congruenceMap V Φ

/-- **Compression Characterization of `k`-Positive Maps** (following Choi 1975 /
Yang–Leung–Tang 2016): a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` is `k`-positive if and only if
every `k × k` compression `compressMap V Φ : M_k(ℂ) →ₗ[ℂ] M_n(ℂ)` is completely positive. -/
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
    let K : Matrix (Fin k × n) (m × n) ℂ := (Vᵀ ⊗ₖ (1 : Matrix n n ℂ))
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
      have hK : Kᴴ = ((Vᵀ)ᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
        dsimp [K]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      dsimp [ψ]
      rw [hK]
      exact hasSchmidtRankAtMost_kronecker_mulVec (Vᵀ)ᴴ (1 : Matrix n n ℂ) hξSR
    exact hΦ ψ hψSR
  · intro hall ψ hSR
    rcases hSR with ⟨u, v, rfl⟩
    let V : Matrix m (Fin k) ℂ := fun i r => star (u r i)
    let ξ : Fin k × n → ℂ := fun p => v p.1 p.2
    have hCP := (isCompletelyPositive_iff_choiMatrix_posSemidef (compressMap V Φ)).mp (hall V)
    rw [choiMatrix_compressMap] at hCP
    have hnn : 0 ≤ star ξ ⬝ᵥ (localCongruence Vᵀ (1 : Matrix n n ℂ) (choiMatrix Φ)).mulVec ξ :=
      hCP.dotProduct_mulVec_nonneg ξ
    let K : Matrix (Fin k × n) (m × n) ℂ := (Vᵀ ⊗ₖ (1 : Matrix n n ℂ))
    have hKξ : Kᴴ.mulVec ξ = ∑ r : Fin k, vecTensor (u r) (v r) := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, K, Matrix.kroneckerMap_apply,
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


/-! ### Product-kernel `2 ⊗ n` PPT Schur peeling and `2 ⊗ 2` kernel separability -/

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
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      kronecker_mulVec_vecTensor, Matrix.one_mulVec, hker0, Matrix.mulVec_zero]
  have hoff :=
    offDiagBlock_common_kernel_of_product_kernel hH_PPT (Pi.single 0 1) (Pi.single 1 1) w hH_ker0
  obtain ⟨hDSep, hK_PPT, hKe₀, hKe₁⟩ :=
    twoByN_ppt_schur_reduction hH_PPT w hoff.2 hoff.1
  let D_H := schurTerm H (vecTensor (Pi.single 0 1) w) +
    schurTerm H (vecTensor (Pi.single 1 1) w)
  let D : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := localCongruence Uᴴ Iₙ D_H
  have hback : localCongruence Uᴴ Iₙ H = ρ := by
    dsimp [H, localCongruence]
    have hK1 : (Uᴴ ⊗ₖ Iₙ) * (U ⊗ₖ Iₙ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hUL]; simp [Iₙ]
    have hK2 : ((U ⊗ₖ Iₙ))ᴴ * ((Uᴴ ⊗ₖ Iₙ))ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hK1, Matrix.conjTranspose_one]
    calc
      (Uᴴ ⊗ₖ Iₙ) * ((U ⊗ₖ Iₙ) * ρ * ((U ⊗ₖ Iₙ))ᴴ) *
          ((Uᴴ ⊗ₖ Iₙ))ᴴ
          = ((Uᴴ ⊗ₖ Iₙ) * (U ⊗ₖ Iₙ)) * ρ *
              (((U ⊗ₖ Iₙ))ᴴ * ((Uᴴ ⊗ₖ Iₙ))ᴴ) := by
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
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
      kronecker_mulVec_vecTensor, Matrix.one_mulVec]
    let y : Fin 2 → ℂ := U.mulVec x
    have hy_decomp : vecTensor y w =
        y 0 • vecTensor (Pi.single 0 1) w + y 1 • vecTensor (Pi.single 1 1) w := by
      have hy : y = y 0 • Pi.single (0 : Fin 2) 1 + y 1 • Pi.single (1 : Fin 2) 1 := by
        ext a; fin_cases a <;> simp
      conv_lhs => rw [hy]
      rw [vecTensor_add_left, vecTensor_smul_left, vecTensor_smul_left]
    change ((Uᴴ ⊗ₖ Iₙ)).mulVec ((H - D_H).mulVec (vecTensor y w)) = 0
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
      rw [hw_eq, map_smul, Matrix.mulVec_smul] at hx
      exact (smul_eq_zero.mp hx).resolve_left hr_ne
    dsimp [L, localCongruence]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      kronecker_mulVec_vecTensor, Matrix.one_mulVec, hKw0, Matrix.mulVec_zero]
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
    · simp [vecTensor_apply, hφ_zero0 a i]
    · simp [vecTensor_apply]
  have hKSep : IsSeparable K := by
    have hback : localCongruence I₂ Vᴴ L = K := by
      dsimp [L, localCongruence]
      have hK1 : (I₂ ⊗ₖ Vᴴ) * (I₂ ⊗ₖ V) = 1 := by
        rw [← Matrix.mul_kronecker_mul, hVL]; simp [I₂]
      have hK2 : ((I₂ ⊗ₖ V))ᴴ * ((I₂ ⊗ₖ Vᴴ))ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hK1, Matrix.conjTranspose_one]
      calc
        (I₂ ⊗ₖ Vᴴ) * ((I₂ ⊗ₖ V) * K * ((I₂ ⊗ₖ V))ᴴ) *
            ((I₂ ⊗ₖ Vᴴ))ᴴ
            = ((I₂ ⊗ₖ Vᴴ) * (I₂ ⊗ₖ V)) * K *
                (((I₂ ⊗ₖ V))ᴴ * ((I₂ ⊗ₖ Vᴴ))ᴴ) := by
              simp [Matrix.mul_assoc]
        _ = K := by rw [hK1, hK2, Matrix.one_mul, Matrix.mul_one]
    rw [← hback]
    exact inSchmidtCone_localCongruence I₂ Vᴴ hLSep
  have hρ_eq : ρ = K + D := by dsimp [K]; abel
  rw [hρ_eq]
  exact inSchmidtCone_add hKSep hDSep



end TruthMines.Core.InformationTheory.Quantum
