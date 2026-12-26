module

public import TruthMines.Core.InformationTheory.Quantum.Separability.Basic

/-!
# `k`-Positive Maps, Decomposability, and Terhal–Horodecki Duality

Builds directly on `TruthMines.Core.InformationTheory.Quantum.ChoiKraus` (`liftLeft`, `choiMatrix`,
`IsPositiveMap`, `IsCompletelyPositive`, `apply_eq_sum_choiMatrix`,
`isCompletelyPositive_iff_choiMatrix_posSemidef`) and `DensityAndPartialTrace`
(`hsInner_posSemidef_nonneg`) to establish:

## Main definitions
* `IsKPositive k Φ`: `liftLeft (Fin k) Φ` (`id_k ⊗ Φ`) preserves `Matrix.PosSemidef`.
* `transposeLinearMap m`: matrix transposition `X ↦ Xᵀ` as a `ℂ`-linear map.
* `IsDecomposableMap Φ`: `Φ = Φ₁ + Φ₂ ∘ T` for completely positive `Φ₁, Φ₂`.
* `mapOfChoi C`: inverse Choi–Jamiołkowski bijection.
* `swapBipartiteMatrix C` & `swapChoiMap Φ`: tensor-factor swap duality between maps
  `M_m(ℂ) → M_n(ℂ)` and `M_n(ℂ) → M_m(ℂ)`.

## Main theorems
* `isKPositive_one_iff_isPositiveMap`: `IsKPositive 1 Φ ↔ IsPositiveMap Φ`.
* `forall_isKPositive_iff_isCompletelyPositive`: `(∀ k, IsKPositive k Φ) ↔ IsCompletelyPositive Φ`.
* `isDecomposableMap_iff_exists_posSemidef`: `Φ` is decomposable iff `choiMatrix Φ = P + Q^{T_A}`
  for positive semidefinite `P, Q`.
* `isKPositive_swapChoiMap_iff` & `isDecomposableMap_swapChoiMap_iff`: preservation of
  `k`-positivity and decomposability under Choi tensor-factor swap.
* `isKPositive_iff_choiMatrix_dotProduct_nonneg` & `isKPositive_iff_trace_choiMatrix_mul_nonneg`
  (**Terhal–Horodecki 2000**): two-way duality between `k`-positivity and the Schmidt-number cone
  `InSchmidtCone k`.
* `trace_choiMatrix_mul_nonneg_of_isDecomposableMap`: every decomposable map pairs nonnegatively
  with every `IsPPT` operator.
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder Matrix BigOperators Kronecker

namespace TruthMines.Core.InformationTheory.Quantum

/-! ### Trace pairings and Choi–Jamiołkowski utilities -/

theorem trace_mul_pureProj {α : Type*} [Fintype α]
    (W : Matrix α α ℂ) (ψ : α → ℂ) :
    (W * pureProj ψ).trace = star ψ ⬝ᵥ W.mulVec ψ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem trace_mul_nonneg_of_posSemidef {α : Type*} [Fintype α]
    {P σ : Matrix α α ℂ} (hP : P.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ (P * σ).trace := by
  have h := hsInner_posSemidef_nonneg hP hσ
  have heq : (P * σ).trace = hsInner P σ := by
    unfold hsInner
    rw [hP.1.eq]
  rw [heq, Complex.nonneg_iff]
  exact ⟨h.1, h.2.symm⟩

theorem trace_partialTransposeA_mul {m n : Type*} [Fintype m] [Fintype n]
    (Q ρ : Matrix (m × n) (m × n) ℂ) :
    (partialTransposeA Q * ρ).trace = (Q * partialTransposeA ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeA]
  have hL :
      (∑ p : m × n, ∑ q : m × n, Q (q.1, p.2) (p.1, q.2) * ρ q p) =
      ∑ z : (m × n) × (m × n), Q (z.2.1, z.1.2) (z.1.1, z.2.2) * ρ z.2 z.1 := by
    symm; exact Fintype.sum_prod_type _
  have hR :
      (∑ p : m × n, ∑ q : m × n, Q p q * ρ (p.1, q.2) (q.1, p.2)) =
      ∑ z : (m × n) × (m × n), Q z.1 z.2 * ρ (z.1.1, z.2.2) (z.2.1, z.1.2) := by
    symm; exact Fintype.sum_prod_type _
  rw [hL, hR]
  let τ : (m × n) × (m × n) ≃ (m × n) × (m × n) :=
    { toFun := fun z => ((z.2.1, z.1.2), (z.1.1, z.2.2))
      invFun := fun z => ((z.2.1, z.1.2), (z.1.1, z.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [← τ.sum_comp]
  refine Finset.sum_congr rfl fun ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩ _ => rfl

theorem choiMatrix_add {m n : Type*} [DecidableEq m]
    (Φ₁ Φ₂ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (Φ₁ + Φ₂) = choiMatrix Φ₁ + choiMatrix Φ₂ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [choiMatrix_apply]

/-- Transpose linear map `X ↦ Xᵀ` on `Matrix m m ℂ`. -/
def transposeLinearMap (m : Type*) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

theorem choiMatrix_comp_transpose {m n : Type*} [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (Φ.comp (transposeLinearMap m)) = partialTransposeA (choiMatrix Φ) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [choiMatrix_apply, transposeLinearMap, partialTransposeA, Matrix.transpose_single]

/-! ### `k`-Positivity, bridge to `ChoiKraus`, and decomposability -/

/-- A linear map `Φ : M_m(ℂ) → M_n(ℂ)` is `k`-positive if `liftLeft (Fin k) Φ` (`id_k ⊗ Φ`)
preserves positive semidefiniteness. -/
def IsKPositive {m n : Type*} [Fintype m] [Fintype n] (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ ⦃X : Matrix (Fin k × m) (Fin k × m) ℂ⦄, X.PosSemidef → (liftLeft (Fin k) Φ X).PosSemidef

/-- Bridge to `ChoiKraus.IsCompletelyPositive`: a linear map is completely positive iff it is
`k`-positive for every `k : ℕ`. -/
theorem forall_isKPositive_iff_isCompletelyPositive {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (∀ k, IsKPositive k Φ) ↔ IsCompletelyPositive Φ :=
  Iff.rfl

theorem IsCompletelyPositive.isKPositive {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ) (k : ℕ) :
    IsKPositive k Φ :=
  hΦ k

/-- Bridge to `ChoiKraus.IsPositiveMap`: `1`-positivity agrees with positivity of a linear map. -/
theorem isKPositive_one_iff_isPositiveMap {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositive 1 Φ ↔ IsPositiveMap Φ := by
  constructor
  · intro h1 X hX
    let X₁ : Matrix (Fin 1 × m) (Fin 1 × m) ℂ := X.submatrix Prod.snd Prod.snd
    have hX₁ : X₁.PosSemidef := hX.submatrix Prod.snd
    have hpos : (liftLeft (Fin 1) Φ X₁).PosSemidef := h1 hX₁
    have hsub : Φ X = (liftLeft (Fin 1) Φ X₁).submatrix (fun j => (0, j)) (fun j => (0, j)) := by
      ext j₁ j₂
      have hblk : blockSlice X₁ 0 0 = X := by ext i₁ i₂; rfl
      simp [Matrix.submatrix_apply, liftLeft_apply, hblk]
    rw [hsub]
    exact hpos.submatrix (fun j => (0, j))
  · intro hpos X hX
    have hblk_psd : (blockSlice X 0 0).PosSemidef := by
      have hsub : blockSlice X 0 0 = X.submatrix (fun i => (0, i)) (fun i => (0, i)) := by
        ext i₁ i₂; rfl
      rw [hsub]
      exact hX.submatrix (fun i => (0, i))
    have hΦ : (Φ (blockSlice X 0 0)).PosSemidef := hpos hblk_psd
    have hlift : liftLeft (Fin 1) Φ X = (Φ (blockSlice X 0 0)).submatrix Prod.snd Prod.snd := by
      ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
      fin_cases a₁; fin_cases a₂
      simp [liftLeft_apply, Matrix.submatrix_apply]
    rw [hlift]
    exact hΦ.submatrix Prod.snd

/-- A linear map `Φ : M_m(ℂ) → M_n(ℂ)` is decomposable (Størmer 1963, Woronowicz 1976) if
`Φ = Φ₁ + Φ₂ ∘ T` for completely positive maps `Φ₁, Φ₂`. -/
def IsDecomposableMap {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ Φ₁ Φ₂ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ,
    IsCompletelyPositive Φ₁ ∧ IsCompletelyPositive Φ₂ ∧
      Φ = Φ₁ + Φ₂.comp (transposeLinearMap m)

/-! ### Complex polarization and quadratic-form positivity -/

/-- Complex polarization: if `⟨x, K x⟩ = 0` for all `x : α → ℂ`, then `K = 0`. -/
theorem matrix_eq_zero_of_dotProduct_mulVec_eq_zero {α : Type*} [Fintype α]
    {K : Matrix α α ℂ} (hKzero : ∀ x : α → ℂ, star x ⬝ᵥ K.mulVec x = 0) :
    K = 0 := by
  classical
  have hsingle : ∀ a b : α,
      star (Pi.single a (1 : ℂ)) ⬝ᵥ K.mulVec (Pi.single b 1) = K a b := by
    intro a b
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hKdiag : ∀ p : α, K p p = 0 := fun p => by
    rw [← hsingle p p]; exact hKzero (Pi.single p 1)
  ext p q
  rw [Matrix.zero_apply]
  by_cases hpq : p = q
  · subst hpq; exact hKdiag p
  · have h1 : K p q + K q p = 0 := by
      have h := hKzero (Pi.single p 1 + Pi.single q 1)
      rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hsingle, hsingle, hsingle, hsingle, hKdiag p, hKdiag q] at h
      linear_combination h
    have h2 : Complex.I * (K p q - K q p) = 0 := by
      have h := hKzero (Pi.single p 1 + Complex.I • Pi.single q 1)
      have hst : star (Complex.I • Pi.single q (1 : ℂ)) = (-Complex.I) • star (Pi.single q 1) := by
        ext i; by_cases hiq : i = q <;> simp [hiq]
      rw [star_add, hst, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, hsingle, hsingle, hsingle, hsingle,
        hKdiag p, hKdiag q] at h
      simp only [smul_eq_mul] at h
      linear_combination h
    have hdiff : K p q - K q p = 0 :=
      (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
    have htwo : (2 : ℂ) * K p q = 0 := by linear_combination h1 + hdiff
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Over `ℂ`, any finite-dimensional square matrix whose quadratic form `⟨x, M x⟩` is nonnegative
(hence real) for every vector `x` is automatically Hermitian and positive semidefinite. -/
theorem posSemidef_of_dotProduct_mulVec_nonneg {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hquad : ∀ x : α → ℂ, 0 ≤ star x ⬝ᵥ M.mulVec x) :
    M.PosSemidef := by
  have hK : M - Mᴴ = 0 := by
    refine matrix_eq_zero_of_dotProduct_mulVec_eq_zero fun x => ?_
    have hreal : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
      have hnn := Complex.nonneg_iff.mp (hquad x)
      apply Complex.ext
      · simp
      · simp [hnn.2.symm]
    have hstar : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ Mᴴ.mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [Matrix.sub_mulVec, dotProduct_sub, ← hstar, hreal, sub_self]
  have hHerm : M.IsHermitian := (sub_eq_zero.mp hK).symm
  refine ⟨hHerm, fun x => ?_⟩
  have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (⇑x) ⬝ᵥ M.mulVec (⇑x) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      change star (x i) * M i j * x j = star (x i) * (M i j * x j)
      ring
  rw [hsum]
  exact hquad (⇑x)

/-! ### Inverse Choi bijection and two-way Terhal–Horodecki duality -/

/-- Inverse of `choiMatrix`, sending `C : Matrix (m × n) (m × n) ℂ` to the linear map
`X ↦ (fun j₁ j₂ => ∑ i₁, ∑ i₂, X i₁ i₂ * C (i₁, j₁) (i₂, j₂))`. -/
def mapOfChoi {m n : Type*} [Fintype m]
    (C : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := Matrix.of fun j₁ j₂ => ∑ i₁ : m, ∑ i₂ : m, X i₁ i₂ * C (i₁, j₁) (i₂, j₂)
  map_add' X Y := by
    ext j₁ j₂
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext j₁ j₂
    simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem choiMatrix_mapOfChoi {m n : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix (m × n) (m × n) ℂ) :
    choiMatrix (mapOfChoi C) = C := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [choiMatrix_apply]
  change (∑ a : m, ∑ b : m, Matrix.single i₁ i₂ (1 : ℂ) a b * C (a, j₁) (b, j₂)) =
    C (i₁, j₁) (i₂, j₂)
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single i₂]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ i₁) h

@[simp]
theorem mapOfChoi_choiMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    mapOfChoi (choiMatrix Φ) = Φ := by
  ext X j₁ j₂
  exact (apply_eq_sum_choiMatrix Φ X j₁ j₂).symm

/-- Choi-matrix characterization of decomposable maps: `Φ` is decomposable if and only if
`choiMatrix Φ = P + partialTransposeA Q` for positive semidefinite `P, Q`. -/
theorem isDecomposableMap_iff_exists_posSemidef {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsDecomposableMap Φ ↔
      ∃ P Q : Matrix (m × n) (m × n) ℂ,
        P.PosSemidef ∧ Q.PosSemidef ∧ choiMatrix Φ = P + partialTransposeA Q := by
  constructor
  · rintro ⟨Φ₁, Φ₂, hCP₁, hCP₂, rfl⟩
    refine ⟨choiMatrix Φ₁, choiMatrix Φ₂,
      (isCompletelyPositive_iff_choiMatrix_posSemidef Φ₁).mp hCP₁,
      (isCompletelyPositive_iff_choiMatrix_posSemidef Φ₂).mp hCP₂, ?_⟩
    rw [choiMatrix_add, choiMatrix_comp_transpose]
  · rintro ⟨P, Q, hP, hQ, hC⟩
    refine ⟨mapOfChoi P, mapOfChoi Q, ?_, ?_, ?_⟩
    · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_mapOfChoi]; exact hP
    · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_mapOfChoi]; exact hQ
    · apply_fun choiMatrix using fun Ψ₁ Ψ₂ h => by
        rw [← mapOfChoi_choiMatrix Ψ₁, ← mapOfChoi_choiMatrix Ψ₂, h]
      rw [hC, choiMatrix_add, choiMatrix_comp_transpose, choiMatrix_mapOfChoi,
        choiMatrix_mapOfChoi]

/-- **Terhal–Horodecki Pure-State Duality (Forward)**: if `Φ` is `k`-positive, then
`⟨ψ, C_Φ ψ⟩ ≥ 0` for every vector `ψ` of Schmidt rank at most `k`. -/
theorem choiMatrix_dotProduct_nonneg_of_isKPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] {k : ℕ}
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k Φ)
    {ψ : m × n → ℂ} (hψ : HasSchmidtRankAtMost k ψ) :
    0 ≤ star ψ ⬝ᵥ (choiMatrix Φ).mulVec ψ := by
  rcases hψ with ⟨u, v, rfl⟩
  let η : Fin k × m → ℂ := fun p => star (u p.1 p.2)
  let ξ : Fin k × n → ℂ := fun q => v q.1 q.2
  have hpos : (liftLeft (Fin k) Φ (pureProj η)).PosSemidef :=
    hΦ (pureProj_posSemidef η)
  have hval :
      star ξ ⬝ᵥ (liftLeft (Fin k) Φ (pureProj η)).mulVec ξ =
        star (∑ r : Fin k, vecTensor (u r) (v r)) ⬝ᵥ
          (choiMatrix Φ).mulVec (∑ r : Fin k, vecTensor (u r) (v r)) := by
    simp only [Matrix.mulVec, dotProduct, ξ, Finset.sum_apply,
      vecTensor_apply, Pi.star_apply, star_sum, star_mul']
    change (∑ p : Fin k × n,
        star (v p.1 p.2) *
          ∑ q : Fin k × n,
            Φ (blockSlice (pureProj η) p.1 q.1) p.2 q.2 * v q.1 q.2) =
      (∑ p : m × n,
        (∑ r : Fin k, star (u r p.1) * star (v r p.2)) *
          ∑ q : m × n, choiMatrix Φ p q * ∑ s : Fin k, u s q.1 * v s q.2)
    have hL :
        (∑ p : Fin k × n,
          star (v p.1 p.2) *
            ∑ q : Fin k × n,
              Φ (blockSlice (pureProj η) p.1 q.1) p.2 q.2 * v q.1 q.2) =
        ∑ r : Fin k, ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
          star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
            (u s i₂ * v s j₂) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      dsimp only
      rw [apply_eq_sum_choiMatrix]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      simp only [blockSlice_apply, pureProj_apply, η, star_star]
      ring
    have hR :
        (∑ p : m × n,
          (∑ r : Fin k, star (u r p.1) * star (v r p.2)) *
            ∑ q : m × n, choiMatrix Φ p q * ∑ s : Fin k, u s q.1 * v s q.2) =
        ∑ r : Fin k, ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
          star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
            (u s i₂ * v s j₂) := by
      calc
        (∑ p : m × n,
          (∑ r : Fin k, star (u r p.1) * star (v r p.2)) *
            ∑ q : m × n, choiMatrix Φ p q * ∑ s : Fin k, u s q.1 * v s q.2)
            = ∑ p : m × n, ∑ r : Fin k, ∑ q : m × n, ∑ s : Fin k,
                star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ r : Fin k, ∑ p : m × n, ∑ s : Fin k, ∑ q : m × n,
              star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ r : Fin k, ∑ s : Fin k, ∑ p : m × n, ∑ q : m × n,
              star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ r : Fin k, ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
              star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
                (u s i₂ * v s j₂) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              calc
                (∑ s : Fin k, ∑ p : m × n, ∑ q : m × n,
                  star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2))
                    = ∑ s : Fin k, ∑ j₁ : n, ∑ i₁ : m, ∑ j₂ : n, ∑ i₂ : m,
                        star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
                          (u s i₂ * v s j₂) := by
                      refine Finset.sum_congr rfl fun s _ => ?_
                      rw [Fintype.sum_prod_type_right]
                      refine Finset.sum_congr rfl fun j₁ _ =>
                        Finset.sum_congr rfl fun i₁ _ => ?_
                      rw [Fintype.sum_prod_type_right]
                _ = ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
                      star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
                        (u s i₂ * v s j₂) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun j₁ _ =>
                        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [hL, hR]
  rw [← hval]
  exact hpos.dotProduct_mulVec_nonneg ξ

/-- **Terhal–Horodecki Mixed-State Duality**: every `k`-positive linear map `Φ` satisfies
`0 ≤ Tr(C_Φ ρ)` on every `ρ ∈ InSchmidtCone k`. -/
theorem trace_choiMatrix_mul_nonneg_of_isKPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] {k : ℕ}
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k Φ)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : InSchmidtCone k ρ) :
    0 ≤ (choiMatrix Φ * ρ).trace := by
  rcases hρ with ⟨t, ψ, hψ, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [trace_mul_pureProj]
  exact choiMatrix_dotProduct_nonneg_of_isKPositive hΦ (hψ i)

/-- Every decomposable linear map `Φ = Φ₁ + Φ₂ ∘ T` satisfies `0 ≤ Tr(C_Φ ρ)` on every `IsPPT`
bipartite operator `ρ`. -/
theorem trace_choiMatrix_mul_nonneg_of_isDecomposableMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsDecomposableMap Φ)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ) :
    0 ≤ (choiMatrix Φ * ρ).trace := by
  rcases hΦ with ⟨Φ₁, Φ₂, hCP₁, hCP₂, rfl⟩
  have hP₁ : (choiMatrix Φ₁).PosSemidef :=
    (isCompletelyPositive_iff_choiMatrix_posSemidef Φ₁).mp hCP₁
  have hP₂ : (choiMatrix Φ₂).PosSemidef :=
    (isCompletelyPositive_iff_choiMatrix_posSemidef Φ₂).mp hCP₂
  have hρA : (partialTransposeA ρ).PosSemidef := ((isPPT_iff_partialTransposeA ρ).mp hρ).2
  rw [choiMatrix_add, choiMatrix_comp_transpose, Matrix.add_mul, Matrix.trace_add,
    trace_partialTransposeA_mul]
  exact add_nonneg (trace_mul_nonneg_of_posSemidef hP₁ hρ.1)
    (trace_mul_nonneg_of_posSemidef hP₂ hρA)

/-- **Two-Way Terhal–Horodecki Pure-State Duality**: `Φ` is `k`-positive if and only if
`⟨ψ, C_Φ ψ⟩ ≥ 0` for every vector `ψ` of Schmidt rank at most `k`. -/
theorem isKPositive_iff_choiMatrix_dotProduct_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositive k Φ ↔
      ∀ ψ : m × n → ℂ, HasSchmidtRankAtMost k ψ → 0 ≤ star ψ ⬝ᵥ (choiMatrix Φ).mulVec ψ := by
  constructor
  · exact fun hΦ _ hψ => choiMatrix_dotProduct_nonneg_of_isKPositive hΦ hψ
  · intro hnonneg X hX
    refine posSemidef_of_dotProduct_mulVec_nonneg fun ξ => ?_
    obtain ⟨t, w, rfl⟩ := (posSemidef_iff_exists_sum_pureProj X).mp hX
    rw [map_sum, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    let u : Fin k → m → ℂ := fun r i => star (w a (r, i))
    let v : Fin k → n → ℂ := fun r j => ξ (r, j)
    let ψ : m × n → ℂ := ∑ r : Fin k, vecTensor (u r) (v r)
    have hSR : HasSchmidtRankAtMost k ψ := ⟨u, v, rfl⟩
    have hEq : star ξ ⬝ᵥ (liftLeft (Fin k) Φ (pureProj (w a))).mulVec ξ =
        star ψ ⬝ᵥ (choiMatrix Φ).mulVec ψ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ψ,
        Finset.sum_apply, vecTensor_apply, star_sum, star_mul']
      change (∑ p : Fin k × n,
          star (ξ p) *
            ∑ q : Fin k × n, Φ (blockSlice (pureProj (w a)) p.1 q.1) p.2 q.2 * ξ q) =
        (∑ p : m × n,
          (∑ r : Fin k, star (u r p.1) * star (v r p.2)) *
            ∑ q : m × n, choiMatrix Φ p q * ∑ s : Fin k, u s q.1 * v s q.2)
      have hL :
          (∑ p : Fin k × n,
            star (ξ p) *
              ∑ q : Fin k × n, Φ (blockSlice (pureProj (w a)) p.1 q.1) p.2 q.2 * ξ q) =
          ∑ r : Fin k, ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
            star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
              (u s i₂ * v s j₂) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        dsimp only
        rw [apply_eq_sum_choiMatrix, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        simp only [blockSlice_apply, pureProj_apply, u, v, star_star]
        ring
      have hR :
          (∑ p : m × n,
            (∑ r : Fin k, star (u r p.1) * star (v r p.2)) *
              ∑ q : m × n, choiMatrix Φ p q * ∑ s : Fin k, u s q.1 * v s q.2) =
          ∑ r : Fin k, ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
            star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
              (u s i₂ * v s j₂) := by
        calc
          (∑ p : m × n,
            (∑ r : Fin k, star (u r p.1) * star (v r p.2)) *
              ∑ q : m × n, choiMatrix Φ p q * ∑ s : Fin k, u s q.1 * v s q.2)
              = ∑ p : m × n, ∑ r : Fin k, ∑ q : m × n, ∑ s : Fin k,
                  star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ r : Fin k, ∑ s : Fin k, ∑ p : m × n, ∑ q : m × n,
                star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => ?_
                calc
                  (∑ p : m × n, ∑ q : m × n, ∑ s : Fin k,
                    star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2))
                      = ∑ p : m × n, ∑ s : Fin k, ∑ q : m × n,
                          star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2) :=
                        Finset.sum_congr rfl fun p _ => Finset.sum_comm
                  _ = ∑ s : Fin k, ∑ p : m × n, ∑ q : m × n,
                        star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2) :=
                        Finset.sum_comm
          _ = ∑ r : Fin k, ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
                star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
                  (u s i₂ * v s j₂) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                calc
                  (∑ s : Fin k, ∑ p : m × n, ∑ q : m × n,
                    star (u r p.1) * star (v r p.2) * choiMatrix Φ p q * (u s q.1 * v s q.2))
                      = ∑ s : Fin k, ∑ j₁ : n, ∑ i₁ : m, ∑ j₂ : n, ∑ i₂ : m,
                          star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
                            (u s i₂ * v s j₂) := by
                        refine Finset.sum_congr rfl fun s _ => ?_
                        rw [Fintype.sum_prod_type_right]
                        refine Finset.sum_congr rfl fun j₁ _ =>
                          Finset.sum_congr rfl fun i₁ _ => Fintype.sum_prod_type_right _
                  _ = ∑ j₁ : n, ∑ s : Fin k, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
                        star (u r i₁) * star (v r j₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) *
                          (u s i₂ * v s j₂) := by
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun j₁ _ =>
                          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      rw [hL, hR]
    rw [hEq]
    exact hnonneg ψ hSR

/-- **Two-Way Terhal–Horodecki Mixed-State Duality**: `Φ` is `k`-positive if and only if
`0 ≤ Tr(C_Φ ρ)` on every `ρ ∈ InSchmidtCone k`. -/
theorem isKPositive_iff_trace_choiMatrix_mul_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositive k Φ ↔
      ∀ ρ : Matrix (m × n) (m × n) ℂ, InSchmidtCone k ρ → 0 ≤ (choiMatrix Φ * ρ).trace := by
  constructor
  · exact fun hΦ _ hρ => trace_choiMatrix_mul_nonneg_of_isKPositive hΦ hρ
  · intro hall
    rw [isKPositive_iff_choiMatrix_dotProduct_nonneg]
    intro ψ hψ
    rw [← trace_mul_pureProj]
    exact hall (pureProj ψ) (inSchmidtCone_pureProj hψ)

/-- Monotonicity of `k`-positivity: if `k₁ ≤ k₂`, every `k₂`-positive map is `k₁`-positive. -/
theorem isKPositive_anti {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k₂ Φ) :
    IsKPositive k₁ Φ := by
  rw [isKPositive_iff_choiMatrix_dotProduct_nonneg] at hΦ ⊢
  exact fun ψ hψ => hΦ ψ (hasSchmidtRankAtMost_mono hk hψ)

/-- Every `k`-positive linear map with `1 ≤ k` has a Hermitian Choi matrix. -/
theorem isHermitian_choiMatrix_of_isKPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] {k : ℕ} (hk : 1 ≤ k)
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k Φ) :
    (choiMatrix Φ).IsHermitian := by
  classical
  have h1 : IsKPositive 1 Φ := isKPositive_anti hk hΦ
  have hquad := (isKPositive_iff_choiMatrix_dotProduct_nonneg 1 Φ).mp h1
  let M : (m → ℂ) → Matrix n n ℂ := fun u j₁ j₂ =>
    ∑ i₁ : m, ∑ i₂ : m, star (u i₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) * u i₂
  have hMHerm : ∀ u : m → ℂ, (M u).IsHermitian := by
    intro u
    refine (posSemidef_of_dotProduct_mulVec_nonneg (M := M u) fun v => ?_).1
    have hv : star v ⬝ᵥ (M u).mulVec v =
        star (vecTensor u v) ⬝ᵥ (choiMatrix Φ).mulVec (vecTensor u v) := by
      simp only [dotProduct, Matrix.mulVec, M, vecTensor_apply, Pi.star_apply, star_mul',
        Fintype.sum_prod_type_right, Finset.mul_sum, Finset.sum_mul]
      calc
        (∑ j₁ : n, ∑ j₂ : n, ∑ i₁ : m, ∑ i₂ : m,
          star (v j₁) * (star (u i₁) * choiMatrix Φ (i₁, j₁) (i₂, j₂) * u i₂ * v j₂))
            = ∑ j₁ : n, ∑ i₁ : m, ∑ j₂ : n, ∑ i₂ : m,
                star (u i₁) * star (v j₁) * (choiMatrix Φ (i₁, j₁) (i₂, j₂) * (u i₂ * v j₂)) := by
              refine Finset.sum_congr rfl fun j₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₁ _ =>
                Finset.sum_congr rfl fun j₂ _ =>
                  Finset.sum_congr rfl fun i₂ _ => by ring
        _ = _ := rfl
    rw [hv]
    exact hquad (vecTensor u v) (hasSchmidtRankAtMost_vecTensor u v)
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  let N : Matrix m m ℂ := fun a b =>
    choiMatrix Φ (a, j₁) (b, j₂) - star (choiMatrix Φ (b, j₂) (a, j₁))
  have hN : N = 0 := by
    refine matrix_eq_zero_of_dotProduct_mulVec_eq_zero fun u => ?_
    have hMu : star (M u j₂ j₁) = M u j₁ j₂ := by
      have := congr_fun (congr_fun (hMHerm u).eq j₁) j₂
      simpa [Matrix.conjTranspose_apply] using this
    have hexp : star u ⬝ᵥ N.mulVec u = M u j₁ j₂ - star (M u j₂ j₁) := by
      have hL : star u ⬝ᵥ N.mulVec u =
          (∑ a : m, ∑ b : m, star (u a) * choiMatrix Φ (a, j₁) (b, j₂) * u b) -
          (∑ a : m, ∑ b : m, star (u a) * star (choiMatrix Φ (b, j₂) (a, j₁)) * u b) := by
        simp only [dotProduct, Matrix.mulVec, N, Pi.star_apply, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hR : star (M u j₂ j₁) =
          ∑ a : m, ∑ b : m, star (u a) * star (choiMatrix Φ (b, j₂) (a, j₁)) * u b := by
        simp only [M, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hL, hR]
    rw [hexp, hMu, sub_self]
  have h0 : N i₁ i₂ = 0 := by rw [hN]; rfl
  dsimp [N] at h0
  rw [Matrix.conjTranspose_apply]
  exact (sub_eq_zero.mp h0).symm

/-! ### Bipartite Choi tensor-factor swap duality -/

/-- Bipartite tensor-factor swap sending `C : Matrix (m × n) (m × n) ℂ` to
`Matrix (n × m) (n × m) ℂ` by swapping the two tensor factors. -/
def swapBipartiteMatrix {m n : Type*}
    (C : Matrix (m × n) (m × n) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun p q => C (p.2, p.1) (q.2, q.1)

/-- Dual linear map `swapChoiMap Φ : M_n(ℂ) →ₗ[ℂ] M_m(ℂ)` whose Choi matrix is the bipartite tensor
swap of `choiMatrix Φ`, satisfying `swapChoiMap Φ (E_{b₁, b₂}) i₁ i₂ = Φ (E_{i₁, i₂}) b₁ b₂`. -/
def swapChoiMap {m n : Type*} [Fintype n] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
  mapOfChoi (swapBipartiteMatrix (choiMatrix Φ))

theorem choiMatrix_swapChoiMap {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (swapChoiMap Φ) = swapBipartiteMatrix (choiMatrix Φ) :=
  choiMatrix_mapOfChoi _

theorem swapChoiMap_swapChoiMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    swapChoiMap (swapChoiMap Φ) = Φ := by
  apply_fun choiMatrix using fun M₁ M₂ h => by
    rw [← mapOfChoi_choiMatrix M₁, ← mapOfChoi_choiMatrix M₂, h]
  rw [choiMatrix_swapChoiMap, choiMatrix_swapChoiMap]
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  rfl

private theorem posSemidef_swapBipartiteMatrix {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix (m × n) (m × n) ℂ} (hP : P.PosSemidef) :
    (swapBipartiteMatrix P).PosSemidef := by
  let e : n × m ≃ m × n := Equiv.prodComm n m
  refine posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_
  let y : m × n → ℂ := fun p => x (p.2, p.1)
  have hnn := hP.dotProduct_mulVec_nonneg y
  have hEq : star x ⬝ᵥ (swapBipartiteMatrix P).mulVec x = star y ⬝ᵥ P.mulVec y := by
    change (∑ p : n × m, star (x p) * ∑ q : n × m, P (p.2, p.1) (q.2, q.1) * x q) =
      ∑ p' : m × n, star (y p') * ∑ q' : m × n, P p' q' * y q'
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨b₁, i₁⟩ _ => ?_
    dsimp only [e, Equiv.prodComm_apply, y]
    congr 1
    rw [← e.sum_comp]
    rfl
  rwa [hEq]

private theorem isKPositive_swapChoiMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ}
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k Φ) :
    IsKPositive k (swapChoiMap Φ) := by
  rw [isKPositive_iff_choiMatrix_dotProduct_nonneg] at hΦ ⊢
  intro η ⟨U, W, hUW⟩
  rw [choiMatrix_swapChoiMap]
  let ξ : m × n → ℂ := fun p => η (p.2, p.1)
  have hSR : HasSchmidtRankAtMost k ξ := by
    refine ⟨W, U, ?_⟩
    ext ⟨a, b⟩
    have h := congrFun hUW (b, a)
    dsimp only [ξ]
    rw [h]
    simp only [Finset.sum_apply, vecTensor_apply, mul_comm]
  have hnn := hΦ ξ hSR
  let e : n × m ≃ m × n := Equiv.prodComm n m
  have hEq : star η ⬝ᵥ (swapBipartiteMatrix (choiMatrix Φ)).mulVec η =
      star ξ ⬝ᵥ (choiMatrix Φ).mulVec ξ := by
    change (∑ p : n × m, star (η p) * ∑ q : n × m, choiMatrix Φ (p.2, p.1) (q.2, q.1) * η q) =
      ∑ p' : m × n, star (ξ p') * ∑ q' : m × n, choiMatrix Φ p' q' * ξ q'
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨b₁, a₁⟩ _ => ?_
    dsimp only [e, Equiv.prodComm_apply, ξ]
    congr 1
    rw [← e.sum_comp]
    rfl
  rwa [hEq]

theorem isKPositive_swapChoiMap_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsKPositive k (swapChoiMap Φ) ↔ IsKPositive k Φ := by
  refine ⟨fun h => ?_, isKPositive_swapChoiMap⟩
  have h2 := isKPositive_swapChoiMap h
  rwa [swapChoiMap_swapChoiMap] at h2

private theorem isDecomposableMap_swapChoiMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsDecomposableMap Φ) :
    IsDecomposableMap (swapChoiMap Φ) := by
  rcases hΦ with ⟨Ψ₁, Ψ₂, hCP₁, hCP₂, hEq⟩
  let P' : Matrix (n × m) (n × m) ℂ := swapBipartiteMatrix (choiMatrix Ψ₁)
  let Q' : Matrix (n × m) (n × m) ℂ := (swapBipartiteMatrix (choiMatrix Ψ₂))ᵀ
  have hP'_psd : P'.PosSemidef :=
    posSemidef_swapBipartiteMatrix ((isCompletelyPositive_iff_choiMatrix_posSemidef Ψ₁).mp hCP₁)
  have hQ'_psd : Q'.PosSemidef :=
    posSemidef_transpose (posSemidef_swapBipartiteMatrix
      ((isCompletelyPositive_iff_choiMatrix_posSemidef Ψ₂).mp hCP₂))
  refine ⟨mapOfChoi P', mapOfChoi Q',
    (isCompletelyPositive_iff_choiMatrix_posSemidef _).mpr
      (by rw [choiMatrix_mapOfChoi]; exact hP'_psd),
    (isCompletelyPositive_iff_choiMatrix_posSemidef _).mpr
      (by rw [choiMatrix_mapOfChoi]; exact hQ'_psd),
    ?_⟩
  apply_fun choiMatrix using fun M₁ M₂ h => by
    rw [← mapOfChoi_choiMatrix M₁, ← mapOfChoi_choiMatrix M₂, h]
  rw [choiMatrix_swapChoiMap, hEq, choiMatrix_add, choiMatrix_comp_transpose,
    choiMatrix_add, choiMatrix_comp_transpose, choiMatrix_mapOfChoi, choiMatrix_mapOfChoi]
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  dsimp [swapBipartiteMatrix, P', Q', partialTransposeA, Matrix.transpose_apply]

theorem isDecomposableMap_swapChoiMap_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsDecomposableMap (swapChoiMap Φ) ↔ IsDecomposableMap Φ := by
  refine ⟨fun h => ?_, isDecomposableMap_swapChoiMap⟩
  have h2 := isDecomposableMap_swapChoiMap h
  rwa [swapChoiMap_swapChoiMap] at h2

end TruthMines.Core.InformationTheory.Quantum
