import TruthMines.QuquartPPTSchmidtNumber.Basic

/-!
# Choi–Jamiołkowski Duality, `k`-Positive Maps, Decomposability, and the Range Criterion

Formalizes the duality between bipartite Schmidt-number cones `InSchmidtCone k` and `k`-positive
linear maps between matrix algebras, Choi's complete-positivity theorem, decomposable positive
maps (`Φ = Φ₁ + Φ₂ ∘ T`), and the algebraic range criterion for lower-bounding the Schmidt number
of positive semidefinite operators.

## Main definitions
* `choiMatrix Φ`: Choi matrix `C_Φ = ∑_{i₁,i₂} E_{i₁,i₂} ⊗ Φ(E_{i₁,i₂})`.
* `amplifiedMap k Φ`: amplified map `id_k ⊗ Φ : M_k(M_m(ℂ)) →ₗ[ℂ] M_k(M_n(ℂ))`.
* `IsKPositive k Φ`, `IsCompletelyPositive Φ`, and `IsDecomposableMap Φ`.

## Main theorems
* `trace_mul_pureProj` & `trace_mul_nonneg_of_posSemidef`: `Tr(W |ψ⟩⟨ψ|) = ⟨ψ, W ψ⟩` and
  `0 ≤ Tr(P σ)` for positive semidefinite `P, σ`.
* `isCompletelyPositive_iff_choiMatrix_posSemidef`: Choi's theorem characterizing completely
  positive maps via `PosSemidef (choiMatrix Φ)`.
* `choiMatrix_dotProduct_nonneg_of_isKPositive` & `trace_choiMatrix_mul_nonneg_of_isKPositive`:
  every `k`-positive map has nonnegative Choi expectation on vectors of Schmidt rank `≤ k` and
  nonnegative trace pairing with `InSchmidtCone k`.
* `trace_choiMatrix_mul_nonneg_of_isDecomposableMap`: every decomposable map has nonnegative trace
  pairing with every `IsPPT` operator.
* `schmidtNumber_gt_and_not_decomposable_of_witness`: a single `k`-positive map `Φ` and `IsPPT`
  operator `ρ` with `(choiMatrix Φ * ρ).trace.re < 0` simultaneously certifies `¬ InSchmidtCone k ρ`
  and `¬ IsDecomposableMap Φ`.
* `not_inSchmidtCone_of_range_orthog`: exact algebraic range criterion certifying
  `¬ InSchmidtCone k ρ` without eigenvalue perturbations or floating-point arithmetic.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Trace pairings and Choi–Jamiołkowski correspondence -/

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
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj σ).mp hσ
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [trace_mul_pureProj]
  exact hP.dotProduct_mulVec_nonneg (ψ i)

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

/-- The Choi–Jamiołkowski matrix `C_Φ = ∑_{i₁, i₂} E_{i₁, i₂} ⊗ Φ(E_{i₁, i₂})` of a linear map
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`. -/
def choiMatrix {m n : Type*} [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

@[simp]
theorem choiMatrix_apply {m n : Type*} [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (p q : m × n) :
    choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 1) p.2 q.2 := rfl

theorem choiMatrix_add {m n : Type*} [DecidableEq m]
    (Φ₁ Φ₂ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (Φ₁ + Φ₂) = choiMatrix Φ₁ + choiMatrix Φ₂ := by
  ext p q
  simp [choiMatrix]

/-- Transpose linear map `X ↦ Xᵀ` on `Matrix m m ℂ`. -/
def transposeLinearMap (m : Type*) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

theorem choiMatrix_comp_transpose {m n : Type*} [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix (Φ.comp (transposeLinearMap m)) = partialTransposeA (choiMatrix Φ) := by
  ext p q
  simp [choiMatrix, transposeLinearMap, partialTransposeA, Matrix.transpose_single]

/-- Reconstructs `Φ(X)` from its Choi matrix via `Φ(X)_{j₁, j₂} = ∑_{i₁, i₂} X_{i₁, i₂} C_Φ((i₁, j₁), (i₂, j₂))`. -/
theorem apply_eq_sum_choiMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) (j₁ j₂ : n) :
    Φ X j₁ j₂ = ∑ i₁ : m, ∑ i₂ : m, X i₁ i₂ * choiMatrix Φ (i₁, j₁) (i₂, j₂) := by
  have hX : X = ∑ i₁ : m, ∑ i₂ : m, X i₁ i₂ • Matrix.single i₁ i₂ (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiMatrix]

/-! ### `k`-Positivity, complete positivity, Choi's theorem, and decomposability -/

/-- Extracts the `(r, s)` block of `X : Matrix (Fin k × m) (Fin k × m) ℂ` as a `Matrix m m ℂ`. -/
def blockSlice {k : ℕ} {m : Type*}
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (r s : Fin k) : Matrix m m ℂ :=
  fun i₁ i₂ => X (r, i₁) (s, i₂)

theorem blockSlice_add {k : ℕ} {m : Type*}
    (X Y : Matrix (Fin k × m) (Fin k × m) ℂ) (r s : Fin k) :
    blockSlice (X + Y) r s = blockSlice X r s + blockSlice Y r s := rfl

theorem blockSlice_smul {k : ℕ} {m : Type*}
    (c : ℂ) (X : Matrix (Fin k × m) (Fin k × m) ℂ) (r s : Fin k) :
    blockSlice (c • X) r s = c • blockSlice X r s := rfl

/-- The amplified linear map `id_k ⊗ Φ` acting on block matrices `Matrix (Fin k × m) (Fin k × m) ℂ`. -/
def amplifiedMap {m n : Type*} (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (Fin k × m) (Fin k × m) ℂ →ₗ[ℂ] Matrix (Fin k × n) (Fin k × n) ℂ where
  toFun X := fun p q => Φ (blockSlice X p.1 q.1) p.2 q.2
  map_add' X Y := by
    ext p q
    rw [blockSlice_add, map_add, Matrix.add_apply]
    rfl
  map_smul' c X := by
    ext p q
    rw [blockSlice_smul, map_smul, RingHom.id_apply, Matrix.smul_apply]
    rfl

@[simp]
theorem amplifiedMap_apply {m n : Type*} (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (p q : Fin k × n) :
    amplifiedMap k Φ X p q = Φ (blockSlice X p.1 q.1) p.2 q.2 := rfl

/-- A linear map `Φ : M_m(ℂ) → M_n(ℂ)` is `k`-positive if `id_k ⊗ Φ` preserves positive
semidefiniteness. -/
def IsKPositive {m n : Type*} [Fintype m] [Fintype n] (k : ℕ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X : Matrix (Fin k × m) (Fin k × m) ℂ, X.PosSemidef → (amplifiedMap k Φ X).PosSemidef

/-- Complete positivity (`k`-positive for every ancilla dimension `k : ℕ`). -/
def IsCompletelyPositive {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ k : ℕ, IsKPositive k Φ

/-- A linear map `Φ : M_m(ℂ) → M_n(ℂ)` is decomposable if `Φ = Φ₁ + Φ₂ ∘ T` for completely
positive maps `Φ₁, Φ₂`. -/
def IsDecomposableMap {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ Φ₁ Φ₂ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ,
    IsCompletelyPositive Φ₁ ∧ IsCompletelyPositive Φ₂ ∧
      Φ = Φ₁ + Φ₂.comp (transposeLinearMap m)

theorem isKPositive_of_isCompletelyPositive {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ) (k : ℕ) :
    IsKPositive k Φ :=
  hΦ k

/-- **Choi's Theorem**: a linear map `Φ : M_m(ℂ) → M_n(ℂ)` is completely positive if and only if
its Choi matrix `choiMatrix Φ` is positive semidefinite. -/
theorem isCompletelyPositive_iff_choiMatrix_posSemidef {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  classical
  constructor
  · intro hCP
    let e := Fintype.equivFin m
    let Ω : Fin (Fintype.card m) × m → ℂ := fun p => if e p.2 = p.1 then 1 else 0
    have hΩ : (amplifiedMap (Fintype.card m) Φ (pureProj Ω)).PosSemidef :=
      hCP (Fintype.card m) (pureProj Ω) (pureProj_posSemidef Ω)
    let E : Matrix (m × n) (Fin (Fintype.card m) × n) ℂ :=
      kroneckerMap (fun i r => if e i = r then 1 else 0) (1 : Matrix n n ℂ)
    have hcong : E * amplifiedMap (Fintype.card m) Φ (pureProj Ω) * Eᴴ = choiMatrix Φ := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, kroneckerMap,
        Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero]
      have h1 :
          (∑ x : Fin (Fintype.card m) × n,
            (∑ y : Fin (Fintype.card m) × n,
              (if e i₁ = y.1 then (1 : ℂ) else 0) * (if j₁ = y.2 then 1 else 0) *
                amplifiedMap (Fintype.card m) Φ (pureProj Ω) y x) *
            ((if e i₂ = x.1 then 1 else 0) * (if j₂ = x.2 then 1 else 0))) =
          amplifiedMap (Fintype.card m) Φ (pureProj Ω) (e i₁, j₁) (e i₂, j₂) := by
        rw [Finset.sum_eq_single (e i₂, j₂)]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (e i₁, j₁)]
          · simp
          · rintro ⟨r, j⟩ _ hne
            by_cases hr : e i₁ = r
            · subst hr
              have hj : j₁ ≠ j := fun h => hne (by subst h; rfl)
              simp [hj]
            · simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rintro ⟨r, j⟩ _ hne
          by_cases hr : e i₂ = r
          · subst hr
            have hj : j₂ ≠ j := fun h => hne (by subst h; rfl)
            simp [hj]
          · simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      change (∑ x : Fin (Fintype.card m) × n,
          (∑ y : Fin (Fintype.card m) × n,
            (if e i₁ = y.1 then (1 : ℂ) else 0) * (if j₁ = y.2 then 1 else 0) *
              amplifiedMap (Fintype.card m) Φ (pureProj Ω) y x) *
          ((if e i₂ = x.1 then 1 else 0) * (if j₂ = x.2 then 1 else 0))) =
        choiMatrix Φ (i₁, j₁) (i₂, j₂)
      rw [h1, amplifiedMap_apply, choiMatrix_apply]
      have hblk : blockSlice (pureProj Ω) (e i₁) (e i₂) = Matrix.single i₁ i₂ 1 := by
        ext a b
        simp only [blockSlice, pureProj, Ω, Matrix.single_apply, apply_ite star, star_one, star_zero]
        by_cases ha : i₁ = a <;> by_cases hb : i₂ = b
        · subst ha; subst hb; simp
        · subst ha
          have hneb : e b ≠ e i₂ := fun h => hb (e.injective h).symm
          simp [hb, hneb]
        · have hnea : e a ≠ e i₁ := fun h => ha (e.injective h).symm
          simp [ha, hnea]
        · have hnea : e a ≠ e i₁ := fun h => ha (e.injective h).symm
          simp [ha, hnea]
      rw [hblk]
    rw [← hcong]
    exact hΩ.mul_mul_conjTranspose_same E
  · intro hChoi k X hX
    obtain ⟨t, φ, hφ⟩ := (posSemidef_iff_exists_sum_pureProj (choiMatrix Φ)).mp hChoi
    let K : Fin t → Matrix n m ℂ := fun a j i => φ a (i, j)
    have hKraus : amplifiedMap k Φ X =
        ∑ a : Fin t, localCongruence (1 : Matrix (Fin k) (Fin k) ℂ) (K a) X := by
      ext ⟨r, j₁⟩ ⟨s, j₂⟩
      rw [amplifiedMap_apply, apply_eq_sum_choiMatrix, hφ, Matrix.sum_apply]
      simp only [blockSlice, Matrix.sum_apply, pureProj_apply, localCongruence, Matrix.mul_apply,
        Matrix.conjTranspose_apply, kroneckerMap, Matrix.one_apply, K, star_mul', apply_ite star,
        star_one, star_zero]
      -- Swap outer sum over `a : Fin t` to the outside on LHS:
      calc
        (∑ i₁ : m, ∑ i₂ : m, X (r, i₁) (s, i₂) * ∑ a : Fin t, φ a (i₁, j₁) * star (φ a (i₂, j₂)))
            = ∑ a : Fin t, ∑ i₁ : m, ∑ i₂ : m,
                X (r, i₁) (s, i₂) * (φ a (i₁, j₁) * star (φ a (i₂, j₂))) := by
              have hdist :
                  (∑ i₁ : m, ∑ i₂ : m,
                    X (r, i₁) (s, i₂) * ∑ a : Fin t, φ a (i₁, j₁) * star (φ a (i₂, j₂))) =
                  ∑ i₁ : m, ∑ a : Fin t, ∑ i₂ : m,
                    X (r, i₁) (s, i₂) * (φ a (i₁, j₁) * star (φ a (i₂, j₂))) := by
                refine Finset.sum_congr rfl fun i₁ _ => ?_
                calc
                  (∑ i₂ : m, X (r, i₁) (s, i₂) * ∑ a : Fin t, φ a (i₁, j₁) * star (φ a (i₂, j₂)))
                      = ∑ i₂ : m, ∑ a : Fin t,
                          X (r, i₁) (s, i₂) * (φ a (i₁, j₁) * star (φ a (i₂, j₂))) := by
                        refine Finset.sum_congr rfl fun i₂ _ => Finset.mul_sum _ _ _
                  _ = ∑ a : Fin t, ∑ i₂ : m,
                        X (r, i₁) (s, i₂) * (φ a (i₁, j₁) * star (φ a (i₂, j₂))) :=
                        Finset.sum_comm
              rw [hdist, Finset.sum_comm]
        _ = ∑ a : Fin t,
              ∑ x : Fin k × m,
                (∑ y : Fin k × m, (if r = y.1 then (1 : ℂ) else 0) * φ a (y.2, j₁) * X y x) *
                  ((if s = x.1 then 1 else 0) * star (φ a (x.2, j₂))) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              symm
              rw [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single s]
              · simp only [↓reduceIte, one_mul]
                calc
                  (∑ i₂ : m,
                    (∑ y : Fin k × m, (if r = y.1 then (1 : ℂ) else 0) * φ a (y.2, j₁) * X y (s, i₂)) *
                      star (φ a (i₂, j₂)))
                      = ∑ i₂ : m, ∑ i₁ : m,
                          X (r, i₁) (s, i₂) * (φ a (i₁, j₁) * star (φ a (i₂, j₂))) := by
                        refine Finset.sum_congr rfl fun i₂ _ => ?_
                        rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
                        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
                          refine Finset.sum_congr rfl fun i₁ _ => by ring
                        · intro r' _ hr'; simp [hr'.symm]
                        · intro h; exact absurd (Finset.mem_univ r) h
                  _ = ∑ i₁ : m, ∑ i₂ : m,
                        X (r, i₁) (s, i₂) * (φ a (i₁, j₁) * star (φ a (i₂, j₂))) :=
                        Finset.sum_comm
              · intro s' _ hs'
                refine Finset.sum_eq_zero fun i₂ _ => ?_
                simp [hs'.symm]
              · intro h; exact absurd (Finset.mem_univ s) h
    rw [hKraus]
    classical
    have hsum : ∀ s : Finset (Fin t),
        (∑ a ∈ s, localCongruence (1 : Matrix (Fin k) (Fin k) ℂ) (K a) X).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin k × n) (Fin k × n) ℂ).PosSemidef)
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (localCongruence_posSemidef (1 : Matrix (Fin k) (Fin k) ℂ) (K a) hX).add ih
    exact hsum Finset.univ

/-- **Terhal–Horodecki Pure-State Duality**: if `Φ` is `k`-positive, then `⟨ψ, C_Φ ψ⟩ ≥ 0` for
every vector `ψ` of Schmidt rank at most `k`. -/
theorem choiMatrix_dotProduct_nonneg_of_isKPositive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] {k : ℕ}
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k Φ)
    {ψ : m × n → ℂ} (hψ : HasSchmidtRankAtMost k ψ) :
    0 ≤ star ψ ⬝ᵥ (choiMatrix Φ).mulVec ψ := by
  rcases hψ with ⟨u, v, rfl⟩
  let η : Fin k × m → ℂ := fun p => star (u p.1 p.2)
  let ξ : Fin k × n → ℂ := fun q => v q.1 q.2
  have hpos : (amplifiedMap k Φ (pureProj η)).PosSemidef :=
    hΦ (pureProj η) (pureProj_posSemidef η)
  have hval :
      star ξ ⬝ᵥ (amplifiedMap k Φ (pureProj η)).mulVec ξ =
        star (∑ r : Fin k, vecTensor (u r) (v r)) ⬝ᵥ
          (choiMatrix Φ).mulVec (∑ r : Fin k, vecTensor (u r) (v r)) := by
    simp only [Matrix.mulVec, dotProduct, amplifiedMap_apply, ξ, Finset.sum_apply,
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
      simp only [blockSlice, pureProj, η, star_star]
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

/-- **Joint Witness Theorem**: if `Φ` is `k`-positive, `ρ` is `IsPPT`, and
`(choiMatrix Φ * ρ).trace.re < 0`, then `ρ` has Schmidt number strictly exceeding `k`
(`¬ InSchmidtCone k ρ`) and `Φ` is indecomposable (`¬ IsDecomposableMap Φ`). -/
theorem schmidtNumber_gt_and_not_decomposable_of_witness {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] {k : ℕ}
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsKPositive k Φ)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : IsPPT ρ)
    (hwit : (choiMatrix Φ * ρ).trace.re < 0) :
    ¬ InSchmidtCone k ρ ∧ ¬ IsDecomposableMap Φ := by
  constructor
  · intro hS
    have hnn := trace_choiMatrix_mul_nonneg_of_isKPositive hΦ hS
    exact not_le_of_gt hwit (Complex.nonneg_iff.mp hnn).1
  · intro hD
    have hnn := trace_choiMatrix_mul_nonneg_of_isDecomposableMap hD hρ
    exact not_le_of_gt hwit (Complex.nonneg_iff.mp hnn).1

/-! ### Exact algebraic range criterion for Schmidt-number lower bounds -/

/-- If `ρ = ∑ i, |ψ_i⟩⟨ψ_i|` and `z ∈ ker ρ`, then `⟨z, ψ_i⟩ = 0` for every summand `ψ_i`
(equivalently, every summand `ψ_i` lies in `(ker ρ)ᗮ = range ρ`). -/
theorem dotProduct_eq_zero_of_sum_pureProj_mulVec_eq_zero {α : Type*} [Fintype α]
    {t : ℕ} {ψ : Fin t → α → ℂ} {z : α → ℂ}
    (hz : (∑ i : Fin t, pureProj (ψ i)).mulVec z = 0) (i : Fin t) :
    star z ⬝ᵥ ψ i = 0 := by
  have hquad : star z ⬝ᵥ (∑ j : Fin t, pureProj (ψ j)).mulVec z = 0 := by
    rw [hz, dotProduct_zero]
  have hsum : (∑ j : Fin t, Complex.normSq (star (ψ j) ⬝ᵥ z)) = 0 := by
    have h1 : star z ⬝ᵥ (∑ j : Fin t, pureProj (ψ j)).mulVec z =
        ∑ j : Fin t, ((Complex.normSq (star (ψ j) ⬝ᵥ z) : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_dotProduct_pureProj_mulVec, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hquad] at h1
    exact_mod_cast h1.symm
  have hi : Complex.normSq (star (ψ i) ⬝ᵥ z) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hsum i
      (Finset.mem_univ i)
  have h0 : star (ψ i) ⬝ᵥ z = 0 := Complex.normSq_eq_zero.mp hi
  have hconj : star (star (ψ i) ⬝ᵥ z) = star z ⬝ᵥ ψ i := by
    simp [dotProduct, mul_comm]
  rw [← hconj, h0, star_zero]

/-- **Algebraic Range Criterion for Schmidt Number**: if every vector `ψ ∈ (ker ρ)ᗮ` of Schmidt
rank at most `k` satisfies `⟨w, ψ⟩ = 0` for some probe vector `w` with `⟨w, ρ w⟩ ≠ 0`, then
`ρ ∉ InSchmidtCone k` (`SN(ρ) ≥ k + 1`). -/
theorem not_inSchmidtCone_of_range_orthog {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
    (ρ : Matrix (m × n) (m × n) ℂ) (w : m × n → ℂ)
    (hw_pos : star w ⬝ᵥ ρ.mulVec w ≠ 0)
    (hrange : ∀ ψ : m × n → ℂ,
      (∀ z : m × n → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ ψ = 0) →
      HasSchmidtRankAtMost k ψ → star w ⬝ᵥ ψ = 0) :
    ¬ InSchmidtCone k ρ := by
  rintro ⟨t, ψ, hSR, hρ⟩
  apply hw_pos
  rw [hρ, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have horth : star w ⬝ᵥ ψ i = 0 := by
    refine hrange (ψ i) (fun z hz => ?_) (hSR i)
    rw [hρ] at hz
    exact dotProduct_eq_zero_of_sum_pureProj_mulVec_eq_zero hz i
  have hconj : star (ψ i) ⬝ᵥ w = 0 := by
    have h1 : star (star w ⬝ᵥ ψ i) = star (ψ i) ⬝ᵥ w := by
      simp [dotProduct, mul_comm]
    rw [← h1, horth, star_zero]
  rw [pureProj_mulVec, hconj, zero_smul, dotProduct_zero]

end TruthMines.QuquartPPTSchmidtNumber
