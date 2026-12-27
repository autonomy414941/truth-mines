module

public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusKZLinearAlgebra

set_option autoImplicit false

/-!
# Korkine–Zolotarev Ellipsoid Covering and Cauchy–Schwarz Ball Soundness

This module establishes the continuous and discrete geometry-of-numbers soundness lemmas for the
`𝕋^6` Korkine–Zolotarev / Babai ellipsoid DAG verifier (`SixTorusKZVerifier.lean`), building on
`SixTorusKZLinearAlgebra.lean`:

- **Section 4A**: Signed coordinate permutation matrices `signedPermMat`, `GL_2(ℤ)` generator
  invariance of `subtorusFromGenerators`, and non-emptiness of `\ker_{\mathbb{Z}}(A) \setminus \{0\}`
  for right-invertible `2 × d` integer matrices (`d ≥ 3`).
- **Section 4B**: Gram and adjugate positive-definiteness, existence and `ℤ`-primitivity of a
  `G⁻¹`-shortest nonzero kernel vector, the Korkine–Zolotarev `3 / 4` successive-minimum ratio
  bound, and inductive dual nearest-plane covering (`κ_3 = 0`, `κ_4 = 1 / 3`, `κ_5 = 7 / 9`,
  `κ_6 = 37 / 27`).
- **Section 4C**: Standard and lifted `(G, adj)` Cauchy–Schwarz inequalities and soundness of
  `checkBall{5,4,3}`, `killedByBalls{5,4,3}`, `checkLiftedBall{5,4}`, and `checkLiftedRat3`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators Matrix
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree

/-! ### Section 4A: Signed Permutation Matrices, `GL_2(ℤ)` Invariance, & Kernel Non-Emptiness -/

/-- The `n × n` signed permutation matrix with `(signedPermMat σ ε) j k = ε k` when `j = σ k`
and `0` otherwise, so `(u * signedPermMat σ ε) r k = ε k * u r (σ k)`. -/
def signedPermMat {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k ↦ if j = σ k then ε k else 0

lemma mul_signedPermMat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ) (r : Fin m) (k : Fin n) :
    (M * signedPermMat σ ε) r k = M r (σ k) * ε k := by
  simp [Matrix.mul_apply, signedPermMat]

lemma signedPermMat_mul_transpose {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ k : Fin n, ε k = 1 ∨ ε k = -1) :
    signedPermMat σ ε * (signedPermMat σ ε)ᵀ = 1 := by
  ext i j
  change (∑ k : Fin n, signedPermMat σ ε i k * (signedPermMat σ ε)ᵀ k j) =
    (1 : Matrix (Fin n) (Fin n) ℤ) i j
  rw [Matrix.one_apply]
  have hsq : ∀ k : Fin n, ε k * ε k = 1 := fun k ↦ by
    rcases hε k with h | h <;> simp [h]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [signedPermMat, hsq]
    · intro k _ hk
      have hne : i ≠ σ k := fun h ↦ hk (by simpa using congrArg σ.symm h.symm)
      simp [signedPermMat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = σ k
    · have hjk : j ≠ σ k := fun h ↦ hij (hik.trans h.symm)
      simp [signedPermMat, hik, hjk]
    · simp [signedPermMat, hik]

lemma transpose_mul_signedPermMat {n : ℕ} (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ k : Fin n, ε k = 1 ∨ ε k = -1) :
    (signedPermMat σ ε)ᵀ * signedPermMat σ ε = 1 := by
  ext i j
  change (∑ k : Fin n, (signedPermMat σ ε)ᵀ i k * signedPermMat σ ε k j) =
    (1 : Matrix (Fin n) (Fin n) ℤ) i j
  rw [Matrix.one_apply]
  have hsq : ∀ k : Fin n, ε k * ε k = 1 := fun k ↦ by
    rcases hε k with h | h <;> simp [h]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (σ i)]
    · simp [signedPermMat, hsq]
    · intro k _ hk; simp [signedPermMat, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = σ i
    · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      dsimp [signedPermMat]
      simp only [hki, ↓reduceIte, hne, mul_zero]
    · dsimp [signedPermMat]
      simp only [hki, ↓reduceIte, zero_mul]

lemma gram_mul_signedPermMat {d n : ℕ} (B : Matrix (Fin d) (Fin n) ℤ)
    (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ k : Fin n, ε k = 1 ∨ ε k = -1) :
    (B * signedPermMat σ ε) * (B * signedPermMat σ ε)ᵀ = B * Bᵀ := by
  calc
    (B * signedPermMat σ ε) * (B * signedPermMat σ ε)ᵀ
      = B * (signedPermMat σ ε * (signedPermMat σ ε)ᵀ) * Bᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = B * Bᵀ := by rw [signedPermMat_mul_transpose σ ε hε, Matrix.mul_one]

lemma isSignedCoordPerm_subtorusFromGenerators_mul_signedPermMat
    {k n : ℕ} (u : Matrix (Fin k) (Fin n) ℤ)
    (σ : Fin n ≃ Fin n) (ε : Fin n → ℤ)
    (hε : ∀ i : Fin n, ε i = 1 ∨ ε i = -1) :
    IsSignedCoordPerm (subtorusFromGenerators u)
      (subtorusFromGenerators (u * signedPermMat σ ε)) := by
  refine ⟨σ, ε, hε, ?_⟩
  ext x
  constructor
  · rintro ⟨α, z, hx⟩
    refine ⟨α, fun j ↦ ε j * z (σ j), fun j ↦ ?_⟩
    dsimp [signedPermVec]
    rw [hx (σ j)]
    simp only [mul_signedPermMat_apply, Int.cast_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  · rintro ⟨α, z', hx⟩
    have hsq : ∀ j : Fin n, ε j * ε j = 1 := fun j ↦ by
      rcases hε j with h | h <;> simp [h]
    refine ⟨α, fun i ↦ ε (σ.symm i) * z' (σ.symm i), fun i ↦ ?_⟩
    have h1 := hx (σ.symm i)
    dsimp [signedPermVec] at h1
    rw [σ.apply_symm_apply] at h1
    have h2 := congrArg (fun t : ℝ ↦ (ε (σ.symm i) : ℝ) * t) h1
    have hε2 : ((ε (σ.symm i) : ℝ) * (ε (σ.symm i) : ℝ)) = 1 := by
      exact_mod_cast hsq (σ.symm i)
    have lhs_eq : (ε (σ.symm i) : ℝ) * ((ε (σ.symm i) : ℝ) * x i) = x i := by
      rw [← mul_assoc, hε2, one_mul]
    rw [lhs_eq] at h2
    rw [h2, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_signedPermMat_apply, σ.apply_symm_apply]
      push_cast
      calc
        (ε (σ.symm i) : ℝ) * (α r * ((u r i : ℝ) * (ε (σ.symm i) : ℝ)))
          = ((ε (σ.symm i) : ℝ) * (ε (σ.symm i) : ℝ)) * (α r * (u r i : ℝ)) := by ring
        _ = α r * (u r i : ℝ) := by rw [hε2, one_mul]
    · push_cast; ring

lemma subtorusFromGenerators_mul_left_le {k n : ℕ}
    (M : Matrix (Fin k) (Fin k) ℤ) (u : Matrix (Fin k) (Fin n) ℤ) :
    subtorusFromGenerators (M * u) ⊆ subtorusFromGenerators u := by
  rintro x ⟨α, z, hx⟩
  refine ⟨fun s ↦ ∑ r : Fin k, α r * (M r s : ℝ), z, fun i ↦ ?_⟩
  rw [hx i]
  congr 1
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

lemma subtorusFromGenerators_mul_left_unit {k n : ℕ}
    (M M_inv : Matrix (Fin k) (Fin k) ℤ)
    (hinv : M_inv * M = 1) (u : Matrix (Fin k) (Fin n) ℤ) :
    subtorusFromGenerators (M * u) = subtorusFromGenerators u := by
  apply Set.Subset.antisymm (subtorusFromGenerators_mul_left_le M u)
  have hu : u = M_inv * (M * u) := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  conv_lhs => rw [hu]
  exact subtorusFromGenerators_mul_left_le M_inv (M * u)

/-- Any right-invertible `2 × d` integer matrix with `d ≥ 3` has a nonzero integer vector in its
kernel. -/
lemma exists_nonzero_int_kernel_of_right_inv {d : ℕ} (hd : 3 ≤ d)
    {A : Matrix (Fin 2) (Fin d) ℤ} {R : Matrix (Fin d) (Fin 2) ℤ}
    (hAR : A * R = 1) :
    ∃ c : Fin d → ℤ, c ≠ 0 ∧ A *ᵥ c = 0 := by
  let P : Matrix (Fin d) (Fin d) ℤ := 1 - R * A
  have hAP : A * P = 0 := by
    dsimp [P]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAR, Matrix.one_mul, sub_self]
  have htr : Matrix.trace P ≠ 0 := by
    dsimp [P]
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_mul_comm, hAR, Matrix.trace_one]
    simp only [Fintype.card_fin]
    omega
  have hP_nz : ∃ i j : Fin d, P i j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0 : P = 0 := by ext i j; exact hall i j
    rw [hP0, Matrix.trace_zero] at htr
    exact htr rfl
  rcases hP_nz with ⟨i₀, j₀, hij⟩
  refine ⟨fun i ↦ P i j₀, ?_, ?_⟩
  · intro hc
    exact hij (congrFun hc i₀)
  · ext r
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin d) ℤ ↦ M r j₀) hAP
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1

/-! ### Section 4B: Gram/Adjugate Positivity, KZ `3 / 4` Bound, & Dual Nearest-Plane Covering -/

def matIntToReal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  M.map (Int.castRingHom ℝ)

def vecIntToReal {m : ℕ} (v : Fin m → ℤ) : Fin m → ℝ :=
  fun i ↦ (v i : ℝ)

lemma matIntToReal_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    matIntToReal M i j = (M i j : ℝ) := rfl

lemma matIntToReal_mul {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℤ) (N : Matrix (Fin m) (Fin n) ℤ) :
    matIntToReal (M * N) = matIntToReal M * matIntToReal N := by
  ext i k
  simp [matIntToReal, Matrix.mul_apply]

lemma matIntToReal_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    matIntToReal (Mᵀ) = (matIntToReal M)ᵀ := by
  ext i j; rfl

lemma matIntToReal_smul_one {m : ℕ} (d : ℤ) :
    matIntToReal (d • (1 : Matrix (Fin m) (Fin m) ℤ)) =
      (d : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rw [matIntToReal_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

lemma dotProduct_mulVec_eq {m n : ℕ} (x : Fin m → ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

lemma mul_eq_one_comm_int {k : ℕ} {M N : Matrix (Fin k) (Fin k) ℤ} (h : M * N = 1) :
    N * M = 1 := by
  have hdet : Matrix.det M * Matrix.det N = 1 := by
    have h1 := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_one] at h1
  have hsq : Matrix.det M * Matrix.det M = 1 := by
    have h1 : Matrix.det M = 1 ∨ Matrix.det M = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
    rcases h1 with h2 | h2 <;> simp [h2]
  let Minv : Matrix (Fin k) (Fin k) ℤ := Matrix.det M • Matrix.adjugate M
  have hMinvM : Minv * M = 1 := by
    dsimp [Minv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]
  have hN_eq : N = Minv := by
    calc
      N = (Minv * M) * N := by rw [hMinvM, Matrix.one_mul]
      _ = Minv * (M * N) := Matrix.mul_assoc _ _ _
      _ = Minv := by rw [h, Matrix.mul_one]
  rw [hN_eq]; exact hMinvM

lemma vecIntToReal_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    vecIntToReal (M *ᵥ v) = matIntToReal M *ᵥ vecIntToReal v := by
  ext i
  simp [vecIntToReal, matIntToReal, Matrix.mulVec, dotProduct]

lemma vecIntToReal_dot {m : ℕ} (u v : Fin m → ℤ) :
    vecIntToReal u ⬝ᵥ vecIntToReal v = ((u ⬝ᵥ v : ℤ) : ℝ) := by
  simp [vecIntToReal, dotProduct]

/-- Invariant package for a `d × 6` integer basis matrix `B` with full row rank `d`:
`G = B * Bᵀ`, `\det G = dG > 0`, `G * adj = adj * G = dG • 1`, and `adjᵀ = adj`. -/
structure ValidGram (d : ℕ) (B : Matrix (Fin d) (Fin 6) ℤ)
    (G adj : Matrix (Fin d) (Fin d) ℤ) (dG : ℤ) : Prop where
  hG : G = B * Bᵀ
  hdG_pos : 0 < dG
  hdetG : Matrix.det G = dG
  hGadj : G * adj = dG • (1 : Matrix (Fin d) (Fin d) ℤ)
  hadjG : adj * G = dG • (1 : Matrix (Fin d) (Fin d) ℤ)
  hadjSym : adjᵀ = adj

lemma ValidGram.hGSym {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG) :
    Gᵀ = G := by
  rw [hg.hG, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma ValidGram.gram_quad_eq_sum_sq {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG)
    (η : Fin d → ℝ) :
    η ⬝ᵥ (matIntToReal G *ᵥ η) = ∑ j : Fin 6, (((matIntToReal B)ᵀ *ᵥ η) j) ^ 2 := by
  rw [hg.hG, matIntToReal_mul, matIntToReal_transpose, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_eq]
  simp only [dotProduct, sq]

lemma ValidGram.gram_quad_nonneg {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG)
    (η : Fin d → ℝ) :
    0 ≤ η ⬝ᵥ (matIntToReal G *ᵥ η) := by
  rw [hg.gram_quad_eq_sum_sq]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

lemma ValidGram.eq_zero_of_gram_quad_eq_zero {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG)
    {η : Fin d → ℝ} (h0 : η ⬝ᵥ (matIntToReal G *ᵥ η) = 0) :
    η = 0 := by
  rw [hg.gram_quad_eq_sum_sq] at h0
  have hall : ∀ j : Fin 6, ((matIntToReal B)ᵀ *ᵥ η) j = 0 := by
    intro j
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (((matIntToReal B)ᵀ *ᵥ η) k))).mp
      h0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq0
  have hBT : (matIntToReal B)ᵀ *ᵥ η = 0 := funext hall
  have hGη : matIntToReal G *ᵥ η = 0 := by
    rw [hg.hG, matIntToReal_mul, matIntToReal_transpose, ← Matrix.mulVec_mulVec, hBT,
      Matrix.mulVec_zero]
  have hadjG_R : matIntToReal adj * matIntToReal G = (dG : ℝ) • 1 := by
    rw [← matIntToReal_mul, hg.hadjG, matIntToReal_smul_one]
  have hdGη : (dG : ℝ) • η = 0 := by
    calc
      (dG : ℝ) • η = ((dG : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ η := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (matIntToReal adj * matIntToReal G) *ᵥ η := by rw [hadjG_R]
      _ = matIntToReal adj *ᵥ (matIntToReal G *ᵥ η) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGη, Matrix.mulVec_zero]
  have hdG_nz : (dG : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg.hdG_pos)
  ext i
  exact (mul_eq_zero.mp (congrFun hdGη i)).resolve_left hdG_nz

lemma ValidGram.adj_quad_mul_dG {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG)
    (c : Fin d → ℝ) :
    (dG : ℝ) * (c ⬝ᵥ (matIntToReal adj *ᵥ c)) =
      (matIntToReal adj *ᵥ c) ⬝ᵥ (matIntToReal G *ᵥ (matIntToReal adj *ᵥ c)) := by
  have hGadj_R : matIntToReal G * matIntToReal adj = (dG : ℝ) • 1 := by
    rw [← matIntToReal_mul, hg.hGadj, matIntToReal_smul_one]
  calc
    (dG : ℝ) * (c ⬝ᵥ (matIntToReal adj *ᵥ c))
      = (dG : ℝ) * ((matIntToReal adj *ᵥ c) ⬝ᵥ c) := by rw [dotProduct_comm]
    _ = (matIntToReal adj *ᵥ c) ⬝ᵥ ((dG : ℝ) • c) := by rw [dotProduct_smul, smul_eq_mul]
    _ = (matIntToReal adj *ᵥ c) ⬝ᵥ (((dG : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ c) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = (matIntToReal adj *ᵥ c) ⬝ᵥ ((matIntToReal G * matIntToReal adj) *ᵥ c) := by rw [hGadj_R]
    _ = (matIntToReal adj *ᵥ c) ⬝ᵥ (matIntToReal G *ᵥ (matIntToReal adj *ᵥ c)) := by
          rw [Matrix.mulVec_mulVec]

lemma ValidGram.adj_quad_nonneg {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG)
    (c : Fin d → ℝ) :
    0 ≤ c ⬝ᵥ (matIntToReal adj *ᵥ c) := by
  have hdG_pos : (0 : ℝ) < (dG : ℝ) := by exact_mod_cast hg.hdG_pos
  have h1 : 0 ≤ (dG : ℝ) * (c ⬝ᵥ (matIntToReal adj *ᵥ c)) := by
    rw [hg.adj_quad_mul_dG]
    exact hg.gram_quad_nonneg _
  exact nonneg_of_mul_nonneg_right h1 hdG_pos

lemma ValidGram.adj_quad_pos_of_ne_zero {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG)
    {c : Fin d → ℝ} (hc : c ≠ 0) :
    0 < c ⬝ᵥ (matIntToReal adj *ᵥ c) := by
  have hle := hg.adj_quad_nonneg c
  refine lt_of_le_of_ne hle (fun h0 ↦ hc ?_)
  have h1 : (matIntToReal adj *ᵥ c) ⬝ᵥ (matIntToReal G *ᵥ (matIntToReal adj *ᵥ c)) = 0 := by
    rw [← hg.adj_quad_mul_dG, ← h0, mul_zero]
  have hadjc : matIntToReal adj *ᵥ c = 0 := hg.eq_zero_of_gram_quad_eq_zero h1
  have hGadj_R : matIntToReal G * matIntToReal adj = (dG : ℝ) • 1 := by
    rw [← matIntToReal_mul, hg.hGadj, matIntToReal_smul_one]
  have hdGc : (dG : ℝ) • c = 0 := by
    calc
      (dG : ℝ) • c = ((dG : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ c := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (matIntToReal G * matIntToReal adj) *ᵥ c := by rw [hGadj_R]
      _ = matIntToReal G *ᵥ (matIntToReal adj *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hadjc, Matrix.mulVec_zero]
  have hdG_nz : (dG : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg.hdG_pos)
  ext i
  exact (mul_eq_zero.mp (congrFun hdGc i)).resolve_left hdG_nz

lemma ValidGram.adj_quad_int_pos_of_ne_zero {d : ℕ} {B : Matrix (Fin d) (Fin 6) ℤ}
    {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ} (hg : ValidGram d B G adj dG)
    {c : Fin d → ℤ} (hc : c ≠ 0) :
    0 < c ⬝ᵥ (adj *ᵥ c) := by
  have hcR : vecIntToReal c ≠ 0 := by
    intro h0
    apply hc
    ext i
    have hi : (c i : ℝ) = 0 := congrFun h0 i
    exact_mod_cast hi
  have hposR := hg.adj_quad_pos_of_ne_zero hcR
  rw [← vecIntToReal_mulVec, vecIntToReal_dot] at hposR
  exact_mod_cast hposR

/-- Existence and automatic `ℤ`-primitivity of a `G⁻¹`-shortest nonzero integer kernel vector. -/
lemma ValidGram.exists_shortest_primitive_kernel {d : ℕ} (hd : 3 ≤ d)
    {B : Matrix (Fin d) (Fin 6) ℤ} {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ}
    (hg : ValidGram d B G adj dG)
    {A : Matrix (Fin 2) (Fin d) ℤ} {R : Matrix (Fin d) (Fin 2) ℤ}
    (hAR : A * R = 1) :
    ∃ (c₁ : Fin d → ℤ) (q₁ : ℕ),
      1 ≤ q₁ ∧
      IsPrimitiveIntVec c₁ ∧
      A *ᵥ c₁ = 0 ∧
      c₁ ⬝ᵥ (adj *ᵥ c₁) = (q₁ : ℤ) ∧
      (∀ c : Fin d → ℤ, c ≠ 0 → A *ᵥ c = 0 → (q₁ : ℤ) ≤ c ⬝ᵥ (adj *ᵥ c)) := by
  classical
  have hex0 : ∃ n : ℕ, ∃ c : Fin d → ℤ, c ≠ 0 ∧ A *ᵥ c = 0 ∧ c ⬝ᵥ (adj *ᵥ c) = (n : ℤ) := by
    rcases exists_nonzero_int_kernel_of_right_inv hd hAR with ⟨c₀, hc₀_nz, hAc₀⟩
    have hq₀ := hg.adj_quad_int_pos_of_ne_zero hc₀_nz
    refine ⟨(c₀ ⬝ᵥ (adj *ᵥ c₀)).toNat, c₀, hc₀_nz, hAc₀, ?_⟩
    omega
  let q₁ : ℕ := Nat.find hex0
  rcases Nat.find_spec hex0 with ⟨c₁, hc₁_nz, hAc₁, hq₁_eq⟩
  have hq₁_pos_int : 0 < (q₁ : ℤ) := by
    rw [← hq₁_eq]
    exact hg.adj_quad_int_pos_of_ne_zero hc₁_nz
  have hq₁_ge : 1 ≤ q₁ := by omega
  have hmin : ∀ c : Fin d → ℤ, c ≠ 0 → A *ᵥ c = 0 → (q₁ : ℤ) ≤ c ⬝ᵥ (adj *ᵥ c) := by
    intro c hc hAc
    have hpos := hg.adj_quad_int_pos_of_ne_zero hc
    let n : ℕ := (c ⬝ᵥ (adj *ᵥ c)).toNat
    have hn_eq : c ⬝ᵥ (adj *ᵥ c) = (n : ℤ) := by omega
    have hle_nat : q₁ ≤ n := Nat.find_min' hex0 ⟨c, hc, hAc, hn_eq⟩
    omega
  have hprim : IsPrimitiveIntVec c₁ := by
    let g : ℕ := Finset.univ.gcd fun i : Fin d ↦ (c₁ i).natAbs
    suffices hg1 : g = 1 from isPrimitiveIntVec_of_finset_gcd_eq_one hg1
    have hg_ne0 : g ≠ 0 := by
      intro hg0
      apply hc₁_nz
      ext i
      have hdvd : g ∣ (c₁ i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
      exact hdvd
    have hg_int_dvd : ∀ i : Fin d, (g : ℤ) ∣ c₁ i := fun i ↦
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    let c₀ : Fin d → ℤ := fun i ↦ c₁ i / (g : ℤ)
    have hc₁_mul : ∀ i : Fin d, c₁ i = (g : ℤ) * c₀ i := fun i ↦
      (Int.mul_ediv_cancel' (hg_int_dvd i)).symm
    have hc₀_nz : c₀ ≠ 0 := by
      intro h0
      apply hc₁_nz
      ext i
      have hi0 : c₀ i = 0 := congrFun h0 i
      change c₁ i = 0
      rw [hc₁_mul i, hi0, mul_zero]
    have hAc₀ : A *ᵥ c₀ = 0 := by
      ext r
      have h1 := congrFun hAc₁ r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
      have h2 : (g : ℤ) * (∑ i : Fin d, A r i * c₀ i) = 0 := by
        calc
          (g : ℤ) * (∑ i : Fin d, A r i * c₀ i)
            = ∑ i : Fin d, A r i * ((g : ℤ) * c₀ i) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : Fin d, A r i * c₁ i := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [← hc₁_mul i]
          _ = 0 := h1
      exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hg_ne0)
    have hq₀_le : (q₁ : ℤ) ≤ c₀ ⬝ᵥ (adj *ᵥ c₀) := hmin c₀ hc₀_nz hAc₀
    have hc₁_smul : c₁ = (g : ℤ) • c₀ := funext hc₁_mul
    have hq_rel : (q₁ : ℤ) = (g : ℤ) * (g : ℤ) * (c₀ ⬝ᵥ (adj *ᵥ c₀)) := by
      rw [← hq₁_eq, hc₁_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    have hq₀_pos : 0 < c₀ ⬝ᵥ (adj *ᵥ c₀) := lt_of_lt_of_le hq₁_pos_int hq₀_le
    have hg_sq_le : (g : ℤ) * (g : ℤ) ≤ 1 := by nlinarith
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero hg_ne0
    nlinarith
  exact ⟨c₁, q₁, hq₁_ge, hprim, hAc₁, hq₁_eq, hmin⟩

/-- **Korkine–Zolotarev `3 / 4` Successive-Minimum Ratio Bound**:
if `c₁` is a `G⁻¹`-shortest nonzero vector in `\ker_{\mathbb{Z}}(A)` with
`q₁ = c₁ ⬝ᵥ (adj *ᵥ c₁)` and `(U', V', s₀)` is a unimodular split of `c₁`, then for the projected
Gram pair `(G' = U' * G * U'ᵀ, adj')` with `\det G' = q₁`, every nonzero vector
`c' ∈ \ker_{\mathbb{Z}}(A * V')` satisfies `(c' ⬝ᵥ (adj' *ᵥ c')) / q₁ ≥ (3 / 4) * (q₁ / dG)`,
i.e., `3 * q₁ * q₁ ≤ 4 * dG * (c' ⬝ᵥ (adj' *ᵥ c'))`. -/
theorem ValidGram.kz_three_quarters_bound {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin 6) ℤ}
    {G adj : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {dG : ℤ}
    (hg : ValidGram (m + 1) B G adj dG)
    {A : Matrix (Fin 2) (Fin (m + 1)) ℤ}
    {c₁ : Fin (m + 1) → ℤ} {q₁ : ℤ}
    (hq₁_pos : 0 < q₁)
    (hAc₁ : A *ᵥ c₁ = 0)
    (hq₁_eq : c₁ ⬝ᵥ (adj *ᵥ c₁) = q₁)
    (hmin : ∀ c : Fin (m + 1) → ℤ, c ≠ 0 → A *ᵥ c = 0 → q₁ ≤ c ⬝ᵥ (adj *ᵥ c))
    {U' : Matrix (Fin m) (Fin (m + 1)) ℤ}
    {V' : Matrix (Fin (m + 1)) (Fin m) ℤ}
    {s₀ : Fin (m + 1) → ℤ}
    (hU'c₁ : U' *ᵥ c₁ = 0)
    (hU'V' : U' * V' = 1)
    (hV'U' : V' * U' + Matrix.of (fun i j ↦ c₁ i * s₀ j) = 1)
    {G' adj' : Matrix (Fin m) (Fin m) ℤ}
    (hG'_def : G' = U' * G * U'ᵀ)
    (hadj'G' : adj' * G' = q₁ • (1 : Matrix (Fin m) (Fin m) ℤ))
    {c' : Fin m → ℤ} (hc'_nz : c' ≠ 0) (hAVc' : (A * V') *ᵥ c' = 0) :
    3 * q₁ * q₁ ≤ 4 * dG * (c' ⬝ᵥ (adj' *ᵥ c')) := by
  let v : Fin (m + 1) → ℤ := V' *ᵥ c'
  have hU'v : U' *ᵥ v = c' := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, hU'V', Matrix.one_mulVec]
  let c₁R : Fin (m + 1) → ℝ := vecIntToReal c₁
  let vR : Fin (m + 1) → ℝ := vecIntToReal v
  let c'R : Fin m → ℝ := vecIntToReal c'
  let adjR := matIntToReal adj
  let GR := matIntToReal G
  let U'R := matIntToReal U'
  let V'R := matIntToReal V'
  let G'R := matIntToReal G'
  let adj'R := matIntToReal adj'
  have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hq₁R_nz : (q₁ : ℝ) ≠ 0 := ne_of_gt hq₁R_pos
  have hq₁R_eq : c₁R ⬝ᵥ (adjR *ᵥ c₁R) = (q₁ : ℝ) := by
    dsimp [c₁R, adjR]
    rw [← vecIntToReal_mulVec, vecIntToReal_dot, hq₁_eq]
  have hadjR_sym : ∀ x y : Fin (m + 1) → ℝ, x ⬝ᵥ (adjR *ᵥ y) = y ⬝ᵥ (adjR *ᵥ x) := by
    intro x y
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      ← matIntToReal_transpose, hg.hadjSym]
  let α : ℝ := (c₁R ⬝ᵥ (adjR *ᵥ vR)) / (q₁ : ℝ)
  let w : Fin (m + 1) → ℝ := vR - α • c₁R
  have hU'w : U'R *ᵥ w = c'R := by
    dsimp [w, U'R, vR, c₁R, c'R]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← vecIntToReal_mulVec, ← vecIntToReal_mulVec,
      hU'v, hU'c₁]
    ext i; simp [vecIntToReal]
  have hcw : c₁R ⬝ᵥ (adjR *ᵥ w) = 0 := by
    dsimp [w, α]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hq₁R_eq, div_mul_cancel₀ _ hq₁R_nz, sub_self]
  -- Transpose split on `z = adjR *ᵥ w` (`c₁R ⬝ᵥ z = 0` ⇒ `z = U'Rᵀ *ᵥ (V'Rᵀ *ᵥ z)`):
  let z : Fin (m + 1) → ℝ := adjR *ᵥ w
  let y : Fin m → ℝ := V'Rᵀ *ᵥ z
  have hz_eq : z = U'Rᵀ *ᵥ y := by
    ext i
    have h1 := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ ↦ Mᵀ) hV'U'
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one] at h1
    have h2 := congrFun (congrArg (fun M ↦ matIntToReal M *ᵥ z) h1) i
    rw [show matIntToReal (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) = 1 by
      ext a b; by_cases h : a = b <;> simp [matIntToReal, Matrix.one_apply, h]] at h2
    rw [Matrix.one_mulVec] at h2
    have hadd : matIntToReal (U'ᵀ * V'ᵀ + (Matrix.of fun a b ↦ c₁ a * s₀ b)ᵀ) =
        U'Rᵀ * V'Rᵀ + Matrix.of (fun a b ↦ (s₀ a : ℝ) * (c₁ b : ℝ)) := by
      ext a b
      simp [matIntToReal, U'R, V'R, Matrix.mul_apply, Matrix.transpose_apply]
      ring
    rw [hadd, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h2
    have hzero : (Matrix.of (fun a b ↦ (s₀ a : ℝ) * (c₁ b : ℝ)) *ᵥ z) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      calc
        ∑ j : Fin (m + 1), (s₀ i : ℝ) * (c₁ j : ℝ) * z j
          = (s₀ i : ℝ) * (c₁R ⬝ᵥ z) := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by dsimp [c₁R, vecIntToReal]; ring
        _ = 0 := by dsimp [z]; rw [hcw, mul_zero]
    dsimp [y]
    rw [Pi.add_apply, hzero, add_zero] at h2
    exact h2.symm
  have hG'y : G'R *ᵥ y = (dG : ℝ) • c'R := by
    have hG'R : G'R = U'R * GR * U'Rᵀ := by
      dsimp [G'R, U'R, GR]
      rw [hG'_def, matIntToReal_mul, matIntToReal_mul, matIntToReal_transpose]
    have hGRz : GR *ᵥ z = (dG : ℝ) • w := by
      change GR *ᵥ (adjR *ᵥ w) = (dG : ℝ) • w
      rw [Matrix.mulVec_mulVec]
      have hGadj_R : GR * adjR = (dG : ℝ) • 1 := by
        dsimp [GR, adjR]; rw [← matIntToReal_mul, hg.hGadj, matIntToReal_smul_one]
      rw [hGadj_R, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hG'R, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hz_eq, hGRz,
      Matrix.mulVec_smul, hU'w]
  have hq₁y : (q₁ : ℝ) • y = (dG : ℝ) • (adj'R *ᵥ c'R) := by
    have hadj'G'R : adj'R * G'R = (q₁ : ℝ) • 1 := by
      dsimp [adj'R, G'R]; rw [← matIntToReal_mul, hadj'G', matIntToReal_smul_one]
    calc
      (q₁ : ℝ) • y = ((q₁ : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ y := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (adj'R * G'R) *ᵥ y := by rw [hadj'G'R]
      _ = adj'R *ᵥ (G'R *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (dG : ℝ) • (adj'R *ᵥ c'R) := by rw [hG'y, Matrix.mulVec_smul]
  have hschur : (q₁ : ℝ) * (w ⬝ᵥ (adjR *ᵥ w)) = (dG : ℝ) * (c'R ⬝ᵥ (adj'R *ᵥ c'R)) := by
    change (q₁ : ℝ) * (w ⬝ᵥ z) = _
    calc
      (q₁ : ℝ) * (w ⬝ᵥ z)
        = (q₁ : ℝ) * (w ⬝ᵥ (U'Rᵀ *ᵥ y)) := by rw [hz_eq]
      _ = (q₁ : ℝ) * ((U'R *ᵥ w) ⬝ᵥ y) := by
            rw [dotProduct_mulVec_eq, Matrix.transpose_transpose]
      _ = c'R ⬝ᵥ ((q₁ : ℝ) • y) := by rw [hU'w, dotProduct_smul, smul_eq_mul]
      _ = (dG : ℝ) * (c'R ⬝ᵥ (adj'R *ᵥ c'R)) := by
            rw [hq₁y, dotProduct_smul, smul_eq_mul]
  -- Pick integer `k` closest to `α` (`|α - k| ≤ 1 / 2`):
  rcases exists_abs_sub_int_eq_distInt α with ⟨k, hk_abs⟩
  have hk_half : |α - (k : ℝ)| ≤ 1 / 2 := by rw [hk_abs]; exact distInt_le_half α
  have hk_sq : (α - (k : ℝ)) ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_nonneg (α - (k : ℝ)), sq_abs (α - (k : ℝ)), hk_half]
  let vk : Fin (m + 1) → ℤ := v - k • c₁
  have hvk_nz : vk ≠ 0 := by
    intro h0
    apply hc'_nz
    have h1 : U' *ᵥ vk = 0 := by rw [h0, Matrix.mulVec_zero]
    dsimp [vk] at h1
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hU'v, hU'c₁, smul_zero, sub_zero] at h1
    exact h1
  have hAvk : A *ᵥ vk = 0 := by
    dsimp [vk, v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAVc', hAc₁, smul_zero,
      sub_zero]
  have hvk_min : (q₁ : ℝ) ≤ vecIntToReal vk ⬝ᵥ (adjR *ᵥ vecIntToReal vk) := by
    rw [← vecIntToReal_mulVec, vecIntToReal_dot]
    exact_mod_cast hmin vk hvk_nz hAvk
  have hvk_decomp : vecIntToReal vk = w + (α - (k : ℝ)) • c₁R := by
    ext i
    dsimp [vk, w, vR, c₁R, vecIntToReal]
    push_cast
    ring
  have hvk_quad :
      vecIntToReal vk ⬝ᵥ (adjR *ᵥ vecIntToReal vk) =
        w ⬝ᵥ (adjR *ᵥ w) + (α - (k : ℝ)) ^ 2 * (q₁ : ℝ) := by
    rw [hvk_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      hadjR_sym w c₁R, hcw, hq₁R_eq]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    ring
  have hmainR : 3 * (q₁ : ℝ) * (q₁ : ℝ) ≤ 4 * (dG : ℝ) * ((c' ⬝ᵥ (adj' *ᵥ c') : ℤ) : ℝ) := by
    have hc'R_eq : c'R ⬝ᵥ (adj'R *ᵥ c'R) = ((c' ⬝ᵥ (adj' *ᵥ c') : ℤ) : ℝ) := by
      dsimp [c'R, adj'R]; rw [← vecIntToReal_mulVec, vecIntToReal_dot]
    rw [← hc'R_eq]
    have hmul : (q₁ : ℝ) * (q₁ : ℝ) ≤
        (dG : ℝ) * (c'R ⬝ᵥ (adj'R *ᵥ c'R)) + (α - (k : ℝ)) ^ 2 * ((q₁ : ℝ) * (q₁ : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (hvk_min.trans_eq hvk_quad) (le_of_lt hq₁R_pos)
      linarith [hschur]
    have hsq_q : (α - (k : ℝ)) ^ 2 * ((q₁ : ℝ) * (q₁ : ℝ)) ≤ (1 / 4) * ((q₁ : ℝ) * (q₁ : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_sq (mul_nonneg (le_of_lt hq₁R_pos) (le_of_lt hq₁R_pos))
    linarith
  exact_mod_cast hmainR

lemma ValidGram.project {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin 6) ℤ}
    {G adj : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {dG : ℤ}
    (hg : ValidGram (m + 1) B G adj dG)
    {c₁ : Fin (m + 1) → ℤ} {q₁ : ℤ}
    (hq₁_pos : 0 < q₁) (hq₁_eq : c₁ ⬝ᵥ (adj *ᵥ c₁) = q₁)
    {U' : Matrix (Fin m) (Fin (m + 1)) ℤ}
    {V' : Matrix (Fin (m + 1)) (Fin m) ℤ}
    {s₀ : Fin (m + 1) → ℤ}
    (hU'c₁ : U' *ᵥ c₁ = 0) (hs₀c₁ : s₀ ⬝ᵥ c₁ = 1)
    (hU'V' : U' * V' = 1)
    (hV'U' : V' * U' + Matrix.of (fun i j ↦ c₁ i * s₀ j) = 1) :
    ValidGram m (U' * B) (U' * G * U'ᵀ) (Matrix.adjugate (U' * G * U'ᵀ)) q₁ := by
  have hdet' : Matrix.det (U' * G * U'ᵀ) = q₁ := by
    rw [det_unimodular_split_gram hU'c₁ hs₀c₁ hU'V' hV'U' (ne_of_gt hg.hdG_pos) hg.hdetG hg.hGadj,
      hq₁_eq]
  have hG'Sym : (U' * G * U'ᵀ)ᵀ = U' * G * U'ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hg.hGSym,
      Matrix.mul_assoc]
  refine ⟨?_, hq₁_pos, hdet', ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hg.hG]; simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_adjugate, hdet']
  · rw [Matrix.adjugate_mul, hdet']
  · let G' : Matrix (Fin m) (Fin m) ℤ := U' * G * U'ᵀ
    have hmul1 : G' * (Matrix.adjugate G')ᵀ = q₁ • 1 := by
      calc
        G' * (Matrix.adjugate G')ᵀ = (Matrix.adjugate G' * G'ᵀ)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (Matrix.adjugate G' * G')ᵀ := by rw [hG'Sym]
        _ = (q₁ • (1 : Matrix (Fin m) (Fin m) ℤ))ᵀ := by rw [Matrix.adjugate_mul, hdet']
        _ = q₁ • 1 := by rw [Matrix.transpose_smul, Matrix.transpose_one]
    have hmul2 : q₁ • (Matrix.adjugate G')ᵀ = q₁ • Matrix.adjugate G' := by
      calc
        q₁ • (Matrix.adjugate G')ᵀ
          = (q₁ • (1 : Matrix (Fin m) (Fin m) ℤ)) * (Matrix.adjugate G')ᵀ := by
              rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (Matrix.adjugate G' * G') * (Matrix.adjugate G')ᵀ := by
              rw [Matrix.adjugate_mul, hdet']
        _ = Matrix.adjugate G' * (G' * (Matrix.adjugate G')ᵀ) := Matrix.mul_assoc _ _ _
        _ = q₁ • Matrix.adjugate G' := by rw [hmul1, Matrix.mul_smul, Matrix.mul_one]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ ↦ M i j) hmul2
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ (ne_of_gt hq₁_pos) hij

lemma right_inv_project {m : ℕ}
    {A : Matrix (Fin 2) (Fin (m + 1)) ℤ} {R : Matrix (Fin (m + 1)) (Fin 2) ℤ}
    (hAR : A * R = 1)
    {c₁ : Fin (m + 1) → ℤ} (hAc₁ : A *ᵥ c₁ = 0)
    {U' : Matrix (Fin m) (Fin (m + 1)) ℤ}
    {V' : Matrix (Fin (m + 1)) (Fin m) ℤ}
    {s₀ : Fin (m + 1) → ℤ}
    (hV'U' : V' * U' + Matrix.of (fun i j ↦ c₁ i * s₀ j) = 1) :
    (A * V') * (U' * R) = 1 := by
  have hVU : V' * U' = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
      Matrix.of (fun i j ↦ c₁ i * s₀ j) := eq_sub_of_add_eq hV'U'
  have hAcs : A * Matrix.of (fun i j ↦ c₁ i * s₀ j) = 0 := by
    ext r j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    calc
      ∑ i : Fin (m + 1), A r i * (c₁ i * s₀ j)
        = (∑ i : Fin (m + 1), A r i * c₁ i) * s₀ j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (A *ᵥ c₁) r * s₀ j := rfl
      _ = 0 := by rw [hAc₁]; simp
  calc
    (A * V') * (U' * R) = A * (V' * U') * R := by simp only [Matrix.mul_assoc]
    _ = A * ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
          Matrix.of (fun i j ↦ c₁ i * s₀ j)) * R := by rw [hVU]
    _ = (A * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
          A * Matrix.of (fun i j ↦ c₁ i * s₀ j)) * R := by rw [Matrix.mul_sub]
    _ = A * R := by rw [Matrix.mul_one, hAcs, sub_zero]
    _ = 1 := hAR

/-- **Unified Dual Nearest-Plane Step (`m + 1 → m`)**:
given `θ ∈ ℝ^{m+1}` and a unimodular split `(U', V', s₀)` of `c₁ ∈ \ker_{\mathbb{Z}}(A)` with
`q₁ = c₁ ⬝ᵥ (adj *ᵥ c₁) > 0`, any approximation of the projected target `θ' ∈ ℝ^m` wrt
`G' = U' * G * U'ᵀ` with squared `G'`-error `≤ E'` lifts to `(φ, z)` with
`|c₁ ⬝ᵥ η| = distInt (c₁ ⬝ᵥ θ)` and `η ⬝ᵥ (G *ᵥ η) ≤ (distInt (c₁ ⬝ᵥ θ))^2 * (dG / q₁) + E'`. -/
lemma ValidGram.dual_nearest_plane_step {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin 6) ℤ}
    {G adj : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {dG : ℤ}
    (hg : ValidGram (m + 1) B G adj dG)
    {A : Matrix (Fin 2) (Fin (m + 1)) ℤ}
    {c₁ : Fin (m + 1) → ℤ} {q₁ : ℤ}
    (hq₁_pos : 0 < q₁) (hAc₁ : A *ᵥ c₁ = 0) (hq₁_eq : c₁ ⬝ᵥ (adj *ᵥ c₁) = q₁)
    {U' : Matrix (Fin m) (Fin (m + 1)) ℤ}
    {V' : Matrix (Fin (m + 1)) (Fin m) ℤ}
    {s₀ : Fin (m + 1) → ℤ}
    (hU'c₁ : U' *ᵥ c₁ = 0) (hs₀c₁ : s₀ ⬝ᵥ c₁ = 1)
    (hV'U' : V' * U' + Matrix.of (fun i j ↦ c₁ i * s₀ j) = 1)
    (θ : Fin (m + 1) → ℝ) {E' : ℝ}
    (hsub : ∀ θ' : Fin m → ℝ,
      ∃ (φ : Fin 2 → ℝ) (z' : Fin m → ℤ),
        let η' := θ' - (matIntToReal (A * V'))ᵀ *ᵥ φ - vecIntToReal z'
        η' ⬝ᵥ (matIntToReal (U' * G * U'ᵀ) *ᵥ η') ≤ E') :
    ∃ (φ : Fin 2 → ℝ) (z : Fin (m + 1) → ℤ),
      let η := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
      |vecIntToReal c₁ ⬝ᵥ η| = distInt (vecIntToReal c₁ ⬝ᵥ θ) ∧
      η ⬝ᵥ (matIntToReal G *ᵥ η) ≤
        (distInt (vecIntToReal c₁ ⬝ᵥ θ)) ^ 2 * ((dG : ℝ) / (q₁ : ℝ)) + E' := by
  let c₁R := vecIntToReal c₁
  let s₀R := vecIntToReal s₀
  let GR := matIntToReal G
  let adjR := matIntToReal adj
  let U'R := matIntToReal U'
  let V'R := matIntToReal V'
  let AR := matIntToReal A
  have hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hq₁R_nz : (q₁ : ℝ) ≠ 0 := ne_of_gt hq₁R_pos
  have hq₁R_eq : c₁R ⬝ᵥ (adjR *ᵥ c₁R) = (q₁ : ℝ) := by
    dsimp [c₁R, adjR]; rw [← vecIntToReal_mulVec, vecIntToReal_dot, hq₁_eq]
  have hcs₀ : c₁R ⬝ᵥ s₀R = 1 := by
    dsimp [c₁R, s₀R]; rw [dotProduct_comm, vecIntToReal_dot, hs₀c₁]; norm_num
  rcases exists_abs_sub_int_eq_distInt (c₁R ⬝ᵥ θ) with ⟨k, hk_abs⟩
  let θ₁ : Fin (m + 1) → ℝ := θ - (k : ℝ) • s₀R
  have hcθ₁ : c₁R ⬝ᵥ θ₁ = c₁R ⬝ᵥ θ - (k : ℝ) := by
    dsimp [θ₁]; rw [dotProduct_sub, dotProduct_smul, hcs₀, smul_eq_mul, mul_one]
  let β : ℝ := (c₁R ⬝ᵥ θ₁) / (q₁ : ℝ)
  let η_par : Fin (m + 1) → ℝ := β • (adjR *ᵥ c₁R)
  have hcη_par : c₁R ⬝ᵥ η_par = c₁R ⬝ᵥ θ₁ := by
    dsimp [η_par, β]; rw [dotProduct_smul, smul_eq_mul, hq₁R_eq, div_mul_cancel₀ _ hq₁R_nz]
  have hGη_par : GR *ᵥ η_par = (β * (dG : ℝ)) • c₁R := by
    change GR *ᵥ (β • (adjR *ᵥ c₁R)) = (β * (dG : ℝ)) • c₁R
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hGadj_R : GR * adjR = (dG : ℝ) • 1 := by
      dsimp [GR, adjR]; rw [← matIntToReal_mul, hg.hGadj, matIntToReal_smul_one]
    rw [hGadj_R, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hpar_quad : η_par ⬝ᵥ (GR *ᵥ η_par) =
      (distInt (c₁R ⬝ᵥ θ)) ^ 2 * ((dG : ℝ) / (q₁ : ℝ)) := by
    rw [hGη_par, dotProduct_smul, smul_eq_mul, dotProduct_comm, hcη_par]
    have hsq : (c₁R ⬝ᵥ θ₁) ^ 2 = (distInt (c₁R ⬝ᵥ θ)) ^ 2 := by
      rw [← hk_abs, hcθ₁, sq_abs]
    dsimp [β]
    calc
      (c₁R ⬝ᵥ θ₁) / (q₁ : ℝ) * (dG : ℝ) * (c₁R ⬝ᵥ θ₁)
        = (c₁R ⬝ᵥ θ₁) ^ 2 * ((dG : ℝ) / (q₁ : ℝ)) := by ring
      _ = (distInt (c₁R ⬝ᵥ θ)) ^ 2 * ((dG : ℝ) / (q₁ : ℝ)) := by rw [hsq]
  let θ_perp : Fin (m + 1) → ℝ := θ₁ - η_par
  have hcθ_perp : c₁R ⬝ᵥ θ_perp = 0 := by
    dsimp [θ_perp]; rw [dotProduct_sub, hcη_par, sub_self]
  let θ' : Fin m → ℝ := V'Rᵀ *ᵥ θ_perp
  have hθ_perp_eq : θ_perp = U'Rᵀ *ᵥ θ' := by
    ext i
    have h1 := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ ↦ Mᵀ) hV'U'
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one] at h1
    have h2 := congrFun (congrArg (fun M ↦ matIntToReal M *ᵥ θ_perp) h1) i
    rw [show matIntToReal (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) = 1 by
      ext a b; by_cases h : a = b <;> simp [matIntToReal, Matrix.one_apply, h]] at h2
    rw [Matrix.one_mulVec] at h2
    have hadd : matIntToReal (U'ᵀ * V'ᵀ + (Matrix.of fun a b ↦ c₁ a * s₀ b)ᵀ) =
        U'Rᵀ * V'Rᵀ + Matrix.of (fun a b ↦ (s₀ a : ℝ) * (c₁ b : ℝ)) := by
      ext a b
      simp [matIntToReal, U'R, V'R, Matrix.mul_apply, Matrix.transpose_apply]
      ring
    rw [hadd, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h2
    have hzero : (Matrix.of (fun a b ↦ (s₀ a : ℝ) * (c₁ b : ℝ)) *ᵥ θ_perp) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      calc
        ∑ j : Fin (m + 1), (s₀ i : ℝ) * (c₁ j : ℝ) * θ_perp j
          = (s₀ i : ℝ) * (c₁R ⬝ᵥ θ_perp) := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by dsimp [c₁R, vecIntToReal]; ring
        _ = 0 := by rw [hcθ_perp, mul_zero]
    dsimp [θ']
    rw [Pi.add_apply, hzero, add_zero] at h2
    exact h2.symm
  rcases hsub θ' with ⟨φ, z', hη'_le⟩
  let η' : Fin m → ℝ := θ' - (matIntToReal (A * V'))ᵀ *ᵥ φ - vecIntToReal z'
  let z : Fin (m + 1) → ℤ := k • s₀ + U'ᵀ *ᵥ z'
  refine ⟨φ, z, ?_, ?_⟩
  -- Express `η := θ - ARᵀ *ᵥ φ - vecIntToReal z` as `η_par + U'Rᵀ *ᵥ η'`:
  all_goals
    have hU'AV : U'Rᵀ * (matIntToReal (A * V'))ᵀ = ARᵀ := by
      have hInt : U'ᵀ * (A * V')ᵀ = Aᵀ := by
        have hVU : U'ᵀ * V'ᵀ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
            Matrix.of (fun a b ↦ s₀ a * c₁ b) := by
          have h1 := congrArg Matrix.transpose hV'U'
          rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one] at h1
          have htr : (Matrix.of fun a b ↦ c₁ a * s₀ b)ᵀ = Matrix.of (fun a b ↦ s₀ a * c₁ b) := by
            ext a b; simp [Matrix.transpose_apply, mul_comm]
          rw [htr] at h1
          exact eq_sub_of_add_eq h1
        have hscA : Matrix.of (fun a b ↦ s₀ a * c₁ b) * Aᵀ = 0 := by
          ext i r
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply]
          calc
            ∑ j : Fin (m + 1), s₀ i * c₁ j * A r j
              = s₀ i * (∑ j : Fin (m + 1), A r j * c₁ j) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = s₀ i * (A *ᵥ c₁) r := rfl
            _ = 0 := by rw [hAc₁]; simp
        calc
          U'ᵀ * (A * V')ᵀ = (U'ᵀ * V'ᵀ) * Aᵀ := by
                rw [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) -
                Matrix.of (fun a b ↦ s₀ a * c₁ b)) * Aᵀ := by rw [hVU]
          _ = Aᵀ := by rw [Matrix.sub_mul, Matrix.one_mul, hscA, sub_zero]
      dsimp [U'R, AR]
      rw [← matIntToReal_transpose, ← matIntToReal_transpose, ← matIntToReal_mul, hInt,
        matIntToReal_transpose]
    have hη_eq : θ - ARᵀ *ᵥ φ - vecIntToReal z = η_par + U'Rᵀ *ᵥ η' := by
      have hzR : vecIntToReal z = (k : ℝ) • s₀R + U'Rᵀ *ᵥ vecIntToReal z' := by
        ext i
        change ((k * s₀ i + (U'ᵀ *ᵥ z') i : ℤ) : ℝ) =
          (k : ℝ) * (s₀ i : ℝ) + (U'Rᵀ *ᵥ vecIntToReal z') i
        rw [Int.cast_add, Int.cast_mul]
        congr 1
        simp [U'R, vecIntToReal, Matrix.mulVec, dotProduct, matIntToReal]
      have hU'η' : U'Rᵀ *ᵥ η' = θ_perp - ARᵀ *ᵥ φ - U'Rᵀ *ᵥ vecIntToReal z' := by
        dsimp [η']
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← hθ_perp_eq, Matrix.mulVec_mulVec, hU'AV]
      rw [hzR, hU'η']
      ext i
      dsimp [θ_perp, θ₁]
      ring
    have hcU'η' : c₁R ⬝ᵥ (U'Rᵀ *ᵥ η') = 0 := by
      rw [dotProduct_mulVec_eq, Matrix.transpose_transpose]
      have hU'cR : U'R *ᵥ c₁R = 0 := by
        dsimp [U'R, c₁R]; rw [← vecIntToReal_mulVec, hU'c₁]; ext i; simp [vecIntToReal]
      rw [hU'cR, zero_dotProduct]
  · change |c₁R ⬝ᵥ (θ - ARᵀ *ᵥ φ - vecIntToReal z)| = distInt (c₁R ⬝ᵥ θ)
    rw [hη_eq, dotProduct_add, hcU'η', add_zero, hcη_par, hcθ₁, hk_abs]
  · change (θ - ARᵀ *ᵥ φ - vecIntToReal z) ⬝ᵥ (GR *ᵥ (θ - ARᵀ *ᵥ φ - vecIntToReal z)) ≤ _
    rw [hη_eq]
    have hcross1 : η_par ⬝ᵥ (GR *ᵥ (U'Rᵀ *ᵥ η')) = 0 := by
      have hGR_sym : GRᵀ = GR := by
        dsimp [GR]; rw [← matIntToReal_transpose, hg.hGSym]
      rw [dotProduct_mulVec_eq, hGR_sym, hGη_par,
        smul_dotProduct, hcU'η', smul_eq_mul, mul_zero]
    have hcross2 : (U'Rᵀ *ᵥ η') ⬝ᵥ (GR *ᵥ η_par) = 0 := by
      rw [hGη_par, dotProduct_smul, dotProduct_comm, hcU'η', smul_eq_mul, mul_zero]
    have hsub_quad :
        (U'Rᵀ *ᵥ η') ⬝ᵥ (GR *ᵥ (U'Rᵀ *ᵥ η')) =
          η' ⬝ᵥ (matIntToReal (U' * G * U'ᵀ) *ᵥ η') := by
      dsimp [U'R, GR]
      rw [matIntToReal_mul, matIntToReal_mul, matIntToReal_transpose, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_eq]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcross1, hcross2,
      hpar_quad, hsub_quad]
    linarith [hη'_le]

/-- Base `d = 3` dual nearest-plane theorem (`κ_3 = 0`). -/
theorem ValidGram.exists_approx_d3
    {B : Matrix (Fin 3) (Fin 6) ℤ} {G adj : Matrix (Fin 3) (Fin 3) ℤ} {dG : ℤ}
    (hg : ValidGram 3 B G adj dG)
    {A : Matrix (Fin 2) (Fin 3) ℤ} {R : Matrix (Fin 3) (Fin 2) ℤ} (hAR : A * R = 1)
    {c₁ : Fin 3 → ℤ} {q₁ : ℤ}
    (hc₁_prim : IsPrimitiveIntVec c₁) (hq₁_pos : 0 < q₁)
    (hAc₁ : A *ᵥ c₁ = 0) (hq₁_eq : c₁ ⬝ᵥ (adj *ᵥ c₁) = q₁)
    (θ : Fin 3 → ℝ) :
    ∃ (φ : Fin 2 → ℝ) (z : Fin 3 → ℤ),
      let η := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
      |vecIntToReal c₁ ⬝ᵥ η| = distInt (vecIntToReal c₁ ⬝ᵥ θ) ∧
      η ⬝ᵥ (matIntToReal G *ᵥ η) ≤
        (distInt (vecIntToReal c₁ ⬝ᵥ θ)) ^ 2 * ((dG : ℝ) / (q₁ : ℝ)) := by
  rcases exists_unimodular_split hc₁_prim with ⟨U', V', s₀, hU'c₁, hs₀c₁, hU'V', hV'U'⟩
  have hAR' : (A * V') * (U' * R) = 1 := right_inv_project hAR hAc₁ hV'U'
  have hRA' : (U' * R) * (A * V') = 1 := mul_eq_one_comm_int hAR'
  have hstep := hg.dual_nearest_plane_step hq₁_pos hAc₁ hq₁_eq hU'c₁ hs₀c₁ hV'U' θ (E' := 0) ?_
  · simpa only [add_zero] using hstep
  · intro θ'
    refine ⟨(matIntToReal (U' * R))ᵀ *ᵥ θ', 0, ?_⟩
    have hmul : (matIntToReal (A * V'))ᵀ * (matIntToReal (U' * R))ᵀ = 1 := by
      rw [← matIntToReal_transpose, ← matIntToReal_transpose, ← matIntToReal_mul,
        ← Matrix.transpose_mul, hRA', Matrix.transpose_one]
      ext i j; by_cases h : i = j <;> simp [matIntToReal, Matrix.one_apply, h]
    have hη'0 : θ' - (matIntToReal (A * V'))ᵀ *ᵥ ((matIntToReal (U' * R))ᵀ *ᵥ θ') -
        vecIntToReal (0 : Fin 2 → ℤ) = 0 := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, sub_self]
      ext i; simp [vecIntToReal]
    dsimp only
    rw [hη'0, zero_dotProduct]

/-- Dimension `d = 4` dual nearest-plane theorem (`κ_4 = 1 / 3`). -/
theorem ValidGram.exists_approx_d4
    {B : Matrix (Fin 4) (Fin 6) ℤ} {G adj : Matrix (Fin 4) (Fin 4) ℤ} {dG : ℤ}
    (hg : ValidGram 4 B G adj dG)
    {A : Matrix (Fin 2) (Fin 4) ℤ} {R : Matrix (Fin 4) (Fin 2) ℤ} (hAR : A * R = 1)
    {c₁ : Fin 4 → ℤ} {q₁ : ℤ}
    (hc₁_prim : IsPrimitiveIntVec c₁) (hq₁_pos : 0 < q₁)
    (hAc₁ : A *ᵥ c₁ = 0) (hq₁_eq : c₁ ⬝ᵥ (adj *ᵥ c₁) = q₁)
    (hmin : ∀ c : Fin 4 → ℤ, c ≠ 0 → A *ᵥ c = 0 → q₁ ≤ c ⬝ᵥ (adj *ᵥ c))
    (θ : Fin 4 → ℝ) :
    ∃ (φ : Fin 2 → ℝ) (z : Fin 4 → ℤ),
      let η := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
      |vecIntToReal c₁ ⬝ᵥ η| = distInt (vecIntToReal c₁ ⬝ᵥ θ) ∧
      η ⬝ᵥ (matIntToReal G *ᵥ η) ≤
        ((distInt (vecIntToReal c₁ ⬝ᵥ θ)) ^ 2 + 1 / 3) * ((dG : ℝ) / (q₁ : ℝ)) := by
  rcases exists_unimodular_split hc₁_prim with ⟨U', V', s₀, hU'c₁, hs₀c₁, hU'V', hV'U'⟩
  have hg' := hg.project hq₁_pos hq₁_eq hU'c₁ hs₀c₁ hU'V' hV'U'
  have hAR' := right_inv_project hAR hAc₁ hV'U'
  rcases hg'.exists_shortest_primitive_kernel (by omega) hAR' with
    ⟨c₂, q₂, hq₂_ge, hc₂_prim, hAc₂, hq₂_eq, _⟩
  have hc₂_nz : c₂ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hq₂_eq; omega
  have hkz := hg.kz_three_quarters_bound hq₁_pos hAc₁ hq₁_eq hmin hU'c₁ hU'V' hV'U'
    rfl hg'.hadjG hc₂_nz hAc₂
  rw [hq₂_eq] at hkz
  have hratio : (q₁ : ℝ) / (q₂ : ℝ) ≤ (4 / 3) * ((dG : ℝ) / (q₁ : ℝ)) := by
    have hq₁R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
    have hq₂R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < (q₂ : ℤ))
    have hkzR : 3 * (q₁ : ℝ) * (q₁ : ℝ) ≤ 4 * (dG : ℝ) * (q₂ : ℝ) := by exact_mod_cast hkz
    rw [div_le_iff₀ hq₂R]
    calc
      (q₁ : ℝ) = (3 * (q₁ : ℝ) * (q₁ : ℝ)) / (3 * (q₁ : ℝ)) := by
            field_simp [ne_of_gt hq₁R]
      _ ≤ (4 * (dG : ℝ) * (q₂ : ℝ)) / (3 * (q₁ : ℝ)) := by
            exact div_le_div_of_nonneg_right hkzR (by positivity)
      _ = 4 / 3 * ((dG : ℝ) / (q₁ : ℝ)) * (q₂ : ℝ) := by ring
  have hstep := hg.dual_nearest_plane_step hq₁_pos hAc₁ hq₁_eq hU'c₁ hs₀c₁ hV'U' θ
    (E' := (1 / 3) * ((dG : ℝ) / (q₁ : ℝ))) ?_
  · rcases hstep with ⟨φ, z, h1, h2⟩
    refine ⟨φ, z, h1, ?_⟩
    linarith
  · intro θ'
    rcases hg'.exists_approx_d3 hAR' hc₂_prim (by omega : 0 < (q₂ : ℤ)) hAc₂ hq₂_eq θ' with
      ⟨φ, z', _, hbd⟩
    refine ⟨φ, z', ?_⟩
    have hhalf : distInt (vecIntToReal c₂ ⬝ᵥ θ') ≤ 1 / 2 := distInt_le_half _
    have hnonneg : 0 ≤ distInt (vecIntToReal c₂ ⬝ᵥ θ') := by
      rcases exists_abs_sub_int_eq_distInt (vecIntToReal c₂ ⬝ᵥ θ') with ⟨k, hk⟩
      rw [← hk]; exact abs_nonneg _
    have hsq : (distInt (vecIntToReal c₂ ⬝ᵥ θ')) ^ 2 ≤ 1 / 4 := by nlinarith
    have hq₁_div_q₂_nn : 0 ≤ (q₁ : ℝ) / (q₂ : ℝ) :=
      div_nonneg (by exact_mod_cast (le_of_lt hq₁_pos)) (by positivity)
    calc
      _ ≤ (distInt (vecIntToReal c₂ ⬝ᵥ θ')) ^ 2 * ((q₁ : ℝ) / (q₂ : ℝ)) := by
            simpa using hbd
      _ ≤ (1 / 4) * ((q₁ : ℝ) / (q₂ : ℝ)) := mul_le_mul_of_nonneg_right hsq hq₁_div_q₂_nn
      _ ≤ (1 / 4) * ((4 / 3) * ((dG : ℝ) / (q₁ : ℝ))) := by linarith
      _ = (1 / 3) * ((dG : ℝ) / (q₁ : ℝ)) := by ring

/-- Dimension `d = 5` dual nearest-plane theorem (`κ_5 = 7 / 9`). -/
theorem ValidGram.exists_approx_d5
    {B : Matrix (Fin 5) (Fin 6) ℤ} {G adj : Matrix (Fin 5) (Fin 5) ℤ} {dG : ℤ}
    (hg : ValidGram 5 B G adj dG)
    {A : Matrix (Fin 2) (Fin 5) ℤ} {R : Matrix (Fin 5) (Fin 2) ℤ} (hAR : A * R = 1)
    {c₁ : Fin 5 → ℤ} {q₁ : ℤ}
    (hc₁_prim : IsPrimitiveIntVec c₁) (hq₁_pos : 0 < q₁)
    (hAc₁ : A *ᵥ c₁ = 0) (hq₁_eq : c₁ ⬝ᵥ (adj *ᵥ c₁) = q₁)
    (hmin : ∀ c : Fin 5 → ℤ, c ≠ 0 → A *ᵥ c = 0 → q₁ ≤ c ⬝ᵥ (adj *ᵥ c))
    (θ : Fin 5 → ℝ) :
    ∃ (φ : Fin 2 → ℝ) (z : Fin 5 → ℤ),
      let η := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
      |vecIntToReal c₁ ⬝ᵥ η| = distInt (vecIntToReal c₁ ⬝ᵥ θ) ∧
      η ⬝ᵥ (matIntToReal G *ᵥ η) ≤
        ((distInt (vecIntToReal c₁ ⬝ᵥ θ)) ^ 2 + 7 / 9) * ((dG : ℝ) / (q₁ : ℝ)) := by
  rcases exists_unimodular_split hc₁_prim with ⟨U', V', s₀, hU'c₁, hs₀c₁, hU'V', hV'U'⟩
  have hg' := hg.project hq₁_pos hq₁_eq hU'c₁ hs₀c₁ hU'V' hV'U'
  have hAR' := right_inv_project hAR hAc₁ hV'U'
  rcases hg'.exists_shortest_primitive_kernel (by omega) hAR' with
    ⟨c₂, q₂, hq₂_ge, hc₂_prim, hAc₂, hq₂_eq, hmin₂⟩
  have hc₂_nz : c₂ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hq₂_eq; omega
  have hkz := hg.kz_three_quarters_bound hq₁_pos hAc₁ hq₁_eq hmin hU'c₁ hU'V' hV'U'
    rfl hg'.hadjG hc₂_nz hAc₂
  rw [hq₂_eq] at hkz
  have hratio : (q₁ : ℝ) / (q₂ : ℝ) ≤ (4 / 3) * ((dG : ℝ) / (q₁ : ℝ)) := by
    have hq₁R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
    have hq₂R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < (q₂ : ℤ))
    have hkzR : 3 * (q₁ : ℝ) * (q₁ : ℝ) ≤ 4 * (dG : ℝ) * (q₂ : ℝ) := by exact_mod_cast hkz
    rw [div_le_iff₀ hq₂R]
    calc
      (q₁ : ℝ) = (3 * (q₁ : ℝ) * (q₁ : ℝ)) / (3 * (q₁ : ℝ)) := by
            field_simp [ne_of_gt hq₁R]
      _ ≤ (4 * (dG : ℝ) * (q₂ : ℝ)) / (3 * (q₁ : ℝ)) := by
            exact div_le_div_of_nonneg_right hkzR (by positivity)
      _ = 4 / 3 * ((dG : ℝ) / (q₁ : ℝ)) * (q₂ : ℝ) := by ring
  have hstep := hg.dual_nearest_plane_step hq₁_pos hAc₁ hq₁_eq hU'c₁ hs₀c₁ hV'U' θ
    (E' := (7 / 9) * ((dG : ℝ) / (q₁ : ℝ))) ?_
  · rcases hstep with ⟨φ, z, h1, h2⟩
    refine ⟨φ, z, h1, ?_⟩
    linarith
  · intro θ'
    rcases hg'.exists_approx_d4 hAR' hc₂_prim (by omega : 0 < (q₂ : ℤ)) hAc₂ hq₂_eq hmin₂ θ' with
      ⟨φ, z', _, hbd⟩
    refine ⟨φ, z', ?_⟩
    have hhalf : distInt (vecIntToReal c₂ ⬝ᵥ θ') ≤ 1 / 2 := distInt_le_half _
    have hnonneg : 0 ≤ distInt (vecIntToReal c₂ ⬝ᵥ θ') := by
      rcases exists_abs_sub_int_eq_distInt (vecIntToReal c₂ ⬝ᵥ θ') with ⟨k, hk⟩
      rw [← hk]; exact abs_nonneg _
    have hsq : (distInt (vecIntToReal c₂ ⬝ᵥ θ')) ^ 2 + 1 / 3 ≤ 7 / 12 := by nlinarith
    have hq₁_div_q₂_nn : 0 ≤ (q₁ : ℝ) / (q₂ : ℝ) :=
      div_nonneg (by exact_mod_cast (le_of_lt hq₁_pos)) (by positivity)
    calc
      _ ≤ ((distInt (vecIntToReal c₂ ⬝ᵥ θ')) ^ 2 + 1 / 3) * ((q₁ : ℝ) / (q₂ : ℝ)) := by
            simpa using hbd
      _ ≤ (7 / 12) * ((q₁ : ℝ) / (q₂ : ℝ)) := mul_le_mul_of_nonneg_right hsq hq₁_div_q₂_nn
      _ ≤ (7 / 12) * ((4 / 3) * ((dG : ℝ) / (q₁ : ℝ))) := by linarith
      _ = (7 / 9) * ((dG : ℝ) / (q₁ : ℝ)) := by ring

/-- Dimension `d = 6` (`B_6 = I_6`, `G_6 = I_6`, `dG_6 = 1`) dual nearest-plane theorem
(`κ_6 = 37 / 27`). -/
theorem exists_approx_d6_id
    {A : Matrix (Fin 2) (Fin 6) ℤ} {R : Matrix (Fin 6) (Fin 2) ℤ} (hAR : A * R = 1)
    {h₁ : Fin 6 → ℤ} {m₁ : ℤ}
    (hh₁_prim : IsPrimitiveIntVec h₁) (hm₁_pos : 0 < m₁)
    (hAh₁ : A *ᵥ h₁ = 0) (hm₁_eq : h₁ ⬝ᵥ h₁ = m₁)
    (hmin : ∀ c : Fin 6 → ℤ, c ≠ 0 → A *ᵥ c = 0 → m₁ ≤ c ⬝ᵥ c)
    (θ : Fin 6 → ℝ) :
    ∃ (φ : Fin 2 → ℝ) (z : Fin 6 → ℤ),
      let η := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
      |vecIntToReal h₁ ⬝ᵥ η| = distInt (vecIntToReal h₁ ⬝ᵥ θ) ∧
      (∑ j : Fin 6, (η j) ^ 2) ≤
        ((distInt (vecIntToReal h₁ ⬝ᵥ θ)) ^ 2 + 37 / 27) / (m₁ : ℝ) := by
  have hg6 : ValidGram 6 (1 : Matrix (Fin 6) (Fin 6) ℤ) (1 : Matrix (Fin 6) (Fin 6) ℤ)
      (1 : Matrix (Fin 6) (Fin 6) ℤ) 1 := by
    refine ⟨?_, by omega, Matrix.det_one, ?_, ?_, Matrix.transpose_one⟩
    · rw [Matrix.transpose_one, Matrix.mul_one]
    · rw [Matrix.mul_one, one_smul]
    · rw [Matrix.mul_one, one_smul]
  have hm₁_adj : h₁ ⬝ᵥ ((1 : Matrix (Fin 6) (Fin 6) ℤ) *ᵥ h₁) = m₁ := by
    rw [Matrix.one_mulVec, hm₁_eq]
  have hmin_adj : ∀ c : Fin 6 → ℤ, c ≠ 0 → A *ᵥ c = 0 →
      m₁ ≤ c ⬝ᵥ ((1 : Matrix (Fin 6) (Fin 6) ℤ) *ᵥ c) := by
    intro c hc hAc; rw [Matrix.one_mulVec]; exact hmin c hc hAc
  rcases exists_unimodular_split hh₁_prim with ⟨U', V', s₀, hU'h₁, hs₀h₁, hU'V', hV'U'⟩
  have hg' := hg6.project hm₁_pos hm₁_adj hU'h₁ hs₀h₁ hU'V' hV'U'
  have hAR' := right_inv_project hAR hAh₁ hV'U'
  rcases hg'.exists_shortest_primitive_kernel (by omega) hAR' with
    ⟨c₂, q₂, hq₂_ge, hc₂_prim, hAc₂, hq₂_eq, hmin₂⟩
  have hc₂_nz : c₂ ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hq₂_eq; omega
  have hkz := hg6.kz_three_quarters_bound hm₁_pos hAh₁ hm₁_adj hmin_adj hU'h₁ hU'V' hV'U'
    rfl hg'.hadjG hc₂_nz hAc₂
  rw [hq₂_eq] at hkz
  have hratio : (m₁ : ℝ) / (q₂ : ℝ) ≤ (4 / 3) * (1 / (m₁ : ℝ)) := by
    have hm₁R : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁_pos
    have hq₂R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < (q₂ : ℤ))
    have hkzR : 3 * (m₁ : ℝ) * (m₁ : ℝ) ≤ 4 * 1 * (q₂ : ℝ) := by exact_mod_cast hkz
    rw [div_le_iff₀ hq₂R]
    calc
      (m₁ : ℝ) = (3 * (m₁ : ℝ) * (m₁ : ℝ)) / (3 * (m₁ : ℝ)) := by
            field_simp [ne_of_gt hm₁R]
      _ ≤ (4 * 1 * (q₂ : ℝ)) / (3 * (m₁ : ℝ)) := by
            exact div_le_div_of_nonneg_right hkzR (by positivity)
      _ = 4 / 3 * (1 / (m₁ : ℝ)) * (q₂ : ℝ) := by ring
  have hstep := hg6.dual_nearest_plane_step hm₁_pos hAh₁ hm₁_adj hU'h₁ hs₀h₁ hV'U' θ
    (E' := (37 / 27) * (1 / (m₁ : ℝ))) ?_
  · rcases hstep with ⟨φ, z, h1, h2⟩
    refine ⟨φ, z, h1, ?_⟩
    have hquad_id : (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z) ⬝ᵥ
        (matIntToReal (1 : Matrix (Fin 6) (Fin 6) ℤ) *ᵥ
          (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z)) =
        ∑ j : Fin 6, ((θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z) j) ^ 2 := by
      have h1M : matIntToReal (1 : Matrix (Fin 6) (Fin 6) ℤ) = 1 := by
        ext i j; by_cases h : i = j <;> simp [matIntToReal, Matrix.one_apply, h]
      rw [h1M, Matrix.one_mulVec]
      simp only [dotProduct, sq]
    rw [hquad_id] at h2
    have hcast1 : ((1 : ℤ) : ℝ) / (m₁ : ℝ) = 1 / (m₁ : ℝ) := by norm_num
    rw [hcast1] at h2
    linarith [show ((distInt (vecIntToReal h₁ ⬝ᵥ θ)) ^ 2 + 37 / 27) / (m₁ : ℝ) =
      (distInt (vecIntToReal h₁ ⬝ᵥ θ)) ^ 2 * (1 / (m₁ : ℝ)) + (37 / 27) * (1 / (m₁ : ℝ)) by ring]
  · intro θ'
    rcases hg'.exists_approx_d5 hAR' hc₂_prim (by omega : 0 < (q₂ : ℤ)) hAc₂ hq₂_eq hmin₂ θ' with
      ⟨φ, z', _, hbd⟩
    refine ⟨φ, z', ?_⟩
    have hhalf : distInt (vecIntToReal c₂ ⬝ᵥ θ') ≤ 1 / 2 := distInt_le_half _
    have hnonneg : 0 ≤ distInt (vecIntToReal c₂ ⬝ᵥ θ') := by
      rcases exists_abs_sub_int_eq_distInt (vecIntToReal c₂ ⬝ᵥ θ') with ⟨k, hk⟩
      rw [← hk]; exact abs_nonneg _
    have hsq : (distInt (vecIntToReal c₂ ⬝ᵥ θ')) ^ 2 + 7 / 9 ≤ 37 / 36 := by nlinarith
    have hm₁_div_q₂_nn : 0 ≤ (m₁ : ℝ) / (q₂ : ℝ) :=
      div_nonneg (by exact_mod_cast (le_of_lt hm₁_pos)) (by positivity)
    calc
      _ ≤ ((distInt (vecIntToReal c₂ ⬝ᵥ θ')) ^ 2 + 7 / 9) * ((m₁ : ℝ) / (q₂ : ℝ)) := by
            simpa using hbd
      _ ≤ (37 / 36) * ((m₁ : ℝ) / (q₂ : ℝ)) := mul_le_mul_of_nonneg_right hsq hm₁_div_q₂_nn
      _ ≤ (37 / 36) * ((4 / 3) * (1 / (m₁ : ℝ))) := by linarith
      _ = (37 / 27) * (1 / (m₁ : ℝ)) := by ring

/-! ### Section 4C: Cauchy–Schwarz, Rational `distInt`, & Ball / Lifted-Ball / Lifted-Rat Soundness -/

/-- Standard `(G, adj)` Cauchy–Schwarz inequality:
`(dG : ℝ) * (x ⬝ᵥ η)^2 ≤ (x ⬝ᵥ (adj *ᵥ x)) * (η ⬝ᵥ (G *ᵥ η))`. -/
lemma ValidGram.cauchy_schwarz {d : ℕ}
    {B : Matrix (Fin d) (Fin 6) ℤ} {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ}
    (hg : ValidGram d B G adj dG) (x η : Fin d → ℝ) :
    (dG : ℝ) * (x ⬝ᵥ η) ^ 2 ≤
      (x ⬝ᵥ (matIntToReal adj *ᵥ x)) * (η ⬝ᵥ (matIntToReal G *ᵥ η)) := by
  let GR := matIntToReal G
  let adjR := matIntToReal adj
  let w : ℝ := x ⬝ᵥ (adjR *ᵥ x)
  let t : ℝ := x ⬝ᵥ η
  by_cases hw0 : w = 0
  · have h0 : (adjR *ᵥ x) ⬝ᵥ (GR *ᵥ (adjR *ᵥ x)) = 0 := by
      rw [← hg.adj_quad_mul_dG]; change (dG : ℝ) * w = 0; rw [hw0, mul_zero]
    have hadjx : adjR *ᵥ x = 0 := hg.eq_zero_of_gram_quad_eq_zero h0
    have hGadj_R : GR * adjR = (dG : ℝ) • 1 := by
      dsimp [GR, adjR]; rw [← matIntToReal_mul, hg.hGadj, matIntToReal_smul_one]
    have hdGx : (dG : ℝ) • x = 0 := by
      calc
        (dG : ℝ) • x = ((dG : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (GR * adjR) *ᵥ x := by rw [hGadj_R]
        _ = GR *ᵥ (adjR *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hadjx, Matrix.mulVec_zero]
    have hdG_nz : (dG : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg.hdG_pos)
    have hx0 : x = 0 := by
      ext i; exact (mul_eq_zero.mp (congrFun hdGx i)).resolve_left hdG_nz
    change (dG : ℝ) * (x ⬝ᵥ η) ^ 2 ≤ w * (η ⬝ᵥ (GR *ᵥ η))
    rw [hx0, hw0, zero_dotProduct]
    norm_num
  · have hw_pos : 0 < w := lt_of_le_of_ne (hg.adj_quad_nonneg x) (Ne.symm hw0)
    let ξ : Fin d → ℝ := w • η - t • (adjR *ᵥ x)
    have hGadjx : GR *ᵥ (adjR *ᵥ x) = (dG : ℝ) • x := by
      rw [Matrix.mulVec_mulVec]
      have hGadj_R : GR * adjR = (dG : ℝ) • 1 := by
        dsimp [GR, adjR]; rw [← matIntToReal_mul, hg.hGadj, matIntToReal_smul_one]
      rw [hGadj_R, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hGξ : GR *ᵥ ξ = w • (GR *ᵥ η) - (t * (dG : ℝ)) • x := by
      dsimp [ξ]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hGadjx, smul_smul]
    have hadjGη : (adjR *ᵥ x) ⬝ᵥ (GR *ᵥ η) = (dG : ℝ) * t := by
      have hadjR_sym : adjRᵀ = adjR := by
        dsimp [adjR]; rw [← matIntToReal_transpose, hg.hadjSym]
      have hadjG_R : adjR * GR = (dG : ℝ) • 1 := by
        dsimp [GR, adjR]; rw [← matIntToReal_mul, hg.hadjG, matIntToReal_smul_one]
      rw [dotProduct_comm, dotProduct_mulVec_eq, hadjR_sym, Matrix.mulVec_mulVec, hadjG_R,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, dotProduct_comm, smul_eq_mul]
    have hadjx_x : (adjR *ᵥ x) ⬝ᵥ x = w := by rw [dotProduct_comm]
    have hquad : ξ ⬝ᵥ (GR *ᵥ ξ) = w * (w * (η ⬝ᵥ (GR *ᵥ η)) - (dG : ℝ) * t ^ 2) := by
      rw [hGξ]
      dsimp [ξ]
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, dotProduct_comm η x, hadjGη, hadjx_x]
      simp only [smul_eq_mul]
      ring
    have hnn : 0 ≤ w * (w * (η ⬝ᵥ (GR *ᵥ η)) - (dG : ℝ) * t ^ 2) := by
      rw [← hquad]; exact hg.gram_quad_nonneg ξ
    have hsub_nn : 0 ≤ w * (η ⬝ᵥ (GR *ᵥ η)) - (dG : ℝ) * t ^ 2 :=
      nonneg_of_mul_nonneg_right hnn hw_pos
    linarith

/-- **Lifted `(G, adj)` Cauchy–Schwarz Inequality on `c^⊥`**:
if `c ⬝ᵥ η = 0` and `q = c ⬝ᵥ (adj *ᵥ c) > 0`, then `(c ⬝ᵥ (adj *ᵥ x))^2 ≤ q * (x ⬝ᵥ (adj *ᵥ x))`
and `(dG : ℝ) * q * (x ⬝ᵥ η)^2 ≤ (q * (x ⬝ᵥ (adj *ᵥ x)) - (c ⬝ᵥ (adj *ᵥ x))^2) * (η ⬝ᵥ (G *ᵥ η))`. -/
lemma ValidGram.lifted_cauchy_schwarz {d : ℕ}
    {B : Matrix (Fin d) (Fin 6) ℤ} {G adj : Matrix (Fin d) (Fin d) ℤ} {dG : ℤ}
    (hg : ValidGram d B G adj dG)
    {c : Fin d → ℝ} (x η : Fin d → ℝ)
    (hcη : c ⬝ᵥ η = 0)
    (hq_pos : 0 < c ⬝ᵥ (matIntToReal adj *ᵥ c)) :
    let adjR := matIntToReal adj
    let q := c ⬝ᵥ (adjR *ᵥ c)
    (c ⬝ᵥ (adjR *ᵥ x)) ^ 2 ≤ q * (x ⬝ᵥ (adjR *ᵥ x)) ∧
    (dG : ℝ) * q * (x ⬝ᵥ η) ^ 2 ≤
      (q * (x ⬝ᵥ (adjR *ᵥ x)) - (c ⬝ᵥ (adjR *ᵥ x)) ^ 2) * (η ⬝ᵥ (matIntToReal G *ᵥ η)) := by
  let adjR := matIntToReal adj
  let q : ℝ := c ⬝ᵥ (adjR *ᵥ c)
  let cx : ℝ := c ⬝ᵥ (adjR *ᵥ x)
  let x' : Fin d → ℝ := q • x - cx • c
  have hadj_sym : ∀ u v : Fin d → ℝ, u ⬝ᵥ (adjR *ᵥ v) = v ⬝ᵥ (adjR *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec_eq, ← matIntToReal_transpose, hg.hadjSym, dotProduct_comm]
  have hx'η : x' ⬝ᵥ η = q * (x ⬝ᵥ η) := by
    dsimp [x']; rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, hcη, smul_eq_mul,
      smul_eq_mul, mul_zero, sub_zero]
  have hx'adj : x' ⬝ᵥ (adjR *ᵥ x') = q * (q * (x ⬝ᵥ (adjR *ᵥ x)) - cx ^ 2) := by
    dsimp [x']
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub,
      sub_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      hadj_sym x c]
    simp only [smul_eq_mul]
    dsimp [q, cx]
    ring
  have hnn : 0 ≤ q * (q * (x ⬝ᵥ (adjR *ᵥ x)) - cx ^ 2) := by
    rw [← hx'adj]; exact hg.adj_quad_nonneg x'
  have hdiff_nn : 0 ≤ q * (x ⬝ᵥ (adjR *ᵥ x)) - cx ^ 2 :=
    nonneg_of_mul_nonneg_right hnn hq_pos
  have hcs := hg.cauchy_schwarz x' η
  rw [hx'η, hx'adj] at hcs
  have hcs2 : q * ((dG : ℝ) * q * (x ⬝ᵥ η) ^ 2) ≤
      q * ((q * (x ⬝ᵥ (adjR *ᵥ x)) - cx ^ 2) * (η ⬝ᵥ (matIntToReal G *ᵥ η))) := by
    linarith
  exact ⟨by linarith, le_of_mul_le_mul_left hcs2 hq_pos⟩

lemma distInt_eq_of_abs_sub_le_half {x : ℝ} {z : ℤ} (h : |x - (z : ℝ)| ≤ 1 / 2) :
    distInt x = |x - (z : ℝ)| := by
  apply le_antisymm (distInt_le_abs_sub_int x z)
  rcases exists_abs_sub_int_eq_distInt x with ⟨z', hz'⟩
  by_cases hzz : z' = z
  · subst hzz; exact le_of_eq hz'
  · have hdiff1 : (1 : ℝ) ≤ |(z : ℝ) - (z' : ℝ)| := by
      have hnz : z - z' ≠ 0 := sub_ne_zero.mpr (Ne.symm hzz)
      have h1 : (1 : ℤ) ≤ |z - z'| := Int.one_le_abs hnz
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|z - z'| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs, Int.cast_sub] using h2
    have htri : |(z : ℝ) - (z' : ℝ)| ≤ |x - (z : ℝ)| + |x - (z' : ℝ)| := by
      calc
        |(z : ℝ) - (z' : ℝ)| = |(x - (z' : ℝ)) - (x - (z : ℝ))| := by ring_nf
        _ ≤ |x - (z' : ℝ)| + |x - (z : ℝ)| := abs_sub _ _
        _ = |x - (z : ℝ)| + |x - (z' : ℝ)| := add_comm _ _
    rw [hz'] at htri
    linarith

/-- Exact rational torus distance formula: for `Q ≥ 1` and `N : ℤ`, if `rem = intModNat N Q`
and `d = min(rem, Q - rem)`, then `distInt (N / Q) = d / Q`. -/
lemma distInt_int_div_nat (N : ℤ) {Q : ℕ} (hQ : 1 ≤ Q) :
    let rem := intModNat N Q
    let d := if rem ≤ Q - rem then rem else Q - rem
    distInt ((N : ℝ) / (Q : ℝ)) = (d : ℝ) / (Q : ℝ) := by
  have hQ_pos : 0 < Q := hQ
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQR_nz : (Q : ℝ) ≠ 0 := ne_of_gt hQR_pos
  let rem := intModNat N Q
  have hrem_lt : rem < Q := intModNat_lt N hQ_pos
  have hrem_eq : (rem : ℤ) = N % (Q : ℤ) := intModNat_eq_emod N hQ_pos
  let k : ℤ := N / (Q : ℤ)
  have hdiv_mod : N = (Q : ℤ) * k + (rem : ℤ) := by
    rw [hrem_eq]; exact (Int.mul_ediv_add_emod N (Q : ℤ)).symm
  dsimp only
  split_ifs with hle
  · have hsub : (N : ℝ) / (Q : ℝ) - (k : ℝ) = (rem : ℝ) / (Q : ℝ) := by
      have hNR : (N : ℝ) = (Q : ℝ) * (k : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv_mod
      rw [hNR]; field_simp [hQR_nz]; ring
    have habs : |(N : ℝ) / (Q : ℝ) - (k : ℝ)| = (rem : ℝ) / (Q : ℝ) := by
      rw [hsub, abs_of_nonneg (by positivity)]
    have hhalf : |(N : ℝ) / (Q : ℝ) - (k : ℝ)| ≤ 1 / 2 := by
      rw [habs, div_le_iff₀ hQR_pos]
      have h2 : (2 * rem : ℕ) ≤ Q := by omega
      have h2R : (2 : ℝ) * (rem : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2
      linarith
    rw [distInt_eq_of_abs_sub_le_half hhalf, habs]
  · have hsub : (N : ℝ) / (Q : ℝ) - ((k + 1 : ℤ) : ℝ) = -(((Q - rem : ℕ) : ℝ) / (Q : ℝ)) := by
      have hNR : (N : ℝ) = (Q : ℝ) * (k : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv_mod
      have hQR_sub : ((Q - rem : ℕ) : ℝ) = (Q : ℝ) - (rem : ℝ) :=
        Nat.cast_sub (le_of_lt hrem_lt)
      rw [hNR, hQR_sub, Int.cast_add, Int.cast_one]
      field_simp [hQR_nz]; ring
    have habs : |(N : ℝ) / (Q : ℝ) - ((k + 1 : ℤ) : ℝ)| = ((Q - rem : ℕ) : ℝ) / (Q : ℝ) := by
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hhalf : |(N : ℝ) / (Q : ℝ) - ((k + 1 : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [habs, div_le_iff₀ hQR_pos]
      have h2 : 2 * (Q - rem) ≤ Q := by omega
      have h2R : (2 : ℝ) * ((Q - rem : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2
      linarith
    rw [distInt_eq_of_abs_sub_le_half hhalf, habs]

lemma distInt_add_int (x : ℝ) (z : ℤ) : distInt (x + (z : ℝ)) = distInt x := by
  apply le_antisymm
  · rcases exists_abs_sub_int_eq_distInt x with ⟨k, hk⟩
    calc
      distInt (x + (z : ℝ)) ≤ |(x + (z : ℝ)) - ((k + z : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int _ (k + z)
      _ = |x - (k : ℝ)| := by push_cast; ring_nf
      _ = distInt x := hk
  · rcases exists_abs_sub_int_eq_distInt (x + (z : ℝ)) with ⟨k, hk⟩
    calc
      distInt x ≤ |x - ((k - z : ℤ) : ℝ)| := distInt_le_abs_sub_int x (k - z)
      _ = |(x + (z : ℝ)) - (k : ℝ)| := by push_cast; ring_nf
      _ = distInt (x + (z : ℝ)) := hk

/-- Torus triangle bridge: if `u_perm = A * B` and `η = θ - Aᵀ *ᵥ φ - z` satisfies
`|b_j ⬝ᵥ η| ≤ distInt (b_j ⬝ᵥ θ) - 1 / 5` for every column `b_j` of `B`, then
`(matIntToReal u_perm)ᵀ *ᵥ φ ∈ subtorusFromGenerators u_perm` achieves loneliness `≥ 1 / 5` on all
`6` coordinates. -/
lemma exists_fifth_point_of_col_bounds {d : ℕ}
    {u : Matrix (Fin 2) (Fin 6) ℤ}
    {A : Matrix (Fin 2) (Fin d) ℤ} {B : Matrix (Fin d) (Fin 6) ℤ}
    (hu : u = A * B)
    (θ : Fin d → ℝ) (φ : Fin 2 → ℝ) (z : Fin d → ℤ)
    (hcols : ∀ j : Fin 6,
      let bj : Fin d → ℝ := fun i ↦ (B i j : ℝ)
      let η : Fin d → ℝ := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
      |bj ⬝ᵥ η| ≤ distInt (bj ⬝ᵥ θ) - 1 / 5) :
    ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
  let x : Fin 6 → ℝ := (matIntToReal u)ᵀ *ᵥ φ
  have hx_mem : x ∈ subtorusFromGenerators u := by
    refine ⟨φ, 0, fun j ↦ ?_⟩
    dsimp [x]
    simp [Matrix.mulVec, dotProduct, matIntToReal, mul_comm]
  refine ⟨x, hx_mem, fun j ↦ ?_⟩
  let bj : Fin d → ℝ := fun i ↦ (B i j : ℝ)
  let η : Fin d → ℝ := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
  have hbj := hcols j
  change |bj ⬝ᵥ η| ≤ distInt (bj ⬝ᵥ θ) - 1 / 5 at hbj
  let zj : ℤ := ∑ i : Fin d, B i j * z i
  have hrel : bj ⬝ᵥ θ = (x j + (zj : ℝ)) + bj ⬝ᵥ η := by
    have hxj : x j = bj ⬝ᵥ ((matIntToReal A)ᵀ *ᵥ φ) := by
      dsimp [x, bj]
      rw [hu, matIntToReal_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, matIntToReal]
    have hzj : (zj : ℝ) = bj ⬝ᵥ vecIntToReal z := by
      dsimp [zj, bj, vecIntToReal, dotProduct]
      push_cast; rfl
    dsimp [η]
    rw [dotProduct_sub, dotProduct_sub, ← hxj, ← hzj]
    ring
  have hdist1 : distInt (bj ⬝ᵥ θ) - distInt (x j + (zj : ℝ)) ≤ |bj ⬝ᵥ η| := by
    have h1 := abs_distInt_sub_distInt_le (bj ⬝ᵥ θ) (x j + (zj : ℝ))
    have h2 : |(bj ⬝ᵥ θ) - (x j + (zj : ℝ))| = |bj ⬝ᵥ η| := by
      rw [hrel]; ring_nf
    rw [h2] at h1
    exact (le_abs_self _).trans h1
  rw [distInt_add_int] at hdist1
  linarith

/-! #### Biased-`Nat` mod-`1024`, mod-`5`, and mod-`q` Helpers -/

lemma forceNat_elim {α : Type} {x : Nat} {f : Nat → α} {rhs : α}
    (h : forceNat x f = rhs) : ∃ y : Nat, x = y ∧ f y = rhs :=
  ⟨x, rfl, h⟩

lemma zb_natMod_1024_eq (cb : Nat) :
    ((Nat.mod cb 1024 : ℕ) : ℤ) = (zbToInt cb) % 1024 := by
  have hZB_int : (ZB : ℤ) = 1024 * 50000 := rfl
  rw [nat_mod_eq, Int.natCast_emod]
  have h1024 : ((1024 : ℕ) : ℤ) = 1024 := rfl
  rw [h1024]
  have hdecomp : (cb : ℤ) = zbToInt cb + 1024 * 50000 := by
    unfold zbToInt; rw [hZB_int]; ring
  rw [hdecomp, Int.add_mul_emod_self_left]

lemma zb_natMod_5_cast_zmod5 (cb : Nat) :
    ((Nat.mod cb 5 : ℕ) : ZMod 5) = (zbToInt cb : ZMod 5) := by
  rw [nat_mod_eq]
  have h1 : ((cb % 5 : ℕ) : ZMod 5) = ((cb : ℕ) : ZMod 5) := ZMod.natCast_mod cb 5
  rw [h1]
  have hdecomp : (zbToInt cb : ZMod 5) = ((cb : ℤ) : ZMod 5) - ((ZB : ℤ) : ZMod 5) := by
    unfold zbToInt; push_cast; rfl
  have hZB5 : ((ZB : ℤ) : ZMod 5) = 0 := by decide
  rw [hdecomp, hZB5, sub_zero]
  simp

lemma zbModQ_eq_emod (xb : Nat) {q qm1ZB : Nat} (hq : 1 ≤ q)
    (hqm : qm1ZB = Nat.mul (Nat.sub q 1) ZB) :
    ((zbModQ xb q qm1ZB : ℕ) : ℤ) = (zbToInt xb) % (q : ℤ) := by
  unfold zbModQ
  rw [hqm, nat_mod_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, Int.natCast_emod]
  have hdecomp : ((xb + (q - 1) * ZB : ℕ) : ℤ) = zbToInt xb + (q : ℤ) * (ZB : ℤ) := by
    unfold zbToInt
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
    ring
  rw [hdecomp, Int.add_mul_emod_self_left]

private lemma ite_bool_true {α : Type*} {c : Bool} (hc : c = true) (t e : α) :
    (if c = true then t else e) = t := by rw [hc]; rfl

private lemma ite_bool_false {α : Type*} {c : Bool} (hc : c = false) (t e : α) :
    (if c = true then t else e) = e := by rw [hc]; rfl

private lemma ite_prop_true {α : Type*} {P : Prop} [Decidable P] (h : P) (t e : α) :
    (if P then t else e) = t := by simp [h]

private lemma ite_prop_false {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (t e : α) :
    (if P then t else e) = e := by simp [h]

private lemma ite_ble_sub (rem q : ℕ) :
    (if Nat.ble rem (Nat.sub q rem) then rem else Nat.sub q rem) =
    (if rem ≤ q - rem then rem else q - rem) := by
  rw [nat_sub_eq]
  cases hb : Nat.ble rem (q - rem)
  · have h : ¬ rem ≤ q - rem := by
      have hgt := nat_ble_false_iff.mp hb
      omega
    rw [ite_bool_false rfl, ite_prop_false h]
  · have h : rem ≤ q - rem := nat_ble_iff.mp hb
    rw [ite_bool_true rfl, ite_prop_true h]

private lemma int_sum5_mod (q a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : ℤ) :
    ((a0 % q) * r0 + (a1 % q) * r1 + (a2 % q) * r2 + (a3 % q) * r3 + (a4 % q) * r4) % q =
    (a0 * r0 + a1 * r1 + a2 * r2 + a3 * r3 + a4 * r4) % q := by
  simp [Int.add_emod, Int.mul_emod]

private lemma int_sum4_mod (q a0 a1 a2 a3 r0 r1 r2 r3 : ℤ) :
    ((a0 % q) * r0 + (a1 % q) * r1 + (a2 % q) * r2 + (a3 % q) * r3) % q =
    (a0 * r0 + a1 * r1 + a2 * r2 + a3 * r3) % q := by
  simp [Int.add_emod, Int.mul_emod]

private lemma int_sum3_mod (q a0 a1 a2 r0 r1 r2 : ℤ) :
    ((a0 % q) * r0 + (a1 % q) * r1 + (a2 % q) * r2) % q =
    (a0 * r0 + a1 * r1 + a2 * r2) % q := by
  simp [Int.add_emod, Int.mul_emod]

private lemma int_sum4_mod_both (q a0 a1 a2 a3 r0 r1 r2 r3 : ℤ) :
    ((a0 % q) * (r0 % q) + (a1 % q) * (r1 % q) + (a2 % q) * (r2 % q) + (a3 % q) * (r3 % q)) % q =
    (a0 * r0 + a1 * r1 + a2 * r2 + a3 * r3) % q := by
  simp [Int.add_emod, Int.mul_emod]

private lemma int_sum3_mod_both (q a0 a1 a2 r0 r1 r2 : ℤ) :
    ((a0 % q) * (r0 % q) + (a1 % q) * (r1 % q) + (a2 % q) * (r2 % q)) % q =
    (a0 * r0 + a1 * r1 + a2 * r2) % q := by
  simp [Int.add_emod, Int.mul_emod]

/-! #### Soundness of `checkBall{5,4,3}` and `killedByBalls{5,4,3}` -/

private lemma ball_col_margin_bound
    {dG rnum rden dQ m5Q wAbs : ℕ} {bdotη bdotθ : ℝ} {E : ℝ}
    (hdG_pos : 1 ≤ dG) (_hrnum : 1 ≤ rnum) (hrden : 1 ≤ rden)
    (hdist : distInt bdotθ = (dQ : ℝ) / 1024)
    (h5dQ : 1024 < 5 * dQ)
    (hm5Q : m5Q = 5 * dQ - 1024)
    (hE : E ≤ (rnum : ℝ) / (rden : ℝ))
    (hcs : (dG : ℝ) * bdotη ^ 2 ≤ (wAbs : ℝ) * E)
    (hineq : rnum * (25 * 1048576 * wAbs) ≤ m5Q * m5Q * dG * rden) :
    |bdotη| ≤ distInt bdotθ - 1 / 5 := by
  have hdGR : (0 : ℝ) < (dG : ℝ) := by exact_mod_cast hdG_pos
  have hrdenR : (0 : ℝ) < (rden : ℝ) := by exact_mod_cast hrden
  have hineq_nat : rnum * (26214400 * wAbs) ≤ m5Q * m5Q * dG * rden := hineq
  have hineqR : (rnum : ℝ) * (26214400 * (wAbs : ℝ)) ≤
      (m5Q : ℝ) * (m5Q : ℝ) * (dG : ℝ) * (rden : ℝ) := by exact_mod_cast hineq_nat
  have hm5QR : (m5Q : ℝ) = 5 * (dQ : ℝ) - 1024 := by
    rw [hm5Q, Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have hEr : E * (rden : ℝ) ≤ (rnum : ℝ) := (le_div_iff₀ hrdenR).mp hE
  have hwE : (wAbs : ℝ) * (E * (rden : ℝ)) ≤ (wAbs : ℝ) * (rnum : ℝ) :=
    mul_le_mul_of_nonneg_left hEr (Nat.cast_nonneg wAbs)
  have hcs2 : ((dG : ℝ) * bdotη ^ 2) * (rden : ℝ) ≤ ((wAbs : ℝ) * E) * (rden : ℝ) :=
    mul_le_mul_of_nonneg_right hcs (le_of_lt hrdenR)
  have hc26 : (0 : ℝ) < 26214400 := by norm_num
  have hpos_f : (0 : ℝ) < (dG : ℝ) * (rden : ℝ) * 26214400 :=
    mul_pos (mul_pos hdGR hrdenR) hc26
  have hsq_le : bdotη ^ 2 ≤ ((m5Q : ℝ) / 5120) ^ 2 := by
    have h1 : ((dG : ℝ) * (rden : ℝ) * 26214400) * bdotη ^ 2 ≤
        ((dG : ℝ) * (rden : ℝ) * 26214400) * (((m5Q : ℝ) / 5120) ^ 2) := by
      calc
        ((dG : ℝ) * (rden : ℝ) * 26214400) * bdotη ^ 2
            = 26214400 * (((dG : ℝ) * bdotη ^ 2) * (rden : ℝ)) := by ring
        _ ≤ 26214400 * (((wAbs : ℝ) * E) * (rden : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs2 (le_of_lt hc26)
        _ = 26214400 * ((wAbs : ℝ) * (E * (rden : ℝ))) := by ring
        _ ≤ 26214400 * ((wAbs : ℝ) * (rnum : ℝ)) :=
            mul_le_mul_of_nonneg_left hwE (le_of_lt hc26)
        _ = (rnum : ℝ) * (26214400 * (wAbs : ℝ)) := by ring
        _ ≤ (m5Q : ℝ) * (m5Q : ℝ) * (dG : ℝ) * (rden : ℝ) := hineqR
        _ = ((dG : ℝ) * (rden : ℝ) * 26214400) * (((m5Q : ℝ) / 5120) ^ 2) := by ring
    exact le_of_mul_le_mul_left h1 hpos_f
  have hm5Q_nn : (0 : ℝ) ≤ (m5Q : ℝ) / 5120 :=
    div_nonneg (Nat.cast_nonneg m5Q) (by norm_num)
  have habs_le : |bdotη| ≤ (m5Q : ℝ) / 5120 := by
    have h1 := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg hm5Q_nn] at h1
  have hmargin_eq : distInt bdotθ - 1 / 5 = (m5Q : ℝ) / 5120 := by
    rw [hdist, hm5QR]; ring
  linarith

lemma checkBall5_sound {B : Mat5x6} {dG : Nat} {adj : Mat5x5} {b : Ball5}
    (hg : ValidGram 5 B.toMat (gram5 B).toMat adj.toMat (dG : ℤ))
    (hb : checkBall5 B dG adj b = true) :
    1 ≤ b.rnum ∧ 1 ≤ b.rden ∧
    ∀ η : Fin 5 → ℝ,
      η ⬝ᵥ (matIntToReal (gram5 B).toMat *ᵥ η) ≤ (b.rnum : ℝ) / (b.rden : ℝ) →
      ∀ j : Fin 6,
        let bj : Fin 5 → ℝ := fun i ↦ (B.toMat i j : ℝ)
        let θ : Fin 5 → ℝ :=
          ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024,
            (b.th3 : ℝ) / 1024, (b.th4 : ℝ) / 1024]
        |bj ⬝ᵥ η| ≤ distInt (bj ⬝ᵥ θ) - 1 / 5 := by
  simp only [checkBall5, Bool.and_eq_true, nat_ble_iff] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨hrnum, hrden⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hall⟩
  refine ⟨hrnum, hrden, fun η hη j ↦ ?_⟩
  have hj_mem : j.val ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> [simp; simp; simp; simp; simp; simp; omega]
  have hcol := List.all_eq_true.mp hall j.val hj_mem
  let bjV : Vec5 := ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val, B.r4.get j.val⟩
  have hbjV : ∀ i : Fin 5, bjV.toFin i = B.toMat i j := by
    intro i; fin_cases i <;> fin_cases j <;> rfl
  let xQ : ℤ := bjV.a0 * (b.th0 : ℤ) + bjV.a1 * (b.th1 : ℤ) + bjV.a2 * (b.th2 : ℤ) +
    bjV.a3 * (b.th3 : ℤ) + bjV.a4 * (b.th4 : ℤ)
  let rem := intModNat xQ 1024
  let dQ := if rem ≤ 1024 - rem then rem else 1024 - rem
  change (if 5 * dQ ≤ 1024 then false else _) = true at hcol
  by_cases h5 : 5 * dQ ≤ 1024
  · rw [ite_prop_true h5] at hcol; cases hcol
  · rw [ite_prop_false h5, Bool.and_eq_true, intNonneg_eq_true, nat_ble_iff] at hcol
    rcases hcol with ⟨hw_nn, hineq⟩
    have h5' : 1024 < 5 * dQ := by omega
    let bj : Fin 5 → ℝ := fun i ↦ (B.toMat i j : ℝ)
    let θ : Fin 5 → ℝ :=
      ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024,
        (b.th3 : ℝ) / 1024, (b.th4 : ℝ) / 1024]
    have hbθ : bj ⬝ᵥ θ = (xQ : ℝ) / 1024 := by
      have h0 := hbjV 0; have h1 := hbjV 1; have h2 := hbjV 2; have h3 := hbjV 3; have h4 := hbjV 4
      simp only [Vec5.toFin] at h0 h1 h2 h3 h4
      simp [bj, θ, xQ, dotProduct, Fin.sum_univ_five, ← h0, ← h1, ← h2, ← h3, ← h4]
      ring
    have hdist : distInt (bj ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
      rw [hbθ]; exact distInt_int_div_nat xQ (by decide)
    let w2 : ℤ := dot5 bjV ⟨dot5 adj.r0 bjV, dot5 adj.r1 bjV, dot5 adj.r2 bjV,
      dot5 adj.r3 bjV, dot5 adj.r4 bjV⟩
    have hw2_eq : (w2.natAbs : ℝ) = bj ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj) := by
      have hw_int : (w2.natAbs : ℤ) = w2 := Int.natAbs_of_nonneg hw_nn
      have hw_mat : w2 = bjV.toFin ⬝ᵥ (adj.toMat *ᵥ bjV.toFin) := by
        dsimp [w2]
        rw [dot5_eq, dot5_eq, dot5_eq, dot5_eq, dot5_eq, dot5_eq]
        congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Mat5x5.toMat, Vec5.toFin]
      have hbj_eq : vecIntToReal bjV.toFin = bj := by ext i; dsimp [vecIntToReal, bj]; rw [hbjV i]
      rw [← hbj_eq, ← vecIntToReal_mulVec, vecIntToReal_dot, ← hw_mat, ← Int.cast_natCast, hw_int]
    have hcs := hg.cauchy_schwarz bj η
    rw [← hw2_eq] at hcs
    have hdG_ge : 1 ≤ dG := by have := hg.hdG_pos; omega
    exact ball_col_margin_bound hdG_ge hrnum hrden hdist h5' rfl hη hcs hineq

lemma checkBall4_sound {B : Mat4x6} {dG : Nat} {adj : Mat4x4} {b : Ball4}
    (hg : ValidGram 4 B.toMat (gram4 B).toMat adj.toMat (dG : ℤ))
    (hb : checkBall4 B dG adj b = true) :
    1 ≤ b.rnum ∧ 1 ≤ b.rden ∧
    ∀ η : Fin 4 → ℝ,
      η ⬝ᵥ (matIntToReal (gram4 B).toMat *ᵥ η) ≤ (b.rnum : ℝ) / (b.rden : ℝ) →
      ∀ j : Fin 6,
        let bj : Fin 4 → ℝ := fun i ↦ (B.toMat i j : ℝ)
        let θ : Fin 4 → ℝ :=
          ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024, (b.th3 : ℝ) / 1024]
        |bj ⬝ᵥ η| ≤ distInt (bj ⬝ᵥ θ) - 1 / 5 := by
  simp only [checkBall4, Bool.and_eq_true, nat_ble_iff] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨hrnum, hrden⟩, _⟩, _⟩, _⟩, _⟩, hall⟩
  refine ⟨hrnum, hrden, fun η hη j ↦ ?_⟩
  have hj_mem : j.val ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> [simp; simp; simp; simp; simp; simp; omega]
  have hcol := List.all_eq_true.mp hall j.val hj_mem
  let bjV : Vec4 := ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val⟩
  have hbjV : ∀ i : Fin 4, bjV.toFin i = B.toMat i j := by
    intro i; fin_cases i <;> fin_cases j <;> rfl
  let xQ : ℤ := bjV.a0 * (b.th0 : ℤ) + bjV.a1 * (b.th1 : ℤ) + bjV.a2 * (b.th2 : ℤ) +
    bjV.a3 * (b.th3 : ℤ)
  let rem := intModNat xQ 1024
  let dQ := if rem ≤ 1024 - rem then rem else 1024 - rem
  change (if 5 * dQ ≤ 1024 then false else _) = true at hcol
  by_cases h5 : 5 * dQ ≤ 1024
  · rw [ite_prop_true h5] at hcol; cases hcol
  · rw [ite_prop_false h5, Bool.and_eq_true, intNonneg_eq_true, nat_ble_iff] at hcol
    rcases hcol with ⟨hw_nn, hineq⟩
    have h5' : 1024 < 5 * dQ := by omega
    let bj : Fin 4 → ℝ := fun i ↦ (B.toMat i j : ℝ)
    let θ : Fin 4 → ℝ :=
      ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024, (b.th3 : ℝ) / 1024]
    have hbθ : bj ⬝ᵥ θ = (xQ : ℝ) / 1024 := by
      have h0 := hbjV 0; have h1 := hbjV 1; have h2 := hbjV 2; have h3 := hbjV 3
      simp only [Vec4.toFin] at h0 h1 h2 h3
      simp [bj, θ, xQ, dotProduct, Fin.sum_univ_four, ← h0, ← h1, ← h2, ← h3]
      ring
    have hdist : distInt (bj ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
      rw [hbθ]; exact distInt_int_div_nat xQ (by decide)
    let w2 : ℤ := dot4 bjV ⟨dot4 adj.r0 bjV, dot4 adj.r1 bjV, dot4 adj.r2 bjV, dot4 adj.r3 bjV⟩
    have hw2_eq : (w2.natAbs : ℝ) = bj ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj) := by
      have hw_int : (w2.natAbs : ℤ) = w2 := Int.natAbs_of_nonneg hw_nn
      have hw_mat : w2 = bjV.toFin ⬝ᵥ (adj.toMat *ᵥ bjV.toFin) := by
        dsimp [w2]
        rw [dot4_eq, dot4_eq, dot4_eq, dot4_eq, dot4_eq]
        congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Mat4x4.toMat, Vec4.toFin]
      have hbj_eq : vecIntToReal bjV.toFin = bj := by ext i; dsimp [vecIntToReal, bj]; rw [hbjV i]
      rw [← hbj_eq, ← vecIntToReal_mulVec, vecIntToReal_dot, ← hw_mat, ← Int.cast_natCast, hw_int]
    have hcs := hg.cauchy_schwarz bj η
    rw [← hw2_eq] at hcs
    have hdG_ge : 1 ≤ dG := by have := hg.hdG_pos; omega
    exact ball_col_margin_bound hdG_ge hrnum hrden hdist h5' rfl hη hcs hineq

lemma checkBall3_sound {B : Mat3x6} {dG : Nat} {adj : Mat3x3} {b : Ball3}
    (hg : ValidGram 3 B.toMat (gram3 B).toMat adj.toMat (dG : ℤ))
    (hb : checkBall3 B dG adj b = true) :
    1 ≤ b.rnum ∧ 1 ≤ b.rden ∧
    ∀ η : Fin 3 → ℝ,
      η ⬝ᵥ (matIntToReal (gram3 B).toMat *ᵥ η) ≤ (b.rnum : ℝ) / (b.rden : ℝ) →
      ∀ j : Fin 6,
        let bj : Fin 3 → ℝ := fun i ↦ (B.toMat i j : ℝ)
        let θ : Fin 3 → ℝ := ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024]
        |bj ⬝ᵥ η| ≤ distInt (bj ⬝ᵥ θ) - 1 / 5 := by
  simp only [checkBall3, Bool.and_eq_true, nat_ble_iff] at hb
  rcases hb with ⟨⟨⟨⟨⟨hrnum, hrden⟩, _⟩, _⟩, _⟩, hall⟩
  refine ⟨hrnum, hrden, fun η hη j ↦ ?_⟩
  have hj_mem : j.val ∈ ([0, 1, 2, 3, 4, 5] : List Nat) := by
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> [simp; simp; simp; simp; simp; simp; omega]
  have hcol := List.all_eq_true.mp hall j.val hj_mem
  let bjV : Vec3 := ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val⟩
  have hbjV : ∀ i : Fin 3, bjV.toFin i = B.toMat i j := by
    intro i; fin_cases i <;> fin_cases j <;> rfl
  let xQ : ℤ := bjV.a0 * (b.th0 : ℤ) + bjV.a1 * (b.th1 : ℤ) + bjV.a2 * (b.th2 : ℤ)
  let rem := intModNat xQ 1024
  let dQ := if rem ≤ 1024 - rem then rem else 1024 - rem
  change (if 5 * dQ ≤ 1024 then false else _) = true at hcol
  by_cases h5 : 5 * dQ ≤ 1024
  · rw [ite_prop_true h5] at hcol; cases hcol
  · rw [ite_prop_false h5, Bool.and_eq_true, intNonneg_eq_true, nat_ble_iff] at hcol
    rcases hcol with ⟨hw_nn, hineq⟩
    have h5' : 1024 < 5 * dQ := by omega
    let bj : Fin 3 → ℝ := fun i ↦ (B.toMat i j : ℝ)
    let θ : Fin 3 → ℝ := ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024]
    have hbθ : bj ⬝ᵥ θ = (xQ : ℝ) / 1024 := by
      have h0 := hbjV 0; have h1 := hbjV 1; have h2 := hbjV 2
      simp only [Vec3.toFin] at h0 h1 h2
      simp [bj, θ, xQ, dotProduct, Fin.sum_univ_three, ← h0, ← h1, ← h2]
      ring
    have hdist : distInt (bj ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
      rw [hbθ]; exact distInt_int_div_nat xQ (by decide)
    let w2 : ℤ := dot3 bjV ⟨dot3 adj.r0 bjV, dot3 adj.r1 bjV, dot3 adj.r2 bjV⟩
    have hw2_eq : (w2.natAbs : ℝ) = bj ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj) := by
      have hw_int : (w2.natAbs : ℤ) = w2 := Int.natAbs_of_nonneg hw_nn
      have hw_mat : w2 = bjV.toFin ⬝ᵥ (adj.toMat *ᵥ bjV.toFin) := by
        dsimp [w2]
        rw [dot3_eq, dot3_eq, dot3_eq, dot3_eq]
        congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Mat3x3.toMat, Vec3.toFin]
      have hbj_eq : vecIntToReal bjV.toFin = bj := by ext i; dsimp [vecIntToReal, bj]; rw [hbjV i]
      rw [← hbj_eq, ← vecIntToReal_mulVec, vecIntToReal_dot, ← hw_mat, ← Int.cast_natCast, hw_int]
    have hcs := hg.cauchy_schwarz bj η
    rw [← hw2_eq] at hcs
    have hdG_ge : 1 ≤ dG := by have := hg.hdG_pos; omega
    exact ball_col_margin_bound hdG_ge hrnum hrden hdist h5' rfl hη hcs hineq

private lemma nat_mod_1024_eq_intModNat_of_cong {S : ℤ} {M : ℕ}
    (hcong : (M : ℤ) % 1024 = S % 1024) :
    M % 1024 = intModNat S 1024 := by
  have h1 : ((intModNat S 1024 : ℕ) : ℤ) = S % 1024 := intModNat_eq_emod S (by omega)
  have h2 : ((M % 1024 : ℕ) : ℤ) = (M : ℤ) % 1024 := by norm_cast
  have h3 : ((M % 1024 : ℕ) : ℤ) = ((intModNat S 1024 : ℕ) : ℤ) := by rw [h2, h1, hcong]
  exact_mod_cast h3

lemma killedByBalls5_sound
    {B : Mat5x6} {dG : Nat} {adj : Mat5x5}
    (hg : ValidGram 5 B.toMat (gram5 B).toMat adj.toMat (dG : ℤ))
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 5) ℤ}
    {R : Matrix (Fin 5) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    {c : Fin 5 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    (hmin : ∀ c' : Fin 5 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    {c0b c1b c2b c3b c4b : Nat}
    (h0 : inZBSmall c0b = true ∧ zbToInt c0b = c 0)
    (h1 : inZBSmall c1b = true ∧ zbToInt c1b = c 1)
    (h2 : inZBSmall c2b = true ∧ zbToInt c2b = c 2)
    (h3 : inZBSmall c3b = true ∧ zbToInt c3b = c 3)
    (h4 : inZBSmall c4b = true ∧ zbToInt c4b = c 4) :
    ∀ {balls : List Ball5},
      (∀ b ∈ balls, checkBall5 B dG adj b = true) →
      killedByBalls5 (Nat.mod c0b 1024) (Nat.mod c1b 1024) (Nat.mod c2b 1024)
        (Nat.mod c3b 1024) (Nat.mod c4b 1024) qNat
        (balls.map fun b ↦
          FastBall5.mk b.th0 b.th1 b.th2 b.th3 b.th4
            (1048576 * (9 * b.rnum)) (9 * dG * b.rden) (1048576 * (7 * dG * b.rden))) = true →
      ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)
  | [], _, hk => by simp [killedByBalls5] at hk
  | b :: bs, hballs, hk => by
    simp only [List.map_cons, killedByBalls5, forceNat_eq] at hk
    let dot := Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.mod c0b 1024) b.th0) (Nat.mul (Nat.mod c1b 1024) b.th1))
      (Nat.mul (Nat.mod c2b 1024) b.th2)) (Nat.mul (Nat.mod c3b 1024) b.th3))
      (Nat.mul (Nat.mod c4b 1024) b.th4)) 1024
    let dQ := if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot
    cases hhit : Nat.ble (Nat.add (Nat.mul (9 * dG * b.rden) (Nat.mul dQ dQ))
        (1048576 * (7 * dG * b.rden))) (Nat.mul qNat (1048576 * (9 * b.rnum)))
    · change (if Nat.ble (Nat.add (Nat.mul (9 * dG * b.rden) (Nat.mul dQ dQ))
          (1048576 * (7 * dG * b.rden))) (Nat.mul qNat (1048576 * (9 * b.rnum))) = true
        then true else _) = true at hk
      rw [ite_bool_false hhit] at hk
      exact killedByBalls5_sound hg hu hAR hc_prim hq_pos hAc hq_eq hmin h0 h1 h2 h3 h4
        (fun b' hb' ↦ hballs b' (List.mem_cons_of_mem _ hb')) hk
    · have hb_ok := hballs b List.mem_cons_self
      rcases checkBall5_sound hg hb_ok with ⟨hrnum, hrden, hb_cols⟩
      let θ : Fin 5 → ℝ :=
        ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024,
          (b.th3 : ℝ) / 1024, (b.th4 : ℝ) / 1024]
      rcases hg.exists_approx_d5 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq hmin θ with
        ⟨φ, z, _, hη_bd⟩
      apply exists_fifth_point_of_col_bounds hu θ φ z
      apply hb_cols
      let S : ℤ := c 0 * (b.th0 : ℤ) + c 1 * (b.th1 : ℤ) + c 2 * (b.th2 : ℤ) +
        c 3 * (b.th3 : ℤ) + c 4 * (b.th4 : ℤ)
      have hcθ : vecIntToReal c ⬝ᵥ θ = (S : ℝ) / 1024 := by
        simp [θ, vecIntToReal, S, dotProduct, Fin.sum_univ_five]
        ring
      have hdot_eq : dot = intModNat S 1024 := by
        change _ % 1024 = _
        simp only [nat_add_eq, nat_mul_eq]
        apply nat_mod_1024_eq_intModNat_of_cong
        simp only [Nat.cast_add, Nat.cast_mul]
        have hm0 := zb_natMod_1024_eq c0b; rw [h0.2] at hm0
        have hm1 := zb_natMod_1024_eq c1b; rw [h1.2] at hm1
        have hm2 := zb_natMod_1024_eq c2b; rw [h2.2] at hm2
        have hm3 := zb_natMod_1024_eq c3b; rw [h3.2] at hm3
        have hm4 := zb_natMod_1024_eq c4b; rw [h4.2] at hm4
        rw [hm0, hm1, hm2, hm3, hm4]
        exact int_sum5_mod 1024 (c 0) (c 1) (c 2) (c 3) (c 4) _ _ _ _ _
      have hdQ_eq : dQ = (if intModNat S 1024 ≤ 1024 - intModNat S 1024
          then intModNat S 1024 else 1024 - intModNat S 1024) := by
        change (if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot) = _
        rw [ite_ble_sub, hdot_eq]
      have hdist : distInt (vecIntToReal c ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
        rw [hcθ, hdQ_eq]; exact distInt_int_div_nat S (by decide)
      have hineq : 9 * dG * b.rden * (dQ * dQ) + 7 * dG * b.rden * 1048576 ≤
          qNat * (9 * b.rnum * 1048576) := by
        have h := nat_ble_iff.mp hhit
        simp only [nat_add_eq, nat_mul_eq] at h
        nlinarith
      have hineqR : (9 : ℝ) * (dG : ℝ) * (b.rden : ℝ) * ((dQ : ℝ) * (dQ : ℝ)) +
          7 * (dG : ℝ) * (b.rden : ℝ) * 1048576 ≤
          (qNat : ℝ) * (9 * (b.rnum : ℝ) * 1048576) := by exact_mod_cast hineq
      have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
      have hrdenR : (0 : ℝ) < (b.rden : ℝ) := by exact_mod_cast hrden
      have hcap : ((distInt (vecIntToReal c ⬝ᵥ θ)) ^ 2 + 7 / 9) * ((dG : ℝ) / (qNat : ℝ)) ≤
          (b.rnum : ℝ) / (b.rden : ℝ) := by
        rw [hdist, le_div_iff₀ hrdenR]
        have h1 : (((dQ : ℝ) / 1024) ^ 2 + 7 / 9) * ((dG : ℝ) / (qNat : ℝ)) * (b.rden : ℝ) *
            (9 * 1048576 * (qNat : ℝ)) =
            9 * (dG : ℝ) * (b.rden : ℝ) * ((dQ : ℝ) * (dQ : ℝ)) +
            7 * (dG : ℝ) * (b.rden : ℝ) * 1048576 := by
          field_simp [ne_of_gt hqR]; ring
        have h2 : (b.rnum : ℝ) * (9 * 1048576 * (qNat : ℝ)) =
            (qNat : ℝ) * (9 * (b.rnum : ℝ) * 1048576) := by ring
        have hpos_f : (0 : ℝ) < 9 * 1048576 * (qNat : ℝ) := by positivity
        exact le_of_mul_le_mul_right (by linarith) hpos_f
      exact hη_bd.trans hcap

lemma killedByBalls4_sound
    {B : Mat4x6} {dG : Nat} {adj : Mat4x4} {Mw : Mat4x4}
    (hg : ValidGram 4 B.toMat (gram4 B).toMat adj.toMat (dG : ℤ))
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 4) ℤ}
    {R : Matrix (Fin 4) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    {cSub cOrig : Fin 4 → ℤ} {qNat : Nat}
    (hcOrig_eq : Mw.toMat *ᵥ cSub = cOrig)
    (hc_prim : IsPrimitiveIntVec cOrig) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ cOrig = 0) (hq_eq : cOrig ⬝ᵥ (adj.toMat *ᵥ cOrig) = (qNat : ℤ))
    (hmin : ∀ c' : Fin 4 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    {c0b c1b c2b c3b : Nat}
    (h0 : inZBSmall c0b = true ∧ zbToInt c0b = cSub 0)
    (h1 : inZBSmall c1b = true ∧ zbToInt c1b = cSub 1)
    (h2 : inZBSmall c2b = true ∧ zbToInt c2b = cSub 2)
    (h3 : inZBSmall c3b = true ∧ zbToInt c3b = cSub 3) :
    ∀ {balls : List Ball4},
      (∀ b ∈ balls, checkBall4 B dG adj b = true) →
      killedByBalls4 (Nat.mod c0b 1024) (Nat.mod c1b 1024) (Nat.mod c2b 1024)
        (Nat.mod c3b 1024) qNat
        (balls.map fun b ↦
          let thV : Vec4 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int), (b.th3 : Int)⟩
          let col0 := Vec4.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0 Mw.r3.a0
          let col1 := Vec4.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1 Mw.r3.a1
          let col2 := Vec4.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2 Mw.r3.a2
          let col3 := Vec4.mk Mw.r0.a3 Mw.r1.a3 Mw.r2.a3 Mw.r3.a3
          FastBall4.mk
            (intModNat (dot4 col0 thV) 1024) (intModNat (dot4 col1 thV) 1024)
            (intModNat (dot4 col2 thV) 1024) (intModNat (dot4 col3 thV) 1024)
            (1048576 * (3 * b.rnum)) (3 * dG * b.rden) (1048576 * (dG * b.rden))) = true →
      ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)
  | [], _, hk => by simp [killedByBalls4] at hk
  | b :: bs, hballs, hk => by
    simp only [List.map_cons, killedByBalls4, forceNat_eq] at hk
    let thV : Vec4 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int), (b.th3 : Int)⟩
    let col0 := Vec4.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0 Mw.r3.a0
    let col1 := Vec4.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1 Mw.r3.a1
    let col2 := Vec4.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2 Mw.r3.a2
    let col3 := Vec4.mk Mw.r0.a3 Mw.r1.a3 Mw.r2.a3 Mw.r3.a3
    let t0 := intModNat (dot4 col0 thV) 1024
    let t1 := intModNat (dot4 col1 thV) 1024
    let t2 := intModNat (dot4 col2 thV) 1024
    let t3 := intModNat (dot4 col3 thV) 1024
    let dot := Nat.mod (Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.mod c0b 1024) t0) (Nat.mul (Nat.mod c1b 1024) t1))
      (Nat.mul (Nat.mod c2b 1024) t2)) (Nat.mul (Nat.mod c3b 1024) t3)) 1024
    let dQ := if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot
    cases hhit : Nat.ble (Nat.add (Nat.mul (3 * dG * b.rden) (Nat.mul dQ dQ))
        (1048576 * (dG * b.rden))) (Nat.mul qNat (1048576 * (3 * b.rnum)))
    · change (if Nat.ble (Nat.add (Nat.mul (3 * dG * b.rden) (Nat.mul dQ dQ))
          (1048576 * (dG * b.rden))) (Nat.mul qNat (1048576 * (3 * b.rnum))) = true
        then true else _) = true at hk
      rw [ite_bool_false hhit] at hk
      exact killedByBalls4_sound hg hu hAR hcOrig_eq hc_prim hq_pos hAc hq_eq hmin h0 h1 h2 h3
        (fun b' hb' ↦ hballs b' (List.mem_cons_of_mem _ hb')) hk
    · have hb_ok := hballs b List.mem_cons_self
      rcases checkBall4_sound hg hb_ok with ⟨hrnum, hrden, hb_cols⟩
      let θ : Fin 4 → ℝ :=
        ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024, (b.th3 : ℝ) / 1024]
      rcases hg.exists_approx_d4 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq hmin θ with
        ⟨φ, z, _, hη_bd⟩
      apply exists_fifth_point_of_col_bounds hu θ φ z
      apply hb_cols
      let S : ℤ := cOrig 0 * (b.th0 : ℤ) + cOrig 1 * (b.th1 : ℤ) +
        cOrig 2 * (b.th2 : ℤ) + cOrig 3 * (b.th3 : ℤ)
      have hcθ : vecIntToReal cOrig ⬝ᵥ θ = (S : ℝ) / 1024 := by
        simp [θ, vecIntToReal, S, dotProduct, Fin.sum_univ_four]
        ring
      have hS_sub : S = cSub 0 * dot4 col0 thV + cSub 1 * dot4 col1 thV +
          cSub 2 * dot4 col2 thV + cSub 3 * dot4 col3 thV := by
        have horig : ∀ i : Fin 4, cOrig i = (Mw.toMat *ᵥ cSub) i := fun i ↦ by rw [hcOrig_eq]
        have he0 := horig 0; have he1 := horig 1; have he2 := horig 2; have he3 := horig 3
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat4x4.toMat, Vec4.toFin] at he0 he1 he2 he3
        dsimp [S, dot4, col0, col1, col2, col3, thV]
        rw [he0, he1, he2, he3]; ring
      have hdot_eq : dot = intModNat S 1024 := by
        change _ % 1024 = _
        simp only [nat_add_eq, nat_mul_eq]
        apply nat_mod_1024_eq_intModNat_of_cong
        simp only [Nat.cast_add, Nat.cast_mul]
        have hm0 := zb_natMod_1024_eq c0b; rw [h0.2] at hm0
        have hm1 := zb_natMod_1024_eq c1b; rw [h1.2] at hm1
        have hm2 := zb_natMod_1024_eq c2b; rw [h2.2] at hm2
        have hm3 := zb_natMod_1024_eq c3b; rw [h3.2] at hm3
        have ht0 : (t0 : ℤ) = dot4 col0 thV % 1024 := intModNat_eq_emod _ (by decide)
        have ht1 : (t1 : ℤ) = dot4 col1 thV % 1024 := intModNat_eq_emod _ (by decide)
        have ht2 : (t2 : ℤ) = dot4 col2 thV % 1024 := intModNat_eq_emod _ (by decide)
        have ht3 : (t3 : ℤ) = dot4 col3 thV % 1024 := intModNat_eq_emod _ (by decide)
        rw [hm0, hm1, hm2, hm3, ht0, ht1, ht2, ht3, hS_sub]
        exact int_sum4_mod_both 1024 (cSub 0) (cSub 1) (cSub 2) (cSub 3) _ _ _ _
      have hdQ_eq : dQ = (if intModNat S 1024 ≤ 1024 - intModNat S 1024
          then intModNat S 1024 else 1024 - intModNat S 1024) := by
        change (if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot) = _
        rw [ite_ble_sub, hdot_eq]
      have hdist : distInt (vecIntToReal cOrig ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
        rw [hcθ, hdQ_eq]; exact distInt_int_div_nat S (by decide)
      have hineq : 3 * dG * b.rden * (dQ * dQ) + dG * b.rden * 1048576 ≤
          qNat * (3 * b.rnum * 1048576) := by
        have h := nat_ble_iff.mp hhit
        simp only [nat_add_eq, nat_mul_eq] at h
        nlinarith
      have hineqR : (3 : ℝ) * (dG : ℝ) * (b.rden : ℝ) * ((dQ : ℝ) * (dQ : ℝ)) +
          (dG : ℝ) * (b.rden : ℝ) * 1048576 ≤
          (qNat : ℝ) * (3 * (b.rnum : ℝ) * 1048576) := by exact_mod_cast hineq
      have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
      have hrdenR : (0 : ℝ) < (b.rden : ℝ) := by exact_mod_cast hrden
      have hcap : ((distInt (vecIntToReal cOrig ⬝ᵥ θ)) ^ 2 + 1 / 3) * ((dG : ℝ) / (qNat : ℝ)) ≤
          (b.rnum : ℝ) / (b.rden : ℝ) := by
        rw [hdist, le_div_iff₀ hrdenR]
        have h1 : (((dQ : ℝ) / 1024) ^ 2 + 1 / 3) * ((dG : ℝ) / (qNat : ℝ)) * (b.rden : ℝ) *
            (3 * 1048576 * (qNat : ℝ)) =
            3 * (dG : ℝ) * (b.rden : ℝ) * ((dQ : ℝ) * (dQ : ℝ)) +
            (dG : ℝ) * (b.rden : ℝ) * 1048576 := by
          field_simp [ne_of_gt hqR]; ring
        have h2 : (b.rnum : ℝ) * (3 * 1048576 * (qNat : ℝ)) =
            (qNat : ℝ) * (3 * (b.rnum : ℝ) * 1048576) := by ring
        have hpos_f : (0 : ℝ) < 3 * 1048576 * (qNat : ℝ) := by positivity
        exact le_of_mul_le_mul_right (by linarith) hpos_f
      exact hη_bd.trans hcap

lemma killedByBalls3_sound
    {B : Mat3x6} {dG : Nat} {adj : Mat3x3} {Mw : Mat3x3}
    (hg : ValidGram 3 B.toMat (gram3 B).toMat adj.toMat (dG : ℤ))
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    {R : Matrix (Fin 3) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    {cSub cOrig : Fin 3 → ℤ} {qNat : Nat}
    (hcOrig_eq : Mw.toMat *ᵥ cSub = cOrig)
    (hc_prim : IsPrimitiveIntVec cOrig) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ cOrig = 0) (hq_eq : cOrig ⬝ᵥ (adj.toMat *ᵥ cOrig) = (qNat : ℤ))
    {c0b c1b c2b : Nat}
    (h0 : inZBSmall c0b = true ∧ zbToInt c0b = cSub 0)
    (h1 : inZBSmall c1b = true ∧ zbToInt c1b = cSub 1)
    (h2 : inZBSmall c2b = true ∧ zbToInt c2b = cSub 2) :
    ∀ {balls : List Ball3},
      (∀ b ∈ balls, checkBall3 B dG adj b = true) →
      killedByBalls3 (Nat.mod c0b 1024) (Nat.mod c1b 1024) (Nat.mod c2b 1024) qNat
        (balls.map fun b ↦
          let thV : Vec3 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int)⟩
          let col0 := Vec3.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0
          let col1 := Vec3.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1
          let col2 := Vec3.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2
          FastBall3.mk
            (intModNat (dot3 col0 thV) 1024) (intModNat (dot3 col1 thV) 1024)
            (intModNat (dot3 col2 thV) 1024)
            (1048576 * (3 * b.rnum)) (3 * dG * b.rden) 0) = true →
      ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)
  | [], _, hk => by simp [killedByBalls3] at hk
  | b :: bs, hballs, hk => by
    simp only [List.map_cons, killedByBalls3, forceNat_eq] at hk
    let thV : Vec3 := ⟨(b.th0 : Int), (b.th1 : Int), (b.th2 : Int)⟩
    let col0 := Vec3.mk Mw.r0.a0 Mw.r1.a0 Mw.r2.a0
    let col1 := Vec3.mk Mw.r0.a1 Mw.r1.a1 Mw.r2.a1
    let col2 := Vec3.mk Mw.r0.a2 Mw.r1.a2 Mw.r2.a2
    let t0 := intModNat (dot3 col0 thV) 1024
    let t1 := intModNat (dot3 col1 thV) 1024
    let t2 := intModNat (dot3 col2 thV) 1024
    let dot := Nat.mod (Nat.add (Nat.add
      (Nat.mul (Nat.mod c0b 1024) t0) (Nat.mul (Nat.mod c1b 1024) t1))
      (Nat.mul (Nat.mod c2b 1024) t2)) 1024
    let dQ := if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot
    cases hhit : Nat.ble (Nat.add (Nat.mul (3 * dG * b.rden) (Nat.mul dQ dQ)) 0)
        (Nat.mul qNat (1048576 * (3 * b.rnum)))
    · change (if Nat.ble (Nat.add (Nat.mul (3 * dG * b.rden) (Nat.mul dQ dQ)) 0)
          (Nat.mul qNat (1048576 * (3 * b.rnum))) = true
        then true else _) = true at hk
      rw [ite_bool_false hhit] at hk
      exact killedByBalls3_sound hg hu hAR hcOrig_eq hc_prim hq_pos hAc hq_eq h0 h1 h2
        (fun b' hb' ↦ hballs b' (List.mem_cons_of_mem _ hb')) hk
    · have hb_ok := hballs b List.mem_cons_self
      rcases checkBall3_sound hg hb_ok with ⟨hrnum, hrden, hb_cols⟩
      let θ : Fin 3 → ℝ := ![(b.th0 : ℝ) / 1024, (b.th1 : ℝ) / 1024, (b.th2 : ℝ) / 1024]
      rcases hg.exists_approx_d3 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq θ with
        ⟨φ, z, _, hη_bd⟩
      apply exists_fifth_point_of_col_bounds hu θ φ z
      apply hb_cols
      let S : ℤ := cOrig 0 * (b.th0 : ℤ) + cOrig 1 * (b.th1 : ℤ) + cOrig 2 * (b.th2 : ℤ)
      have hcθ : vecIntToReal cOrig ⬝ᵥ θ = (S : ℝ) / 1024 := by
        simp [θ, vecIntToReal, S, dotProduct, Fin.sum_univ_three]
        ring
      have hS_sub : S = cSub 0 * dot3 col0 thV + cSub 1 * dot3 col1 thV +
          cSub 2 * dot3 col2 thV := by
        have horig : ∀ i : Fin 3, cOrig i = (Mw.toMat *ᵥ cSub) i := fun i ↦ by rw [hcOrig_eq]
        have he0 := horig 0; have he1 := horig 1; have he2 := horig 2
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mat3x3.toMat, Vec3.toFin] at he0 he1 he2
        dsimp [S, dot3, col0, col1, col2, thV]
        rw [he0, he1, he2]; ring
      have hdot_eq : dot = intModNat S 1024 := by
        change _ % 1024 = _
        simp only [nat_add_eq, nat_mul_eq]
        apply nat_mod_1024_eq_intModNat_of_cong
        simp only [Nat.cast_add, Nat.cast_mul]
        have hm0 := zb_natMod_1024_eq c0b; rw [h0.2] at hm0
        have hm1 := zb_natMod_1024_eq c1b; rw [h1.2] at hm1
        have hm2 := zb_natMod_1024_eq c2b; rw [h2.2] at hm2
        have ht0 : (t0 : ℤ) = dot3 col0 thV % 1024 := intModNat_eq_emod _ (by decide)
        have ht1 : (t1 : ℤ) = dot3 col1 thV % 1024 := intModNat_eq_emod _ (by decide)
        have ht2 : (t2 : ℤ) = dot3 col2 thV % 1024 := intModNat_eq_emod _ (by decide)
        rw [hm0, hm1, hm2, ht0, ht1, ht2, hS_sub]
        exact int_sum3_mod_both 1024 (cSub 0) (cSub 1) (cSub 2) _ _ _
      have hdQ_eq : dQ = (if intModNat S 1024 ≤ 1024 - intModNat S 1024
          then intModNat S 1024 else 1024 - intModNat S 1024) := by
        change (if Nat.ble dot (Nat.sub 1024 dot) then dot else Nat.sub 1024 dot) = _
        rw [ite_ble_sub, hdot_eq]
      have hdist : distInt (vecIntToReal cOrig ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
        rw [hcθ, hdQ_eq]; exact distInt_int_div_nat S (by decide)
      have hineq : 3 * dG * b.rden * (dQ * dQ) ≤ qNat * (3 * b.rnum * 1048576) := by
        have h := nat_ble_iff.mp hhit
        simp only [nat_add_eq, nat_mul_eq, add_zero] at h
        nlinarith
      have hineqR : (3 : ℝ) * (dG : ℝ) * (b.rden : ℝ) * ((dQ : ℝ) * (dQ : ℝ)) ≤
          (qNat : ℝ) * (3 * (b.rnum : ℝ) * 1048576) := by exact_mod_cast hineq
      have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
      have hrdenR : (0 : ℝ) < (b.rden : ℝ) := by exact_mod_cast hrden
      have hcap : (distInt (vecIntToReal cOrig ⬝ᵥ θ)) ^ 2 * ((dG : ℝ) / (qNat : ℝ)) ≤
          (b.rnum : ℝ) / (b.rden : ℝ) := by
        rw [hdist, le_div_iff₀ hrdenR]
        have h1 : ((dQ : ℝ) / 1024) ^ 2 * ((dG : ℝ) / (qNat : ℝ)) * (b.rden : ℝ) *
            (3 * 1048576 * (qNat : ℝ)) =
            3 * (dG : ℝ) * (b.rden : ℝ) * ((dQ : ℝ) * (dQ : ℝ)) := by
          field_simp [ne_of_gt hqR]; ring
        have h2 : (b.rnum : ℝ) * (3 * 1048576 * (qNat : ℝ)) =
            (qNat : ℝ) * (3 * (b.rnum : ℝ) * 1048576) := by ring
        have hpos_f : (0 : ℝ) < 3 * 1048576 * (qNat : ℝ) := by positivity
        exact le_of_mul_le_mul_right (by linarith) hpos_f
      exact hη_bd.trans hcap

/-! #### Column-Context Specs (`buildMat{5,4,3}x6Cols`) & Lifted Witness Soundness -/

def Col5Spec (B : Matrix (Fin 5) (Fin 6) ℤ) (adj : Matrix (Fin 5) (Fin 5) ℤ)
    (bm5 bmQ bzb vjMB : Mat5x6Cols) (wj : Fin 6 → Nat) : Prop :=
  ∀ j : Fin 6,
    let bj : Fin 5 → ℤ := fun i ↦ B i j
    let vj : Fin 5 → ℤ := adj *ᵥ bj
    let c5 := bm5.col j.val
    let cq := bmQ.col j.val
    let cz := bzb.col j.val
    let cv := vjMB.col j.val
    c5 = ⟨intModNat (bj 0) 5, intModNat (bj 1) 5, intModNat (bj 2) 5,
          intModNat (bj 3) 5, intModNat (bj 4) 5⟩ ∧
    cq = ⟨intModNat (bj 0) 1024, intModNat (bj 1) 1024, intModNat (bj 2) 1024,
          intModNat (bj 3) 1024, intModNat (bj 4) 1024⟩ ∧
    (inZBSmall cz.r0 = true ∧ zbToInt cz.r0 = bj 0) ∧
    (inZBSmall cz.r1 = true ∧ zbToInt cz.r1 = bj 1) ∧
    (inZBSmall cz.r2 = true ∧ zbToInt cz.r2 = bj 2) ∧
    (inZBSmall cz.r3 = true ∧ zbToInt cz.r3 = bj 3) ∧
    (inZBSmall cz.r4 = true ∧ zbToInt cz.r4 = bj 4) ∧
    (|mbToInt cv.r0| ≤ 10000000 ∧ mbToInt cv.r0 = vj 0) ∧
    (|mbToInt cv.r1| ≤ 10000000 ∧ mbToInt cv.r1 = vj 1) ∧
    (|mbToInt cv.r2| ≤ 10000000 ∧ mbToInt cv.r2 = vj 2) ∧
    (|mbToInt cv.r3| ≤ 10000000 ∧ mbToInt cv.r3 = vj 3) ∧
    (|mbToInt cv.r4| ≤ 10000000 ∧ mbToInt cv.r4 = vj 4) ∧
    ((wj j : ℤ) = bj ⬝ᵥ vj)

def Col4Spec (B : Matrix (Fin 4) (Fin 6) ℤ) (adj : Matrix (Fin 4) (Fin 4) ℤ)
    (bm5 bmQ bzb vjMB : Mat4x6Cols) (wj : Fin 6 → Nat) : Prop :=
  ∀ j : Fin 6,
    let bj : Fin 4 → ℤ := fun i ↦ B i j
    let vj : Fin 4 → ℤ := adj *ᵥ bj
    let c5 := bm5.col j.val
    let cq := bmQ.col j.val
    let cz := bzb.col j.val
    let cv := vjMB.col j.val
    c5 = ⟨intModNat (bj 0) 5, intModNat (bj 1) 5, intModNat (bj 2) 5, intModNat (bj 3) 5⟩ ∧
    cq = ⟨intModNat (bj 0) 1024, intModNat (bj 1) 1024, intModNat (bj 2) 1024,
          intModNat (bj 3) 1024⟩ ∧
    (inZBSmall cz.r0 = true ∧ zbToInt cz.r0 = bj 0) ∧
    (inZBSmall cz.r1 = true ∧ zbToInt cz.r1 = bj 1) ∧
    (inZBSmall cz.r2 = true ∧ zbToInt cz.r2 = bj 2) ∧
    (inZBSmall cz.r3 = true ∧ zbToInt cz.r3 = bj 3) ∧
    (|mbToInt cv.r0| ≤ 10000000 ∧ mbToInt cv.r0 = vj 0) ∧
    (|mbToInt cv.r1| ≤ 10000000 ∧ mbToInt cv.r1 = vj 1) ∧
    (|mbToInt cv.r2| ≤ 10000000 ∧ mbToInt cv.r2 = vj 2) ∧
    (|mbToInt cv.r3| ≤ 10000000 ∧ mbToInt cv.r3 = vj 3) ∧
    ((wj j : ℤ) = bj ⬝ᵥ vj)

def Col3Spec (B : Matrix (Fin 3) (Fin 6) ℤ) (adj : Matrix (Fin 3) (Fin 3) ℤ)
    (bm5 bzb vjMB : Mat3x6Cols) : Prop :=
  ∀ j : Fin 6,
    let bj : Fin 3 → ℤ := fun i ↦ B i j
    let vj : Fin 3 → ℤ := adj *ᵥ bj
    let c5 := bm5.col j.val
    let cz := bzb.col j.val
    let cv := vjMB.col j.val
    c5 = ⟨intModNat (bj 0) 5, intModNat (bj 1) 5, intModNat (bj 2) 5⟩ ∧
    (inZBSmall cz.r0 = true ∧ zbToInt cz.r0 = bj 0) ∧
    (inZBSmall cz.r1 = true ∧ zbToInt cz.r1 = bj 1) ∧
    (inZBSmall cz.r2 = true ∧ zbToInt cz.r2 = bj 2) ∧
    (|mbToInt cv.r0| ≤ 10000000 ∧ mbToInt cv.r0 = vj 0) ∧
    (|mbToInt cv.r1| ≤ 10000000 ∧ mbToInt cv.r1 = vj 1) ∧
    (|mbToInt cv.r2| ≤ 10000000 ∧ mbToInt cv.r2 = vj 2)

private lemma mkZB5_eq_some {b0 b1 b2 b3 b4 : Int} {c : Col5Nat}
    (h : (match intToZB b0, intToZB b1, intToZB b2, intToZB b3, intToZB b4 with
          | some x0, some x1, some x2, some x3, some x4 => some (Col5Nat.mk x0 x1 x2 x3 x4)
          | _, _, _, _, _ => none) = some c) :
    (inZBSmall c.r0 = true ∧ zbToInt c.r0 = b0) ∧
    (inZBSmall c.r1 = true ∧ zbToInt c.r1 = b1) ∧
    (inZBSmall c.r2 = true ∧ zbToInt c.r2 = b2) ∧
    (inZBSmall c.r3 = true ∧ zbToInt c.r3 = b3) ∧
    (inZBSmall c.r4 = true ∧ zbToInt c.r4 = b4) := by
  cases h0 : intToZB b0 <;> rw [h0] at h; · cases h
  cases h1 : intToZB b1 <;> rw [h1] at h; · cases h
  cases h2 : intToZB b2 <;> rw [h2] at h; · cases h
  cases h3 : intToZB b3 <;> rw [h3] at h; · cases h
  cases h4 : intToZB b4 <;> rw [h4] at h; · cases h
  injection h with hc; subst hc
  exact ⟨intToZB_eq_some h0, intToZB_eq_some h1, intToZB_eq_some h2,
    intToZB_eq_some h3, intToZB_eq_some h4⟩

private lemma mkVj5_eq_some {v0 v1 v2 v3 v4 : Int} {c : Col5Nat}
    (h : (match intToMB v0, intToMB v1, intToMB v2, intToMB v3, intToMB v4 with
          | some x0, some x1, some x2, some x3, some x4 => some (Col5Nat.mk x0 x1 x2 x3 x4)
          | _, _, _, _, _ => none) = some c) :
    (|mbToInt c.r0| ≤ 10000000 ∧ mbToInt c.r0 = v0) ∧
    (|mbToInt c.r1| ≤ 10000000 ∧ mbToInt c.r1 = v1) ∧
    (|mbToInt c.r2| ≤ 10000000 ∧ mbToInt c.r2 = v2) ∧
    (|mbToInt c.r3| ≤ 10000000 ∧ mbToInt c.r3 = v3) ∧
    (|mbToInt c.r4| ≤ 10000000 ∧ mbToInt c.r4 = v4) := by
  cases h0 : intToMB v0 <;> rw [h0] at h; · cases h
  cases h1 : intToMB v1 <;> rw [h1] at h; · cases h
  cases h2 : intToMB v2 <;> rw [h2] at h; · cases h
  cases h3 : intToMB v3 <;> rw [h3] at h; · cases h
  cases h4 : intToMB v4 <;> rw [h4] at h; · cases h
  injection h with hc; subst hc
  exact ⟨intToMB_eq_some h0, intToMB_eq_some h1, intToMB_eq_some h2,
    intToMB_eq_some h3, intToMB_eq_some h4⟩

lemma buildMat5x6Cols_spec {B : Mat5x6} {adj : Mat5x5}
    {bm5 bmQ bzb vjMB : Mat5x6Cols} {w0 w1 w2 w3 w4 w5 : Nat}
    (h : buildMat5x6Cols B adj = some (bm5, bmQ, bzb, vjMB, (w0, w1, w2, w3, w4, w5))) :
    Col5Spec B.toMat adj.toMat bm5 bmQ bzb vjMB ![w0, w1, w2, w3, w4, w5] := by
  unfold buildMat5x6Cols at h
  dsimp only at h
  split at h; · cases h
  rename_i hnn
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, intNonneg_eq_true] at hnn
  rcases hnn with ⟨⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, hn4⟩, hn5⟩
  split at h
  · rename_i bz0 bz1 bz2 bz3 bz4 bz5 vj0 vj1 vj2 vj3 vj4 vj5
      hbz0 hbz1 hbz2 hbz3 hbz4 hbz5 hvj0 hvj1 hvj2 hvj3 hvj4 hvj5
    injection h with htuple
    rcases Prod.mk.inj htuple with ⟨rfl, hrest1⟩
    rcases Prod.mk.inj hrest1 with ⟨rfl, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨rfl, hrest3⟩
    rcases Prod.mk.inj hrest3 with ⟨rfl, hw_eq⟩
    have hbz_s0 := mkZB5_eq_some hbz0; have hvj_s0 := mkVj5_eq_some hvj0
    have hbz_s1 := mkZB5_eq_some hbz1; have hvj_s1 := mkVj5_eq_some hvj1
    have hbz_s2 := mkZB5_eq_some hbz2; have hvj_s2 := mkVj5_eq_some hvj2
    have hbz_s3 := mkZB5_eq_some hbz3; have hvj_s3 := mkVj5_eq_some hvj3
    have hbz_s4 := mkZB5_eq_some hbz4; have hvj_s4 := mkVj5_eq_some hvj4
    have hbz_s5 := mkZB5_eq_some hbz5; have hvj_s5 := mkVj5_eq_some hvj5
    have hveq : ∀ (j : Fin 6) (i : Fin 5),
        (adj.toMat *ᵥ fun r ↦ B.toMat r j) i =
          dot5 (adj.row i.val) ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val,
            B.r3.get j.val, B.r4.get j.val⟩ := by
      intro j i; fin_cases j <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Mat5x5.toMat, Mat5x6.toMat,
          Vec5.toFin, Vec6.toFin, dot5, Mat5x5.row, Vec6.get]
    have hweq : ∀ (j : Fin 6),
        (fun r ↦ B.toMat r j) ⬝ᵥ (adj.toMat *ᵥ fun r ↦ B.toMat r j) =
          dot5 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val, B.r4.get j.val⟩
            ⟨dot5 adj.r0 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val, B.r4.get j.val⟩,
             dot5 adj.r1 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val, B.r4.get j.val⟩,
             dot5 adj.r2 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val, B.r4.get j.val⟩,
             dot5 adj.r3 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val, B.r4.get j.val⟩,
             dot5 adj.r4 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val, B.r4.get j.val⟩⟩ := by
      intro j; rw [dotProduct, Fin.sum_univ_five, hveq j 0, hveq j 1, hveq j 2, hveq j 3, hveq j 4]
      fin_cases j <;> rfl
    rcases Prod.mk.inj hw_eq with ⟨rfl, hw1⟩
    rcases Prod.mk.inj hw1 with ⟨rfl, hw2⟩
    rcases Prod.mk.inj hw2 with ⟨rfl, hw3⟩
    rcases Prod.mk.inj hw3 with ⟨rfl, hw4⟩
    rcases Prod.mk.inj hw4 with ⟨rfl, rfl⟩
    intro j
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    · change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      have hj : (⟨0, hn⟩ : Fin 6) = 0 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s0.1, hbz_s0.2.1, hbz_s0.2.2.1, hbz_s0.2.2.2.1, hbz_s0.2.2.2.2, ?_⟩
      rw [hweq 0, hveq 0 0, hveq 0 1, hveq 0 2, hveq 0 3, hveq 0 4]
      exact ⟨hvj_s0.1, hvj_s0.2.1, hvj_s0.2.2.1, hvj_s0.2.2.2.1, hvj_s0.2.2.2.2,
        Int.natAbs_of_nonneg hn0⟩
    · have hj : (⟨1, hn⟩ : Fin 6) = 1 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s1.1, hbz_s1.2.1, hbz_s1.2.2.1, hbz_s1.2.2.2.1, hbz_s1.2.2.2.2, ?_⟩
      rw [hweq 1, hveq 1 0, hveq 1 1, hveq 1 2, hveq 1 3, hveq 1 4]
      exact ⟨hvj_s1.1, hvj_s1.2.1, hvj_s1.2.2.1, hvj_s1.2.2.2.1, hvj_s1.2.2.2.2,
        Int.natAbs_of_nonneg hn1⟩
    · have hj : (⟨2, hn⟩ : Fin 6) = 2 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s2.1, hbz_s2.2.1, hbz_s2.2.2.1, hbz_s2.2.2.2.1, hbz_s2.2.2.2.2, ?_⟩
      rw [hweq 2, hveq 2 0, hveq 2 1, hveq 2 2, hveq 2 3, hveq 2 4]
      exact ⟨hvj_s2.1, hvj_s2.2.1, hvj_s2.2.2.1, hvj_s2.2.2.2.1, hvj_s2.2.2.2.2,
        Int.natAbs_of_nonneg hn2⟩
    · have hj : (⟨3, hn⟩ : Fin 6) = 3 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s3.1, hbz_s3.2.1, hbz_s3.2.2.1, hbz_s3.2.2.2.1, hbz_s3.2.2.2.2, ?_⟩
      rw [hweq 3, hveq 3 0, hveq 3 1, hveq 3 2, hveq 3 3, hveq 3 4]
      exact ⟨hvj_s3.1, hvj_s3.2.1, hvj_s3.2.2.1, hvj_s3.2.2.2.1, hvj_s3.2.2.2.2,
        Int.natAbs_of_nonneg hn3⟩
    · have hj : (⟨4, hn⟩ : Fin 6) = 4 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s4.1, hbz_s4.2.1, hbz_s4.2.2.1, hbz_s4.2.2.2.1, hbz_s4.2.2.2.2, ?_⟩
      rw [hweq 4, hveq 4 0, hveq 4 1, hveq 4 2, hveq 4 3, hveq 4 4]
      exact ⟨hvj_s4.1, hvj_s4.2.1, hvj_s4.2.2.1, hvj_s4.2.2.2.1, hvj_s4.2.2.2.2,
        Int.natAbs_of_nonneg hn4⟩
    · have hj : (⟨5, hn⟩ : Fin 6) = 5 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s5.1, hbz_s5.2.1, hbz_s5.2.2.1, hbz_s5.2.2.2.1, hbz_s5.2.2.2.2, ?_⟩
      rw [hweq 5, hveq 5 0, hveq 5 1, hveq 5 2, hveq 5 3, hveq 5 4]
      exact ⟨hvj_s5.1, hvj_s5.2.1, hvj_s5.2.2.1, hvj_s5.2.2.2.1, hvj_s5.2.2.2.2,
        Int.natAbs_of_nonneg hn5⟩
    · omega
  · cases h

private lemma mkZB4_eq_some {b0 b1 b2 b3 : Int} {c : Col4Nat}
    (h : (match intToZB b0, intToZB b1, intToZB b2, intToZB b3 with
          | some x0, some x1, some x2, some x3 => some (Col4Nat.mk x0 x1 x2 x3)
          | _, _, _, _ => none) = some c) :
    (inZBSmall c.r0 = true ∧ zbToInt c.r0 = b0) ∧
    (inZBSmall c.r1 = true ∧ zbToInt c.r1 = b1) ∧
    (inZBSmall c.r2 = true ∧ zbToInt c.r2 = b2) ∧
    (inZBSmall c.r3 = true ∧ zbToInt c.r3 = b3) := by
  cases h0 : intToZB b0 <;> rw [h0] at h; · cases h
  cases h1 : intToZB b1 <;> rw [h1] at h; · cases h
  cases h2 : intToZB b2 <;> rw [h2] at h; · cases h
  cases h3 : intToZB b3 <;> rw [h3] at h; · cases h
  injection h with hc; subst hc
  exact ⟨intToZB_eq_some h0, intToZB_eq_some h1, intToZB_eq_some h2, intToZB_eq_some h3⟩

private lemma mkVj4_eq_some {v0 v1 v2 v3 : Int} {c : Col4Nat}
    (h : (match intToMB v0, intToMB v1, intToMB v2, intToMB v3 with
          | some x0, some x1, some x2, some x3 => some (Col4Nat.mk x0 x1 x2 x3)
          | _, _, _, _ => none) = some c) :
    (|mbToInt c.r0| ≤ 10000000 ∧ mbToInt c.r0 = v0) ∧
    (|mbToInt c.r1| ≤ 10000000 ∧ mbToInt c.r1 = v1) ∧
    (|mbToInt c.r2| ≤ 10000000 ∧ mbToInt c.r2 = v2) ∧
    (|mbToInt c.r3| ≤ 10000000 ∧ mbToInt c.r3 = v3) := by
  cases h0 : intToMB v0 <;> rw [h0] at h; · cases h
  cases h1 : intToMB v1 <;> rw [h1] at h; · cases h
  cases h2 : intToMB v2 <;> rw [h2] at h; · cases h
  cases h3 : intToMB v3 <;> rw [h3] at h; · cases h
  injection h with hc; subst hc
  exact ⟨intToMB_eq_some h0, intToMB_eq_some h1, intToMB_eq_some h2, intToMB_eq_some h3⟩

lemma buildMat4x6Cols_spec {B : Mat4x6} {adj : Mat4x4}
    {bm5 bmQ bzb vjMB : Mat4x6Cols} {w0 w1 w2 w3 w4 w5 : Nat}
    (h : buildMat4x6Cols B adj = some (bm5, bmQ, bzb, vjMB, (w0, w1, w2, w3, w4, w5))) :
    Col4Spec B.toMat adj.toMat bm5 bmQ bzb vjMB ![w0, w1, w2, w3, w4, w5] := by
  unfold buildMat4x6Cols at h
  dsimp only at h
  split at h; · cases h
  rename_i hnn
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, intNonneg_eq_true] at hnn
  rcases hnn with ⟨⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, hn4⟩, hn5⟩
  split at h
  · rename_i bz0 bz1 bz2 bz3 bz4 bz5 vj0 vj1 vj2 vj3 vj4 vj5
      hbz0 hbz1 hbz2 hbz3 hbz4 hbz5 hvj0 hvj1 hvj2 hvj3 hvj4 hvj5
    injection h with htuple
    rcases Prod.mk.inj htuple with ⟨rfl, hrest1⟩
    rcases Prod.mk.inj hrest1 with ⟨rfl, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨rfl, hrest3⟩
    rcases Prod.mk.inj hrest3 with ⟨rfl, hw_eq⟩
    have hbz_s0 := mkZB4_eq_some hbz0; have hvj_s0 := mkVj4_eq_some hvj0
    have hbz_s1 := mkZB4_eq_some hbz1; have hvj_s1 := mkVj4_eq_some hvj1
    have hbz_s2 := mkZB4_eq_some hbz2; have hvj_s2 := mkVj4_eq_some hvj2
    have hbz_s3 := mkZB4_eq_some hbz3; have hvj_s3 := mkVj4_eq_some hvj3
    have hbz_s4 := mkZB4_eq_some hbz4; have hvj_s4 := mkVj4_eq_some hvj4
    have hbz_s5 := mkZB4_eq_some hbz5; have hvj_s5 := mkVj4_eq_some hvj5
    have hveq : ∀ (j : Fin 6) (i : Fin 4),
        (adj.toMat *ᵥ fun r ↦ B.toMat r j) i =
          dot4 (adj.row i.val) ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val⟩ := by
      intro j i; fin_cases j <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Mat4x4.toMat, Mat4x6.toMat, Mat4x6.row,
          Vec4.toFin, Vec6.toFin, dot4, Mat4x4.row, Vec6.get]
    have hweq : ∀ (j : Fin 6),
        (fun r ↦ B.toMat r j) ⬝ᵥ (adj.toMat *ᵥ fun r ↦ B.toMat r j) =
          dot4 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val⟩
            ⟨dot4 adj.r0 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val⟩,
             dot4 adj.r1 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val⟩,
             dot4 adj.r2 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val⟩,
             dot4 adj.r3 ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val, B.r3.get j.val⟩⟩ := by
      intro j; rw [dotProduct, Fin.sum_univ_four, hveq j 0, hveq j 1, hveq j 2, hveq j 3]
      fin_cases j <;> rfl
    rcases Prod.mk.inj hw_eq with ⟨rfl, hw1⟩
    rcases Prod.mk.inj hw1 with ⟨rfl, hw2⟩
    rcases Prod.mk.inj hw2 with ⟨rfl, hw3⟩
    rcases Prod.mk.inj hw3 with ⟨rfl, hw4⟩
    rcases Prod.mk.inj hw4 with ⟨rfl, rfl⟩
    intro j
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    · have hj : (⟨0, hn⟩ : Fin 6) = 0 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s0.1, hbz_s0.2.1, hbz_s0.2.2.1, hbz_s0.2.2.2, ?_⟩
      rw [hweq 0, hveq 0 0, hveq 0 1, hveq 0 2, hveq 0 3]
      exact ⟨hvj_s0.1, hvj_s0.2.1, hvj_s0.2.2.1, hvj_s0.2.2.2, Int.natAbs_of_nonneg hn0⟩
    · have hj : (⟨1, hn⟩ : Fin 6) = 1 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s1.1, hbz_s1.2.1, hbz_s1.2.2.1, hbz_s1.2.2.2, ?_⟩
      rw [hweq 1, hveq 1 0, hveq 1 1, hveq 1 2, hveq 1 3]
      exact ⟨hvj_s1.1, hvj_s1.2.1, hvj_s1.2.2.1, hvj_s1.2.2.2, Int.natAbs_of_nonneg hn1⟩
    · have hj : (⟨2, hn⟩ : Fin 6) = 2 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s2.1, hbz_s2.2.1, hbz_s2.2.2.1, hbz_s2.2.2.2, ?_⟩
      rw [hweq 2, hveq 2 0, hveq 2 1, hveq 2 2, hveq 2 3]
      exact ⟨hvj_s2.1, hvj_s2.2.1, hvj_s2.2.2.1, hvj_s2.2.2.2, Int.natAbs_of_nonneg hn2⟩
    · have hj : (⟨3, hn⟩ : Fin 6) = 3 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s3.1, hbz_s3.2.1, hbz_s3.2.2.1, hbz_s3.2.2.2, ?_⟩
      rw [hweq 3, hveq 3 0, hveq 3 1, hveq 3 2, hveq 3 3]
      exact ⟨hvj_s3.1, hvj_s3.2.1, hvj_s3.2.2.1, hvj_s3.2.2.2, Int.natAbs_of_nonneg hn3⟩
    · have hj : (⟨4, hn⟩ : Fin 6) = 4 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s4.1, hbz_s4.2.1, hbz_s4.2.2.1, hbz_s4.2.2.2, ?_⟩
      rw [hweq 4, hveq 4 0, hveq 4 1, hveq 4 2, hveq 4 3]
      exact ⟨hvj_s4.1, hvj_s4.2.1, hvj_s4.2.2.1, hvj_s4.2.2.2, Int.natAbs_of_nonneg hn4⟩
    · have hj : (⟨5, hn⟩ : Fin 6) = 5 := rfl; rw [hj]
      refine ⟨rfl, rfl, hbz_s5.1, hbz_s5.2.1, hbz_s5.2.2.1, hbz_s5.2.2.2, ?_⟩
      rw [hweq 5, hveq 5 0, hveq 5 1, hveq 5 2, hveq 5 3]
      exact ⟨hvj_s5.1, hvj_s5.2.1, hvj_s5.2.2.1, hvj_s5.2.2.2, Int.natAbs_of_nonneg hn5⟩
    · omega
  · cases h

private lemma mkZB3_eq_some {b0 b1 b2 : Int} {c : Col3Nat}
    (h : (match intToZB b0, intToZB b1, intToZB b2 with
          | some x0, some x1, some x2 => some (Col3Nat.mk x0 x1 x2)
          | _, _, _ => none) = some c) :
    (inZBSmall c.r0 = true ∧ zbToInt c.r0 = b0) ∧
    (inZBSmall c.r1 = true ∧ zbToInt c.r1 = b1) ∧
    (inZBSmall c.r2 = true ∧ zbToInt c.r2 = b2) := by
  cases h0 : intToZB b0 <;> rw [h0] at h; · cases h
  cases h1 : intToZB b1 <;> rw [h1] at h; · cases h
  cases h2 : intToZB b2 <;> rw [h2] at h; · cases h
  injection h with hc; subst hc
  exact ⟨intToZB_eq_some h0, intToZB_eq_some h1, intToZB_eq_some h2⟩

private lemma mkVj3_eq_some {v0 v1 v2 : Int} {c : Col3Nat}
    (h : (match intToMB v0, intToMB v1, intToMB v2 with
          | some x0, some x1, some x2 => some (Col3Nat.mk x0 x1 x2)
          | _, _, _ => none) = some c) :
    (|mbToInt c.r0| ≤ 10000000 ∧ mbToInt c.r0 = v0) ∧
    (|mbToInt c.r1| ≤ 10000000 ∧ mbToInt c.r1 = v1) ∧
    (|mbToInt c.r2| ≤ 10000000 ∧ mbToInt c.r2 = v2) := by
  cases h0 : intToMB v0 <;> rw [h0] at h; · cases h
  cases h1 : intToMB v1 <;> rw [h1] at h; · cases h
  cases h2 : intToMB v2 <;> rw [h2] at h; · cases h
  injection h with hc; subst hc
  exact ⟨intToMB_eq_some h0, intToMB_eq_some h1, intToMB_eq_some h2⟩

lemma buildMat3x6Cols_spec {B : Mat3x6} {adj : Mat3x3}
    {bm5 bzb vjMB : Mat3x6Cols}
    (h : buildMat3x6Cols B adj = some (bm5, bzb, vjMB)) :
    Col3Spec B.toMat adj.toMat bm5 bzb vjMB := by
  unfold buildMat3x6Cols at h
  dsimp only at h
  split at h
  · rename_i bz0 bz1 bz2 bz3 bz4 bz5 vj0 vj1 vj2 vj3 vj4 vj5
      hbz0 hbz1 hbz2 hbz3 hbz4 hbz5 hvj0 hvj1 hvj2 hvj3 hvj4 hvj5
    injection h with htuple
    rcases Prod.mk.inj htuple with ⟨rfl, hrest1⟩
    rcases Prod.mk.inj hrest1 with ⟨rfl, rfl⟩
    have hbz_s0 := mkZB3_eq_some hbz0; have hvj_s0 := mkVj3_eq_some hvj0
    have hbz_s1 := mkZB3_eq_some hbz1; have hvj_s1 := mkVj3_eq_some hvj1
    have hbz_s2 := mkZB3_eq_some hbz2; have hvj_s2 := mkVj3_eq_some hvj2
    have hbz_s3 := mkZB3_eq_some hbz3; have hvj_s3 := mkVj3_eq_some hvj3
    have hbz_s4 := mkZB3_eq_some hbz4; have hvj_s4 := mkVj3_eq_some hvj4
    have hbz_s5 := mkZB3_eq_some hbz5; have hvj_s5 := mkVj3_eq_some hvj5
    have hveq : ∀ (j : Fin 6) (i : Fin 3),
        (adj.toMat *ᵥ fun r ↦ B.toMat r j) i =
          dot3 (adj.row i.val) ⟨B.r0.get j.val, B.r1.get j.val, B.r2.get j.val⟩ := by
      intro j i; fin_cases j <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mat3x3.toMat, Mat3x6.toMat, Mat3x6.row,
          Vec3.toFin, Vec6.toFin, dot3, Mat3x3.row, Vec6.get]
    intro j
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    · have hj : (⟨0, hn⟩ : Fin 6) = 0 := rfl; rw [hj]
      refine ⟨rfl, hbz_s0.1, hbz_s0.2.1, hbz_s0.2.2, ?_⟩
      rw [hveq 0 0, hveq 0 1, hveq 0 2]; exact ⟨hvj_s0.1, hvj_s0.2.1, hvj_s0.2.2⟩
    · have hj : (⟨1, hn⟩ : Fin 6) = 1 := rfl; rw [hj]
      refine ⟨rfl, hbz_s1.1, hbz_s1.2.1, hbz_s1.2.2, ?_⟩
      rw [hveq 1 0, hveq 1 1, hveq 1 2]; exact ⟨hvj_s1.1, hvj_s1.2.1, hvj_s1.2.2⟩
    · have hj : (⟨2, hn⟩ : Fin 6) = 2 := rfl; rw [hj]
      refine ⟨rfl, hbz_s2.1, hbz_s2.2.1, hbz_s2.2.2, ?_⟩
      rw [hveq 2 0, hveq 2 1, hveq 2 2]; exact ⟨hvj_s2.1, hvj_s2.2.1, hvj_s2.2.2⟩
    · have hj : (⟨3, hn⟩ : Fin 6) = 3 := rfl; rw [hj]
      refine ⟨rfl, hbz_s3.1, hbz_s3.2.1, hbz_s3.2.2, ?_⟩
      rw [hveq 3 0, hveq 3 1, hveq 3 2]; exact ⟨hvj_s3.1, hvj_s3.2.1, hvj_s3.2.2⟩
    · have hj : (⟨4, hn⟩ : Fin 6) = 4 := rfl; rw [hj]
      refine ⟨rfl, hbz_s4.1, hbz_s4.2.1, hbz_s4.2.2, ?_⟩
      rw [hveq 4 0, hveq 4 1, hveq 4 2]; exact ⟨hvj_s4.1, hvj_s4.2.1, hvj_s4.2.2⟩
    · have hj : (⟨5, hn⟩ : Fin 6) = 5 := rfl; rw [hj]
      refine ⟨rfl, hbz_s5.1, hbz_s5.2.1, hbz_s5.2.2, ?_⟩
      rw [hveq 5 0, hveq 5 1, hveq 5 2]; exact ⟨hvj_s5.1, hvj_s5.2.1, hvj_s5.2.2⟩
    · omega
  · cases h

private lemma mbDot5_abs_spec {v0 v1 v2 v3 v4 c0 c1 c2 c3 c4 s0 s1 s2 s3 cVjAbs : Nat}
    (hs0 : mbMulAddZB MB v0 c0 = s0)
    (hs1 : mbMulAddZB s0 v1 c1 = s1)
    (hs2 : mbMulAddZB s1 v2 c2 = s2)
    (hs3 : mbMulAddZB s2 v3 c3 = s3)
    (habs : mbAbs (mbMulAddZB s3 v4 c4) = cVjAbs)
    (hv0 : |mbToInt v0| ≤ 10000000) (hv1 : |mbToInt v1| ≤ 10000000)
    (hv2 : |mbToInt v2| ≤ 10000000) (hv3 : |mbToInt v3| ≤ 10000000)
    (hv4 : |mbToInt v4| ≤ 10000000)
    (hc0 : |zbToInt c0| ≤ 2048) (hc1 : |zbToInt c1| ≤ 2048)
    (hc2 : |zbToInt c2| ≤ 2048) (hc3 : |zbToInt c3| ≤ 2048)
    (hc4 : |zbToInt c4| ≤ 2048) :
    (cVjAbs : ℤ) =
      |mbToInt v0 * zbToInt c0 + mbToInt v1 * zbToInt c1 + mbToInt v2 * zbToInt c2 +
       mbToInt v3 * zbToInt c3 + mbToInt v4 * zbToInt c4| := by
  have hacc0 : |mbToInt MB| ≤ 200000000000 := by rw [mbToInt_MB, abs_zero]; norm_num
  rcases mbMulAddZB_spec MB v0 c0 hacc0 hv0 hc0 with ⟨he0, hb0⟩
  simp only [hs0, mbToInt_MB, abs_zero, zero_add] at he0 hb0
  rcases mbMulAddZB_spec s0 v1 c1 (by linarith) hv1 hc1 with ⟨he1, hb1⟩
  rw [hs1] at he1 hb1
  rcases mbMulAddZB_spec s1 v2 c2 (by linarith) hv2 hc2 with ⟨he2, hb2⟩
  rw [hs2] at he2 hb2
  rcases mbMulAddZB_spec s2 v3 c3 (by linarith) hv3 hc3 with ⟨he3, hb3⟩
  rw [hs3] at he3 hb3
  rcases mbMulAddZB_spec s3 v4 c4 (by linarith) hv4 hc4 with ⟨he4, _⟩
  rw [← habs, mbAbs_spec, he4, he3, he2, he1, he0]

private lemma mbDot4_abs_spec {v0 v1 v2 v3 c0 c1 c2 c3 s0 s1 s2 cVjAbs : Nat}
    (hs0 : mbMulAddZB MB v0 c0 = s0)
    (hs1 : mbMulAddZB s0 v1 c1 = s1)
    (hs2 : mbMulAddZB s1 v2 c2 = s2)
    (habs : mbAbs (mbMulAddZB s2 v3 c3) = cVjAbs)
    (hv0 : |mbToInt v0| ≤ 10000000) (hv1 : |mbToInt v1| ≤ 10000000)
    (hv2 : |mbToInt v2| ≤ 10000000) (hv3 : |mbToInt v3| ≤ 10000000)
    (hc0 : |zbToInt c0| ≤ 2048) (hc1 : |zbToInt c1| ≤ 2048)
    (hc2 : |zbToInt c2| ≤ 2048) (hc3 : |zbToInt c3| ≤ 2048) :
    (cVjAbs : ℤ) =
      |mbToInt v0 * zbToInt c0 + mbToInt v1 * zbToInt c1 +
       mbToInt v2 * zbToInt c2 + mbToInt v3 * zbToInt c3| := by
  have hacc0 : |mbToInt MB| ≤ 200000000000 := by rw [mbToInt_MB, abs_zero]; norm_num
  rcases mbMulAddZB_spec MB v0 c0 hacc0 hv0 hc0 with ⟨he0, hb0⟩
  simp only [hs0, mbToInt_MB, abs_zero, zero_add] at he0 hb0
  rcases mbMulAddZB_spec s0 v1 c1 (by linarith) hv1 hc1 with ⟨he1, hb1⟩
  rw [hs1] at he1 hb1
  rcases mbMulAddZB_spec s1 v2 c2 (by linarith) hv2 hc2 with ⟨he2, hb2⟩
  rw [hs2] at he2 hb2
  rcases mbMulAddZB_spec s2 v3 c3 (by linarith) hv3 hc3 with ⟨he3, _⟩
  rw [← habs, mbAbs_spec, he3, he2, he1, he0]

lemma checkLiftedBall5_sound
    {B : Mat5x6} {dG : Nat} {adj : Mat5x5}
    (hg : ValidGram 5 B.toMat (gram5 B).toMat adj.toMat (dG : ℤ))
    {bm5 bmQ bzb vjMB : Mat5x6Cols} {w0 w1 w2 w3 w4 w5 : Nat}
    (hcols : Col5Spec B.toMat adj.toMat bm5 bmQ bzb vjMB ![w0, w1, w2, w3, w4, w5])
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 5) ℤ}
    {R : Matrix (Fin 5) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    {c : Fin 5 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    (hmin : ∀ c' : Fin 5 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    {c0b c1b c2b c3b c4b pay : Nat}
    (h0 : inZBSmall c0b = true ∧ zbToInt c0b = c 0)
    (h1 : inZBSmall c1b = true ∧ zbToInt c1b = c 1)
    (h2 : inZBSmall c2b = true ∧ zbToInt c2b = c 2)
    (h3 : inZBSmall c3b = true ∧ zbToInt c3b = c 3)
    (h4 : inZBSmall c4b = true ∧ zbToInt c4b = c 4)
    (hok : checkLiftedBall5 bmQ vjMB w0 w1 w2 w3 w4 w5 c0b c1b c2b c3b c4b qNat pay = true) :
    ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
  unfold checkLiftedBall5 at hok
  simp only [forceNat_eq] at hok
  let t0 := Nat.mod pay 1024
  let p1 := Nat.div pay 1024
  let t1 := Nat.mod p1 1024
  let p2 := Nat.div p1 1024
  let t2 := Nat.mod p2 1024
  let p3 := Nat.div p2 1024
  let t3 := Nat.mod p3 1024
  let t4 := Nat.mod (Nat.div p3 1024) 1024
  rcases bmQ with ⟨bq0, bq1, bq2, bq3, bq4, bq5⟩
  rcases vjMB with ⟨v0, v1, v2, v3, v4, v5⟩
  simp only [Bool.and_eq_true, nat_beq_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hcdot, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩
  let θ : Fin 5 → ℝ := ![(t0 : ℝ) / 1024, (t1 : ℝ) / 1024, (t2 : ℝ) / 1024,
    (t3 : ℝ) / 1024, (t4 : ℝ) / 1024]
  -- `cdot = 0` implies `vecIntToReal c ⬝ᵥ θ ∈ ℤ`, so `distInt (vecIntToReal c ⬝ᵥ θ) = 0`:
  have hcdist0 : distInt (vecIntToReal c ⬝ᵥ θ) = 0 := by
    let S : ℤ := c 0 * (t0 : ℤ) + c 1 * (t1 : ℤ) + c 2 * (t2 : ℤ) +
      c 3 * (t3 : ℤ) + c 4 * (t4 : ℤ)
    have hcθ : vecIntToReal c ⬝ᵥ θ = (S : ℝ) / 1024 := by
      simp [θ, vecIntToReal, S, dotProduct, Fin.sum_univ_five]
      ring
    have hS_mod : intModNat S 1024 = 0 := by
      rw [← hcdot]
      simp only [nat_mod_eq, nat_add_eq, nat_mul_eq]
      symm; apply nat_mod_1024_eq_intModNat_of_cong
      simp only [Nat.cast_add, Nat.cast_mul]
      have hm0 := zb_natMod_1024_eq c0b; rw [nat_mod_eq, h0.2] at hm0
      have hm1 := zb_natMod_1024_eq c1b; rw [nat_mod_eq, h1.2] at hm1
      have hm2 := zb_natMod_1024_eq c2b; rw [nat_mod_eq, h2.2] at hm2
      have hm3 := zb_natMod_1024_eq c3b; rw [nat_mod_eq, h3.2] at hm3
      have hm4 := zb_natMod_1024_eq c4b; rw [nat_mod_eq, h4.2] at hm4
      rw [hm0, hm1, hm2, hm3, hm4]
      exact int_sum5_mod 1024 (c 0) (c 1) (c 2) (c 3) (c 4) _ _ _ _ _
    rw [hcθ]
    have hd := distInt_int_div_nat S (by decide : 1 ≤ 1024)
    dsimp only at hd
    rw [hS_mod] at hd
    simpa using hd
  rcases hg.exists_approx_d5 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq hmin θ with
    ⟨φ, z, hcη_abs, hη_bd⟩
  rw [hcdist0] at hcη_abs hη_bd
  push_cast at hη_bd
  have hcη0 : vecIntToReal c ⬝ᵥ (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z) = 0 :=
    abs_eq_zero.mp hcη_abs
  have hη_cap : (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z) ⬝ᵥ
      (matIntToReal (gram5 B).toMat *ᵥ (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z)) ≤
      (7 / 9) * ((dG : ℝ) / (qNat : ℝ)) :=
    le_of_le_of_eq hη_bd (by ring)
  apply exists_fifth_point_of_col_bounds hu θ φ z
  intro j
  let η : Fin 5 → ℝ := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
  let bj : Fin 5 → ℝ := fun i ↦ (B.toMat i j : ℝ)
  have hcolSpec := hcols j
  have hcolCheck : checkLiftedBall5Col ((Mat5x6Cols.mk bq0 bq1 bq2 bq3 bq4 bq5).col j.val)
      ((Mat5x6Cols.mk v0 v1 v2 v3 v4 v5).col j.val) (![w0, w1, w2, w3, w4, w5] j)
      c0b c1b c2b c3b c4b qNat t0 t1 t2 t3 t4 = true := by
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
    · omega
  rcases hbq_col : (Mat5x6Cols.mk bq0 bq1 bq2 bq3 bq4 bq5).col j.val with ⟨b0, b1, b2, b3, b4⟩
  rcases hv_col : (Mat5x6Cols.mk v0 v1 v2 v3 v4 v5).col j.val with ⟨vm0, vm1, vm2, vm3, vm4⟩
  rw [hbq_col, hv_col] at hcolCheck
  rcases hcolSpec with ⟨_, hbq_eq, _, _, _, _, _, hvm0, hvm1, hvm2, hvm3, hvm4, hwj_eq⟩
  rw [hbq_col] at hbq_eq
  rw [hv_col] at hvm0 hvm1 hvm2 hvm3 hvm4
  unfold checkLiftedBall5Col at hcolCheck
  replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨rem, hrem_def, hcolCheck⟩
  replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨dQ, hdQ_def, hcolCheck⟩
  cases h5 : Nat.ble (Nat.mul 5 dQ) 1024
  · rw [ite_bool_false h5] at hcolCheck
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨m5Q, hm5Q_def, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨s0, hs0, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨s1, hs1, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨s2, hs2, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨s3, hs3, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨cVjAbs, hcVjAbs_def, hcolCheck⟩
    have habs_int := mbDot5_abs_spec hs0 hs1 hs2 hs3 hcVjAbs_def
      hvm0.1 hvm1.1 hvm2.1 hvm3.1 hvm4.1
      (inZBSmall_spec h0.1) (inZBSmall_spec h1.1) (inZBSmall_spec h2.1)
      (inZBSmall_spec h3.1) (inZBSmall_spec h4.1)
    rw [hvm0.2, hvm1.2, hvm2.2, hvm3.2, hvm4.2, h0.2, h1.2, h2.2, h3.2, h4.2] at habs_int
    clear hs0 hs1 hs2 hs3 hcVjAbs_def hvm0 hvm1 hvm2 hvm3 hvm4 hv_col h0 h1 h2 h3 h4 hcols
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨cVj2, hcVj2_def, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨qWj, hqWj_def, hcolCheck⟩
    rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff] at hcolCheck
    rcases hcolCheck with ⟨hcVj_le, hineq⟩
    rw [← hcVj2_def, ← hqWj_def] at hcVj_le hineq
    clear hcVj2_def hqWj_def
    have h5' : 1024 < 5 * dQ := by simpa only [nat_mul_eq] using nat_ble_false_iff.mp h5
    have hm5Q_eq : m5Q = 5 * dQ - 1024 := by simpa only [nat_sub_eq, nat_mul_eq] using hm5Q_def.symm
    -- `distInt (bj ⬝ᵥ θ) = dQ / 1024`:
    let xQ : ℤ := B.toMat 0 j * (t0 : ℤ) + B.toMat 1 j * (t1 : ℤ) + B.toMat 2 j * (t2 : ℤ) +
      B.toMat 3 j * (t3 : ℤ) + B.toMat 4 j * (t4 : ℤ)
    have hbθ : bj ⬝ᵥ θ = (xQ : ℝ) / 1024 := by
      simp [bj, θ, xQ, dotProduct, Fin.sum_univ_five]
      ring
    have hrem_eq : rem = intModNat xQ 1024 := by
      have hb0 : b0 = intModNat (B.toMat 0 j) 1024 := congrArg Col5Nat.r0 hbq_eq
      have hb1 : b1 = intModNat (B.toMat 1 j) 1024 := congrArg Col5Nat.r1 hbq_eq
      have hb2 : b2 = intModNat (B.toMat 2 j) 1024 := congrArg Col5Nat.r2 hbq_eq
      have hb3 : b3 = intModNat (B.toMat 3 j) 1024 := congrArg Col5Nat.r3 hbq_eq
      have hb4 : b4 = intModNat (B.toMat 4 j) 1024 := congrArg Col5Nat.r4 hbq_eq
      rw [← hrem_def]; simp only [nat_mod_eq, nat_add_eq, nat_mul_eq]
      apply nat_mod_1024_eq_intModNat_of_cong
      simp only [Nat.cast_add, Nat.cast_mul, hb0, hb1, hb2, hb3, hb4]
      rw [intModNat_eq_emod _ (by decide), intModNat_eq_emod _ (by decide),
          intModNat_eq_emod _ (by decide), intModNat_eq_emod _ (by decide),
          intModNat_eq_emod _ (by decide)]
      exact int_sum5_mod 1024 (B.toMat 0 j) (B.toMat 1 j) (B.toMat 2 j) (B.toMat 3 j)
        (B.toMat 4 j) _ _ _ _ _
    have hdQ_eq : dQ = (if intModNat xQ 1024 ≤ 1024 - intModNat xQ 1024
        then intModNat xQ 1024 else 1024 - intModNat xQ 1024) := by
      rw [← hdQ_def, ite_ble_sub, hrem_eq]
    have hdist : distInt (bj ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
      rw [hbθ, hdQ_eq]; exact distInt_int_div_nat xQ (by decide)
    -- Lifted Cauchy–Schwarz on `c ⬝ᵥ η = 0`:
    have hqR_eq : vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ vecIntToReal c) = (qNat : ℝ) := by
      rw [← vecIntToReal_mulVec, vecIntToReal_dot, hq_eq, Int.cast_natCast]
    have hqR_pos : (0 : ℝ) < vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ vecIntToReal c) := by
      rw [hqR_eq]; exact_mod_cast hq_pos
    rcases hg.lifted_cauchy_schwarz bj η hcη0 hqR_pos with ⟨_, hlcs⟩
    change ((dG : ℤ) : ℝ) * _ * (bj ⬝ᵥ η) ^ 2 ≤ _ at hlcs
    push_cast at hlcs
    rw [hqR_eq] at hlcs
    have hbj_eq : bj = vecIntToReal (fun i ↦ B.toMat i j) := rfl
    have hwR : bj ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj) = ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) := by
      rw [hbj_eq, ← vecIntToReal_mulVec, vecIntToReal_dot, ← hwj_eq, Int.cast_natCast]
    have hcVj_eq : (cVjAbs : ℝ) ^ 2 = (vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj)) ^ 2 := by
      have hdot_int : (adj.toMat *ᵥ fun i ↦ B.toMat i j) 0 * c 0 +
          (adj.toMat *ᵥ fun i ↦ B.toMat i j) 1 * c 1 +
          (adj.toMat *ᵥ fun i ↦ B.toMat i j) 2 * c 2 +
          (adj.toMat *ᵥ fun i ↦ B.toMat i j) 3 * c 3 +
          (adj.toMat *ᵥ fun i ↦ B.toMat i j) 4 * c 4 =
          c ⬝ᵥ (adj.toMat *ᵥ fun i ↦ B.toMat i j) := by
        rw [dotProduct, Fin.sum_univ_five]; ring
      rw [hdot_int] at habs_int
      have hR : (cVjAbs : ℝ) = |vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj)| := by
        rw [hbj_eq, ← vecIntToReal_mulVec, vecIntToReal_dot]
        exact_mod_cast habs_int
      rw [hR, sq_abs]
    rw [hwR, ← hcVj_eq] at hlcs
    have hdiff_nn : 0 ≤ (qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2 := by
      have h1 : cVjAbs * cVjAbs ≤ qNat * (![w0, w1, w2, w3, w4, w5] j) := by
        simpa only [nat_mul_eq] using hcVj_le
      have h1R : (cVjAbs : ℝ) * (cVjAbs : ℝ) ≤
          (qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) := by exact_mod_cast h1
      have hsq : (cVjAbs : ℝ) ^ 2 = (cVjAbs : ℝ) * (cVjAbs : ℝ) := sq _
      linarith
    have hlcs2 : (dG : ℝ) * (qNat : ℝ) * (bj ⬝ᵥ η) ^ 2 ≤
        ((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2) *
          ((7 / 9) * ((dG : ℝ) / (qNat : ℝ))) :=
      hlcs.trans (mul_le_mul_of_nonneg_left hη_cap hdiff_nn)
    have hineq_nat : 183500800 * (qNat * (![w0, w1, w2, w3, w4, w5] j) - cVjAbs * cVjAbs) ≤
        9 * (qNat * qNat) * (m5Q * m5Q) := by
      simpa only [nat_mul_eq, nat_sub_eq] using hineq
    have hineqR : (183500800 : ℝ) *
        ((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2) ≤
        9 * ((qNat : ℝ) * (qNat : ℝ)) * ((m5Q : ℝ) * (m5Q : ℝ)) := by
      have hsubR : ((qNat * (![w0, w1, w2, w3, w4, w5] j) - cVjAbs * cVjAbs : ℕ) : ℝ) =
          (qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2 := by
        have h1 : cVjAbs * cVjAbs ≤ qNat * (![w0, w1, w2, w3, w4, w5] j) := by
          simpa only [nat_mul_eq] using hcVj_le
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul]; ring
      have h2 : (183500800 : ℝ) *
          ((qNat * (![w0, w1, w2, w3, w4, w5] j) - cVjAbs * cVjAbs : ℕ) : ℝ) ≤
          9 * ((qNat : ℝ) * (qNat : ℝ)) * ((m5Q : ℝ) * (m5Q : ℝ)) := by exact_mod_cast hineq_nat
      rwa [hsubR] at h2
    have hdGR : (0 : ℝ) < (dG : ℝ) := by exact_mod_cast hg.hdG_pos
    have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
    have hc26 : (0 : ℝ) < 26214400 := by norm_num
    have hfac_pos : (0 : ℝ) < 9 * (qNat : ℝ) * 26214400 :=
      mul_pos (mul_pos (by norm_num) hqR) hc26
    have hpos_f : (0 : ℝ) < (dG : ℝ) * (qNat : ℝ) * (9 * (qNat : ℝ) * 26214400) :=
      mul_pos (mul_pos hdGR hqR) hfac_pos
    have hsq_le : (bj ⬝ᵥ η) ^ 2 ≤ ((m5Q : ℝ) / 5120) ^ 2 := by
      have hmul : (bj ⬝ᵥ η) ^ 2 * ((dG : ℝ) * (qNat : ℝ) * (9 * (qNat : ℝ) * 26214400)) ≤
          (((m5Q : ℝ) / 5120) ^ 2) * ((dG : ℝ) * (qNat : ℝ) * (9 * (qNat : ℝ) * 26214400)) := by
        calc
          (bj ⬝ᵥ η) ^ 2 * ((dG : ℝ) * (qNat : ℝ) * (9 * (qNat : ℝ) * 26214400))
              = ((dG : ℝ) * (qNat : ℝ) * (bj ⬝ᵥ η) ^ 2) * (9 * (qNat : ℝ) * 26214400) := by ring
          _ ≤ (((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2) *
                ((7 / 9) * ((dG : ℝ) / (qNat : ℝ)))) * (9 * (qNat : ℝ) * 26214400) :=
              mul_le_mul_of_nonneg_right hlcs2 (le_of_lt hfac_pos)
          _ = (dG : ℝ) * ((183500800 : ℝ) *
                ((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2)) := by
              field_simp [ne_of_gt hqR]; ring
          _ ≤ (dG : ℝ) * (9 * ((qNat : ℝ) * (qNat : ℝ)) * ((m5Q : ℝ) * (m5Q : ℝ))) :=
              mul_le_mul_of_nonneg_left hineqR (le_of_lt hdGR)
          _ = (((m5Q : ℝ) / 5120) ^ 2) * ((dG : ℝ) * (qNat : ℝ) * (9 * (qNat : ℝ) * 26214400)) := by
              ring
      exact le_of_mul_le_mul_right hmul hpos_f
    have hm5Q_nn : (0 : ℝ) ≤ (m5Q : ℝ) / 5120 :=
      div_nonneg (Nat.cast_nonneg m5Q) (by norm_num)
    have habs_le : |bj ⬝ᵥ η| ≤ (m5Q : ℝ) / 5120 := by
      have h1 := sq_le_sq.mp hsq_le
      rwa [abs_of_nonneg hm5Q_nn] at h1
    have hm5QR : (m5Q : ℝ) = 5 * (dQ : ℝ) - 1024 := by
      rw [hm5Q_eq, Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hmargin : distInt (bj ⬝ᵥ θ) - 1 / 5 = (m5Q : ℝ) / 5120 := by rw [hdist, hm5QR]; ring
    linarith
  · rw [ite_bool_true h5] at hcolCheck; cases hcolCheck

lemma checkLiftedBall4_sound
    {B : Mat4x6} {dG : Nat} {adj : Mat4x4}
    (hg : ValidGram 4 B.toMat (gram4 B).toMat adj.toMat (dG : ℤ))
    {bm5 bmQ bzb vjMB : Mat4x6Cols} {w0 w1 w2 w3 w4 w5 : Nat}
    (hcols : Col4Spec B.toMat adj.toMat bm5 bmQ bzb vjMB ![w0, w1, w2, w3, w4, w5])
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 4) ℤ}
    {R : Matrix (Fin 4) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    {c : Fin 4 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    (hmin : ∀ c' : Fin 4 → ℤ, c' ≠ 0 → A *ᵥ c' = 0 → (qNat : ℤ) ≤ c' ⬝ᵥ (adj.toMat *ᵥ c'))
    {c0b c1b c2b c3b pay : Nat}
    (h0 : inZBSmall c0b = true ∧ zbToInt c0b = c 0)
    (h1 : inZBSmall c1b = true ∧ zbToInt c1b = c 1)
    (h2 : inZBSmall c2b = true ∧ zbToInt c2b = c 2)
    (h3 : inZBSmall c3b = true ∧ zbToInt c3b = c 3)
    (hok : checkLiftedBall4 bmQ vjMB w0 w1 w2 w3 w4 w5 c0b c1b c2b c3b qNat pay = true) :
    ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
  unfold checkLiftedBall4 at hok
  simp only [forceNat_eq] at hok
  let t0 := Nat.mod pay 1024
  let p1 := Nat.div pay 1024
  let t1 := Nat.mod p1 1024
  let p2 := Nat.div p1 1024
  let t2 := Nat.mod p2 1024
  let t3 := Nat.mod (Nat.div p2 1024) 1024
  rcases bmQ with ⟨bq0, bq1, bq2, bq3, bq4, bq5⟩
  rcases vjMB with ⟨v0, v1, v2, v3, v4, v5⟩
  simp only [Bool.and_eq_true, nat_beq_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hcdot, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩
  let θ : Fin 4 → ℝ := ![(t0 : ℝ) / 1024, (t1 : ℝ) / 1024, (t2 : ℝ) / 1024, (t3 : ℝ) / 1024]
  have hcdist0 : distInt (vecIntToReal c ⬝ᵥ θ) = 0 := by
    let S : ℤ := c 0 * (t0 : ℤ) + c 1 * (t1 : ℤ) + c 2 * (t2 : ℤ) + c 3 * (t3 : ℤ)
    have hcθ : vecIntToReal c ⬝ᵥ θ = (S : ℝ) / 1024 := by
      simp [θ, vecIntToReal, S, dotProduct, Fin.sum_univ_four]; ring
    have hS_mod : intModNat S 1024 = 0 := by
      rw [← hcdot]; simp only [nat_mod_eq, nat_add_eq, nat_mul_eq]
      symm; apply nat_mod_1024_eq_intModNat_of_cong
      simp only [Nat.cast_add, Nat.cast_mul]
      have hm0 := zb_natMod_1024_eq c0b; rw [nat_mod_eq, h0.2] at hm0
      have hm1 := zb_natMod_1024_eq c1b; rw [nat_mod_eq, h1.2] at hm1
      have hm2 := zb_natMod_1024_eq c2b; rw [nat_mod_eq, h2.2] at hm2
      have hm3 := zb_natMod_1024_eq c3b; rw [nat_mod_eq, h3.2] at hm3
      rw [hm0, hm1, hm2, hm3]
      exact int_sum4_mod 1024 (c 0) (c 1) (c 2) (c 3) _ _ _ _
    rw [hcθ]
    have hd := distInt_int_div_nat S (by decide : 1 ≤ 1024)
    dsimp only at hd; rw [hS_mod] at hd; simpa using hd
  rcases hg.exists_approx_d4 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq hmin θ with
    ⟨φ, z, hcη_abs, hη_bd⟩
  rw [hcdist0] at hcη_abs hη_bd
  push_cast at hη_bd
  have hcη0 : vecIntToReal c ⬝ᵥ (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z) = 0 :=
    abs_eq_zero.mp hcη_abs
  have hη_cap : (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z) ⬝ᵥ
      (matIntToReal (gram4 B).toMat *ᵥ (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z)) ≤
      (1 / 3) * ((dG : ℝ) / (qNat : ℝ)) :=
    le_of_le_of_eq hη_bd (by ring)
  apply exists_fifth_point_of_col_bounds hu θ φ z
  intro j
  let η : Fin 4 → ℝ := θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z
  let bj : Fin 4 → ℝ := fun i ↦ (B.toMat i j : ℝ)
  have hcolSpec := hcols j
  have hcolCheck : checkLiftedBall4Col ((Mat4x6Cols.mk bq0 bq1 bq2 bq3 bq4 bq5).col j.val)
      ((Mat4x6Cols.mk v0 v1 v2 v3 v4 v5).col j.val) (![w0, w1, w2, w3, w4, w5] j)
      c0b c1b c2b c3b qNat t0 t1 t2 t3 = true := by
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
    · omega
  rcases hbq_col : (Mat4x6Cols.mk bq0 bq1 bq2 bq3 bq4 bq5).col j.val with ⟨b0, b1, b2, b3⟩
  rcases hv_col : (Mat4x6Cols.mk v0 v1 v2 v3 v4 v5).col j.val with ⟨vm0, vm1, vm2, vm3⟩
  rw [hbq_col, hv_col] at hcolCheck
  rcases hcolSpec with ⟨_, hbq_eq, _, _, _, _, hvm0, hvm1, hvm2, hvm3, hwj_eq⟩
  rw [hbq_col] at hbq_eq
  rw [hv_col] at hvm0 hvm1 hvm2 hvm3
  unfold checkLiftedBall4Col at hcolCheck
  replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨rem, hrem_def, hcolCheck⟩
  replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨dQ, hdQ_def, hcolCheck⟩
  cases h5 : Nat.ble (Nat.mul 5 dQ) 1024
  · rw [ite_bool_false h5] at hcolCheck
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨m5Q, hm5Q_def, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨s0, hs0, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨s1, hs1, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨s2, hs2, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨cVjAbs, hcVjAbs_def, hcolCheck⟩
    have habs_int := mbDot4_abs_spec hs0 hs1 hs2 hcVjAbs_def
      hvm0.1 hvm1.1 hvm2.1 hvm3.1
      (inZBSmall_spec h0.1) (inZBSmall_spec h1.1) (inZBSmall_spec h2.1) (inZBSmall_spec h3.1)
    rw [hvm0.2, hvm1.2, hvm2.2, hvm3.2, h0.2, h1.2, h2.2, h3.2] at habs_int
    clear hs0 hs1 hs2 hcVjAbs_def hvm0 hvm1 hvm2 hvm3 hv_col h0 h1 h2 h3 hcols
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨cVj2, hcVj2_def, hcolCheck⟩
    replace hcolCheck := forceNat_elim hcolCheck; rcases hcolCheck with ⟨qWj, hqWj_def, hcolCheck⟩
    rw [Bool.and_eq_true, nat_ble_iff, nat_ble_iff] at hcolCheck
    rcases hcolCheck with ⟨hcVj_le, hineq⟩
    rw [← hcVj2_def, ← hqWj_def] at hcVj_le hineq
    clear hcVj2_def hqWj_def
    have h5' : 1024 < 5 * dQ := by simpa only [nat_mul_eq] using nat_ble_false_iff.mp h5
    have hm5Q_eq : m5Q = 5 * dQ - 1024 := by simpa only [nat_sub_eq, nat_mul_eq] using hm5Q_def.symm
    let xQ : ℤ := B.toMat 0 j * (t0 : ℤ) + B.toMat 1 j * (t1 : ℤ) +
      B.toMat 2 j * (t2 : ℤ) + B.toMat 3 j * (t3 : ℤ)
    have hbθ : bj ⬝ᵥ θ = (xQ : ℝ) / 1024 := by
      simp [bj, θ, xQ, dotProduct, Fin.sum_univ_four]; ring
    have hrem_eq : rem = intModNat xQ 1024 := by
      have hb0 : b0 = intModNat (B.toMat 0 j) 1024 := congrArg Col4Nat.r0 hbq_eq
      have hb1 : b1 = intModNat (B.toMat 1 j) 1024 := congrArg Col4Nat.r1 hbq_eq
      have hb2 : b2 = intModNat (B.toMat 2 j) 1024 := congrArg Col4Nat.r2 hbq_eq
      have hb3 : b3 = intModNat (B.toMat 3 j) 1024 := congrArg Col4Nat.r3 hbq_eq
      rw [← hrem_def]; simp only [nat_mod_eq, nat_add_eq, nat_mul_eq]
      apply nat_mod_1024_eq_intModNat_of_cong
      simp only [Nat.cast_add, Nat.cast_mul, hb0, hb1, hb2, hb3]
      rw [intModNat_eq_emod _ (by decide), intModNat_eq_emod _ (by decide),
          intModNat_eq_emod _ (by decide), intModNat_eq_emod _ (by decide)]
      exact int_sum4_mod 1024 (B.toMat 0 j) (B.toMat 1 j) (B.toMat 2 j) (B.toMat 3 j) _ _ _ _
    have hdQ_eq : dQ = (if intModNat xQ 1024 ≤ 1024 - intModNat xQ 1024
        then intModNat xQ 1024 else 1024 - intModNat xQ 1024) := by
      rw [← hdQ_def, ite_ble_sub, hrem_eq]
    have hdist : distInt (bj ⬝ᵥ θ) = (dQ : ℝ) / 1024 := by
      rw [hbθ, hdQ_eq]; exact distInt_int_div_nat xQ (by decide)
    have hqR_eq : vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ vecIntToReal c) = (qNat : ℝ) := by
      rw [← vecIntToReal_mulVec, vecIntToReal_dot, hq_eq, Int.cast_natCast]
    have hqR_pos : (0 : ℝ) < vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ vecIntToReal c) := by
      rw [hqR_eq]; exact_mod_cast hq_pos
    rcases hg.lifted_cauchy_schwarz bj η hcη0 hqR_pos with ⟨_, hlcs⟩
    change ((dG : ℤ) : ℝ) * _ * (bj ⬝ᵥ η) ^ 2 ≤ _ at hlcs
    push_cast at hlcs
    rw [hqR_eq] at hlcs
    have hbj_eq : bj = vecIntToReal (fun i ↦ B.toMat i j) := rfl
    have hwR : bj ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj) = ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) := by
      rw [hbj_eq, ← vecIntToReal_mulVec, vecIntToReal_dot, ← hwj_eq, Int.cast_natCast]
    have hcVj_eq : (cVjAbs : ℝ) ^ 2 = (vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj)) ^ 2 := by
      have hdot_int : (adj.toMat *ᵥ fun i ↦ B.toMat i j) 0 * c 0 +
          (adj.toMat *ᵥ fun i ↦ B.toMat i j) 1 * c 1 +
          (adj.toMat *ᵥ fun i ↦ B.toMat i j) 2 * c 2 +
          (adj.toMat *ᵥ fun i ↦ B.toMat i j) 3 * c 3 =
          c ⬝ᵥ (adj.toMat *ᵥ fun i ↦ B.toMat i j) := by
        rw [dotProduct, Fin.sum_univ_four]; ring
      rw [hdot_int] at habs_int
      have hR : (cVjAbs : ℝ) = |vecIntToReal c ⬝ᵥ (matIntToReal adj.toMat *ᵥ bj)| := by
        rw [hbj_eq, ← vecIntToReal_mulVec, vecIntToReal_dot]; exact_mod_cast habs_int
      rw [hR, sq_abs]
    rw [hwR, ← hcVj_eq] at hlcs
    have hdiff_nn : 0 ≤ (qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2 := by
      have h1 : cVjAbs * cVjAbs ≤ qNat * (![w0, w1, w2, w3, w4, w5] j) := by
        simpa only [nat_mul_eq] using hcVj_le
      have h1R : (cVjAbs : ℝ) * (cVjAbs : ℝ) ≤
          (qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) := by exact_mod_cast h1
      have hsq : (cVjAbs : ℝ) ^ 2 = (cVjAbs : ℝ) * (cVjAbs : ℝ) := sq _
      linarith
    have hlcs2 : (dG : ℝ) * (qNat : ℝ) * (bj ⬝ᵥ η) ^ 2 ≤
        ((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2) *
          ((1 / 3) * ((dG : ℝ) / (qNat : ℝ))) :=
      hlcs.trans (mul_le_mul_of_nonneg_left hη_cap hdiff_nn)
    have hineq_nat : 26214400 * (qNat * (![w0, w1, w2, w3, w4, w5] j) - cVjAbs * cVjAbs) ≤
        3 * (qNat * qNat) * (m5Q * m5Q) := by
      simpa only [nat_mul_eq, nat_sub_eq] using hineq
    have hineqR : (26214400 : ℝ) *
        ((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2) ≤
        3 * ((qNat : ℝ) * (qNat : ℝ)) * ((m5Q : ℝ) * (m5Q : ℝ)) := by
      have hsubR : ((qNat * (![w0, w1, w2, w3, w4, w5] j) - cVjAbs * cVjAbs : ℕ) : ℝ) =
          (qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2 := by
        have h1 : cVjAbs * cVjAbs ≤ qNat * (![w0, w1, w2, w3, w4, w5] j) := by
          simpa only [nat_mul_eq] using hcVj_le
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul]; ring
      have h2 : (26214400 : ℝ) *
          ((qNat * (![w0, w1, w2, w3, w4, w5] j) - cVjAbs * cVjAbs : ℕ) : ℝ) ≤
          3 * ((qNat : ℝ) * (qNat : ℝ)) * ((m5Q : ℝ) * (m5Q : ℝ)) := by exact_mod_cast hineq_nat
      rwa [hsubR] at h2
    have hdGR : (0 : ℝ) < (dG : ℝ) := by exact_mod_cast hg.hdG_pos
    have hqR : (0 : ℝ) < (qNat : ℝ) := by exact_mod_cast hq_pos
    have hc26 : (0 : ℝ) < 26214400 := by norm_num
    have hfac_pos : (0 : ℝ) < 3 * (qNat : ℝ) * 26214400 :=
      mul_pos (mul_pos (by norm_num) hqR) hc26
    have hpos_f : (0 : ℝ) < (dG : ℝ) * (qNat : ℝ) * (3 * (qNat : ℝ) * 26214400) :=
      mul_pos (mul_pos hdGR hqR) hfac_pos
    have hsq_le : (bj ⬝ᵥ η) ^ 2 ≤ ((m5Q : ℝ) / 5120) ^ 2 := by
      have hmul : (bj ⬝ᵥ η) ^ 2 * ((dG : ℝ) * (qNat : ℝ) * (3 * (qNat : ℝ) * 26214400)) ≤
          (((m5Q : ℝ) / 5120) ^ 2) * ((dG : ℝ) * (qNat : ℝ) * (3 * (qNat : ℝ) * 26214400)) := by
        calc
          (bj ⬝ᵥ η) ^ 2 * ((dG : ℝ) * (qNat : ℝ) * (3 * (qNat : ℝ) * 26214400))
              = ((dG : ℝ) * (qNat : ℝ) * (bj ⬝ᵥ η) ^ 2) * (3 * (qNat : ℝ) * 26214400) := by ring
          _ ≤ (((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2) *
                ((1 / 3) * ((dG : ℝ) / (qNat : ℝ)))) * (3 * (qNat : ℝ) * 26214400) :=
              mul_le_mul_of_nonneg_right hlcs2 (le_of_lt hfac_pos)
          _ = (dG : ℝ) * ((26214400 : ℝ) *
                ((qNat : ℝ) * ((![w0, w1, w2, w3, w4, w5] j : ℕ) : ℝ) - (cVjAbs : ℝ) ^ 2)) := by
              field_simp [ne_of_gt hqR]
          _ ≤ (dG : ℝ) * (3 * ((qNat : ℝ) * (qNat : ℝ)) * ((m5Q : ℝ) * (m5Q : ℝ))) :=
              mul_le_mul_of_nonneg_left hineqR (le_of_lt hdGR)
          _ = (((m5Q : ℝ) / 5120) ^ 2) * ((dG : ℝ) * (qNat : ℝ) * (3 * (qNat : ℝ) * 26214400)) := by
              ring
      exact le_of_mul_le_mul_right hmul hpos_f
    have hm5Q_nn : (0 : ℝ) ≤ (m5Q : ℝ) / 5120 :=
      div_nonneg (Nat.cast_nonneg m5Q) (by norm_num)
    have habs_le : |bj ⬝ᵥ η| ≤ (m5Q : ℝ) / 5120 := by
      have h1 := sq_le_sq.mp hsq_le
      rwa [abs_of_nonneg hm5Q_nn] at h1
    have hm5QR : (m5Q : ℝ) = 5 * (dQ : ℝ) - 1024 := by
      rw [hm5Q_eq, Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hmargin : distInt (bj ⬝ᵥ θ) - 1 / 5 = (m5Q : ℝ) / 5120 := by rw [hdist, hm5QR]; ring
    linarith
  · rw [ite_bool_true h5] at hcolCheck; cases hcolCheck

lemma checkLiftedRat3_sound
    {B : Mat3x6} {dG : Nat} {adj : Mat3x3}
    (hg : ValidGram 3 B.toMat (gram3 B).toMat adj.toMat (dG : ℤ))
    {bm5 bzb vjMB : Mat3x6Cols}
    (hcols : Col3Spec B.toMat adj.toMat bm5 bzb vjMB)
    {u : Matrix (Fin 2) (Fin 6) ℤ} {A : Matrix (Fin 2) (Fin 3) ℤ}
    {R : Matrix (Fin 3) (Fin 2) ℤ} (hu : u = A * B.toMat) (hAR : A * R = 1)
    {c : Fin 3 → ℤ} {qNat : Nat}
    (hc_prim : IsPrimitiveIntVec c) (hq_pos : 1 ≤ qNat)
    (hAc : A *ᵥ c = 0) (hq_eq : c ⬝ᵥ (adj.toMat *ᵥ c) = (qNat : ℤ))
    {co0 co1 co2 pay : Nat}
    (h0 : inZBSmall co0 = true ∧ zbToInt co0 = c 0)
    (h1 : inZBSmall co1 = true ∧ zbToInt co1 = c 1)
    (h2 : inZBSmall co2 = true ∧ zbToInt co2 = c 2)
    (hok : checkLiftedRat3 bzb co0 co1 co2 pay = true) :
    ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
  unfold checkLiftedRat3 at hok
  rcases forceNat_elim hok with ⟨q, hq_def, hok⟩
  split at hok; · cases hok
  rename_i hq_guard
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, nat_ble_iff] at hq_guard
  rcases hq_guard with ⟨hq_ge2, hq_le64⟩
  rcases forceNat_elim hok with ⟨p1, _, hok⟩
  rcases forceNat_elim hok with ⟨r0, _, hok⟩
  rcases forceNat_elim hok with ⟨p2, _, hok⟩
  rcases forceNat_elim hok with ⟨r1, _, hok⟩
  rcases forceNat_elim hok with ⟨r2, _, hok⟩
  split at hok; · cases hok
  rename_i hr_guard
  rcases forceNat_elim hok with ⟨qm1ZB, hqm1_def, hok⟩
  have hqm : qm1ZB = Nat.mul (Nat.sub q 1) ZB := hqm1_def.symm
  have hq1 : 1 ≤ q := by omega
  rcases bzb with ⟨bc0, bc1, bc2, bc3, bc4, bc5⟩
  dsimp only at hok
  simp only [Bool.and_eq_true, nat_beq_iff] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hcdot, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩
  let θ : Fin 3 → ℝ := ![(r0 : ℝ) / (q : ℝ), (r1 : ℝ) / (q : ℝ), (r2 : ℝ) / (q : ℝ)]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_nz : (q : ℝ) ≠ 0 := ne_of_gt hqR_pos
  have hmod_eq_intMod : ∀ {S : ℤ} {M : ℕ}, (M : ℤ) % (q : ℤ) = S % (q : ℤ) →
      M % q = intModNat S q := by
    intro S M hcong
    have h1 : ((intModNat S q : ℕ) : ℤ) = S % (q : ℤ) := intModNat_eq_emod S (by omega)
    have h2 : ((M % q : ℕ) : ℤ) = (M : ℤ) % (q : ℤ) := by norm_cast
    have h3 : ((M % q : ℕ) : ℤ) = ((intModNat S q : ℕ) : ℤ) := by rw [h2, h1, hcong]
    exact_mod_cast h3
  have hcdist0 : distInt (vecIntToReal c ⬝ᵥ θ) = 0 := by
    let S : ℤ := c 0 * (r0 : ℤ) + c 1 * (r1 : ℤ) + c 2 * (r2 : ℤ)
    have hcθ : vecIntToReal c ⬝ᵥ θ = (S : ℝ) / (q : ℝ) := by
      simp [θ, vecIntToReal, S, dotProduct, Fin.sum_univ_three]
      field_simp [hqR_nz]
    have hS_mod : intModNat S q = 0 := by
      rw [← hcdot]; simp only [nat_mod_eq, nat_add_eq, nat_mul_eq]
      symm; apply hmod_eq_intMod
      simp only [Nat.cast_add, Nat.cast_mul]
      have hm0 := zbModQ_eq_emod co0 hq1 hqm; rw [h0.2] at hm0
      have hm1 := zbModQ_eq_emod co1 hq1 hqm; rw [h1.2] at hm1
      have hm2 := zbModQ_eq_emod co2 hq1 hqm; rw [h2.2] at hm2
      rw [hm0, hm1, hm2]
      exact int_sum3_mod (q : ℤ) (c 0) (c 1) (c 2) _ _ _
    rw [hcθ]
    have hd := distInt_int_div_nat S hq1
    dsimp only at hd; rw [hS_mod] at hd; simpa using hd
  rcases hg.exists_approx_d3 hAR hc_prim (by omega : 0 < (qNat : ℤ)) hAc hq_eq θ with
    ⟨φ, z, _, hη_bd⟩
  rw [hcdist0] at hη_bd
  have hη0_quad : (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z) ⬝ᵥ
      (matIntToReal (gram3 B).toMat *ᵥ (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z)) = 0 := by
    apply le_antisymm _ (hg.gram_quad_nonneg _)
    exact le_of_le_of_eq hη_bd (by ring)
  have hη0 : θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z = 0 :=
    hg.eq_zero_of_gram_quad_eq_zero hη0_quad
  apply exists_fifth_point_of_col_bounds hu θ φ z
  intro j
  let bj : Fin 3 → ℝ := fun i ↦ (B.toMat i j : ℝ)
  change |bj ⬝ᵥ (θ - (matIntToReal A)ᵀ *ᵥ φ - vecIntToReal z)| ≤ distInt (bj ⬝ᵥ θ) - 1 / 5
  rw [hη0, dotProduct_zero, abs_zero]
  have hcolSpec := hcols j
  have hcolCheck : checkLiftedRat3Col ((Mat3x6Cols.mk bc0 bc1 bc2 bc3 bc4 bc5).col j.val)
      q qm1ZB r0 r1 r2 = true := by
    rcases j with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
    · omega
  rcases hbc : (Mat3x6Cols.mk bc0 bc1 bc2 bc3 bc4 bc5).col j.val with ⟨b0, b1, b2⟩
  rw [hbc] at hcolCheck
  rcases hcolSpec with ⟨_, hb0_s, hb1_s, hb2_s, _, _, _⟩
  rw [hbc] at hb0_s hb1_s hb2_s
  unfold checkLiftedRat3Col at hcolCheck
  rw [nat_ble_iff, nat_mul_eq] at hcolCheck
  let xQ : ℤ := B.toMat 0 j * (r0 : ℤ) + B.toMat 1 j * (r1 : ℤ) + B.toMat 2 j * (r2 : ℤ)
  have hbθ : bj ⬝ᵥ θ = (xQ : ℝ) / (q : ℝ) := by
    simp [bj, θ, xQ, dotProduct, Fin.sum_univ_three]
    field_simp [hqR_nz]
  let rem := Nat.mod (Nat.add (Nat.add
    (Nat.mul (zbModQ b0 q qm1ZB) r0)
    (Nat.mul (zbModQ b1 q qm1ZB) r1))
    (Nat.mul (zbModQ b2 q qm1ZB) r2)) q
  have hrem_eq : rem = intModNat xQ q := by
    change _ % q = _
    simp only [nat_add_eq, nat_mul_eq]
    apply hmod_eq_intMod
    simp only [Nat.cast_add, Nat.cast_mul]
    have hm0 := zbModQ_eq_emod b0 hq1 hqm; rw [hb0_s.2] at hm0
    have hm1 := zbModQ_eq_emod b1 hq1 hqm; rw [hb1_s.2] at hm1
    have hm2 := zbModQ_eq_emod b2 hq1 hqm; rw [hb2_s.2] at hm2
    rw [hm0, hm1, hm2]
    exact int_sum3_mod (q : ℤ) (B.toMat 0 j) (B.toMat 1 j) (B.toMat 2 j) _ _ _
  let d := if Nat.ble rem (Nat.sub q rem) then rem else Nat.sub q rem
  have hd_eq : d = (if intModNat xQ q ≤ q - intModNat xQ q
      then intModNat xQ q else q - intModNat xQ q) := by
    change (if Nat.ble rem (Nat.sub q rem) then rem else Nat.sub q rem) = _
    rw [ite_ble_sub, hrem_eq]
  have hdist : distInt (bj ⬝ᵥ θ) = (d : ℝ) / (q : ℝ) := by
    rw [hbθ, hd_eq]; exact distInt_int_div_nat xQ hq1
  have hqdR : (q : ℝ) ≤ 5 * (d : ℝ) := by exact_mod_cast hcolCheck
  have h15 : (1 : ℝ) / 5 ≤ distInt (bj ⬝ᵥ θ) := by
    rw [hdist, div_le_div_iff₀ (by norm_num) hqR_pos]; linarith
  linarith


end TruthMines.LonelyRunnerCodimensionFour
