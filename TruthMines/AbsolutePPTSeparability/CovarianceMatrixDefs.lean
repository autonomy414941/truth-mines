import TruthMines.AbsolutePPTSeparability.FrobeniusWitnessBound

/-!
# Bipartite Partial Traces, Cross-Covariance Matrices, Nuclear Norm, and Separable States

Faithful Lean 4 formalization of the bipartite cross-covariance matrix `C(ρ, A, B)` and its trace
(nuclear) norm `‖C(ρ, A, B)‖_Tr` from O. Gittsovich, O. Gühne, P. Hyllus, and J. Eisert,
*"Unifying several separability conditions using the covariance matrix criterion"*,
*Phys. Rev. A* **78**, 052319 (2008) (`arXiv:0803.0757`, Section II & Proposition IV.2):

- `kron A B`: Kronecker tensor product `A ⊗ B` on `Matrix (α × β) (α × β) ℂ`.
- `partialTraceB ρ` (`ρ_A = Tr_B(ρ)`) and `partialTraceA ρ` (`ρ_B = Tr_A(ρ)`).
- `IsOrthonormalHermitianFamily A`: Hilbert–Schmidt orthonormal Hermitian observable families
  (`(A k).IsHermitian` and `Tr(A_k A_l) = δ_{k, l}`).
- `crossCovarianceMatrix ρ A B`: the real `κA × κB` cross-covariance matrix
  `C_{i, j} = Re Tr(ρ (A_i ⊗ B_j)) - Re Tr(ρ_A A_i) · Re Tr(ρ_B B_j)`.
- `nuclearNorm C`: the trace (nuclear / Schatten-1) norm `‖C‖_Tr = ∑_j √(λ_j(Cᵀ C))`, together with
  the singular-vector rotation theorem `exists_orthonormal_diag_sum_eq_nuclearNorm` producing
  Hilbert–Schmidt orthonormal Hermitian families `A', B'` on a common finite index type such that
  `nuclearNorm (crossCovarianceMatrix ρ A B) = ∑ s, crossCovarianceMatrix ρ A' B' s s`.
- `pureProductState ψ φ` and `IsSeparableState ρ`: standard convex hull of normalized pure product
  projections `|ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Kronecker tensor product `A ⊗ B` on `Matrix (α × β) (α × β) ℂ`. -/
def kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

@[simp]
theorem kron_apply {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) (p q : α × β) :
    kron A B p q = A p.1 q.1 * B p.2 q.2 := rfl

theorem kron_conjTranspose {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext p q
  simp [Matrix.conjTranspose_apply]

theorem kron_isHermitian {α β : Type*} {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kron A B).IsHermitian := by
  change (kron A B)ᴴ = kron A B
  rw [kron_conjTranspose, hA.eq, hB.eq]

theorem kron_mul {α β : Type*} [Fintype α] [Fintype β]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, kron_apply, Fintype.sum_prod_type]
  calc (∑ a : α, ∑ b : β, (A₁ i₁ a * B₁ j₁ b) * (A₂ a i₂ * B₂ b j₂))
      = ∑ a : α, (A₁ i₁ a * A₂ a i₂) * (∑ b : β, B₁ j₁ b * B₂ b j₂) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a : α, A₁ i₁ a * A₂ a i₂) * (∑ b : β, B₁ j₁ b * B₂ b j₂) := by
        rw [← Finset.sum_mul]

theorem kron_trace {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, kron_apply, Fintype.sum_prod_type]
  calc (∑ a : α, ∑ b : β, A a a * B b b)
      = ∑ a : α, A a a * (∑ b : β, B b b) :=
        Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ a : α, A a a) * (∑ b : β, B b b) := (Finset.sum_mul _ _ _).symm

theorem swapBipartite_kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    swapBipartite (kron A B) = kron B A := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp [swapBipartite_apply, kron_apply, mul_comm]

/-- Reduced state `ρ_A = Tr_B(ρ)` on the first subsystem `α`. -/
def partialTraceB {α β : Type*} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun i₁ i₂ => ∑ j : β, ρ (i₁, j) (i₂, j)

/-- Reduced state `ρ_B = Tr_A(ρ)` on the second subsystem `β`. -/
def partialTraceA {α β : Type*} [Fintype α]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun j₁ j₂ => ∑ i : α, ρ (i, j₁) (i, j₂)

@[simp]
theorem partialTraceB_apply {α β : Type*} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) (i₁ i₂ : α) :
    partialTraceB ρ i₁ i₂ = ∑ j : β, ρ (i₁, j) (i₂, j) := rfl

@[simp]
theorem partialTraceA_apply {α β : Type*} [Fintype α]
    (ρ : Matrix (α × β) (α × β) ℂ) (j₁ j₂ : β) :
    partialTraceA ρ j₁ j₂ = ∑ i : α, ρ (i, j₁) (i, j₂) := rfl

theorem partialTraceB_isHermitian {α β : Type*} [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceB ρ).IsHermitian := by
  ext i₁ i₂
  simp only [Matrix.conjTranspose_apply, partialTraceB_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (congrFun hρ.eq (i₁, j)) (i₂, j)
  simpa [Matrix.conjTranspose_apply] using h

theorem partialTraceA_isHermitian {α β : Type*} [Fintype α]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceA ρ).IsHermitian := by
  ext j₁ j₂
  simp only [Matrix.conjTranspose_apply, partialTraceA_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun hρ.eq (i, j₁)) (i, j₂)
  simpa [Matrix.conjTranspose_apply] using h

theorem partialTraceB_trace {α β : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) :
    (partialTraceB ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

theorem partialTraceA_trace {α β : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) :
    (partialTraceA ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceA_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_mul_kron_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (A : Matrix α α ℂ) :
    (ρ * kron A (1 : Matrix β β ℂ)).trace = (partialTraceB ρ * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron_apply, partialTraceB_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_eq_single j₁]
  · simp
  · intro j₂ _ hj₂; simp [hj₂]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem partialTraceB_swapBipartite {α β : Type*} [Fintype α]
    (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (swapBipartite ρ) = partialTraceA ρ := by
  ext j₁ j₂; rfl

theorem partialTraceA_swapBipartite {α β : Type*} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceA (swapBipartite ρ) = partialTraceB ρ := by
  ext i₁ i₂; rfl

theorem trace_mul_one_kron {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (ρ : Matrix (α × β) (α × β) ℂ) (B : Matrix β β ℂ) :
    (ρ * kron (1 : Matrix α α ℂ) B).trace = (partialTraceA ρ * B).trace := by
  rw [← swapBipartite_trace, swapBipartite_mul, swapBipartite_kron,
    trace_mul_kron_one, partialTraceB_swapBipartite]

/-- A family of matrices `A : κ → Matrix α α ℂ` is a Hilbert–Schmidt orthonormal Hermitian
observable family if every `A k` is Hermitian and `Tr(A_k A_l) = δ_{k, l}`. -/
def IsOrthonormalHermitianFamily {α κ : Type*} [Fintype α] [DecidableEq κ]
    (A : κ → Matrix α α ℂ) : Prop :=
  (∀ k : κ, (A k).IsHermitian) ∧
    ∀ k l : κ, (A k * A l).trace = if k = l then 1 else 0

theorem isHermitian_mul_trace_im_eq_zero {α : Type*} [Fintype α]
    {X Y : Matrix α α ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace.im = 0 := by
  have hconj : star (X * Y).trace = (X * Y).trace := by
    calc star (X * Y).trace
        = ((X * Y)ᴴ).trace := (Matrix.trace_conjTranspose (X * Y)).symm
      _ = (Yᴴ * Xᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (Y * X).trace := by rw [hX.eq, hY.eq]
      _ = (X * Y).trace := Matrix.trace_mul_comm Y X
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem isHermitian_mul_trace_eq_re {α : Type*} [Fintype α]
    {X Y : Matrix α α ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace = (((X * Y).trace.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp
  · simp [isHermitian_mul_trace_im_eq_zero hX hY]

/-- Universal Hilbert–Schmidt Bessel inequality against an orthonormal Hermitian family `A`:
for any complex matrix `X`, `∑ k, Complex.normSq ((A k * X).trace) ≤ (Xᴴ * X).trace.re`. -/
theorem bessel_sum_normSq_trace_le {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {A : κ → Matrix α α ℂ} (hA : IsOrthonormalHermitianFamily A)
    (X : Matrix α α ℂ) :
    (∑ k : κ, Complex.normSq ((A k * X).trace)) ≤ (Xᴴ * X).trace.re := by
  let c : κ → ℂ := fun k => (A k * X).trace
  let S : Matrix α α ℂ := ∑ k : κ, c k • A k
  let R : Matrix α α ℂ := X - S
  have hnn : 0 ≤ (Rᴴ * R).trace.re := trace_conjTranspose_mul_self_re_nonneg R
  have hS_conj : Sᴴ = ∑ k : κ, star (c k) • A k := by
    dsimp only [S]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Matrix.conjTranspose_smul, (hA.1 k).eq]
  have hSX : (Sᴴ * X).trace = ∑ k : κ, (Complex.normSq (c k) : ℂ) := by
    rw [hS_conj, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    change star (c k) * c k = (Complex.normSq (c k) : ℂ)
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hXS : (Xᴴ * S).trace = ∑ k : κ, (Complex.normSq (c k) : ℂ) := by
    have hc : (Xᴴ * S).trace = star (Sᴴ * X).trace := by
      calc (Xᴴ * S).trace
          = ((Sᴴ * X)ᴴ).trace := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = star (Sᴴ * X).trace := Matrix.trace_conjTranspose (Sᴴ * X)
    rw [hc, hSX, star_sum]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hSS : (Sᴴ * S).trace = ∑ k : κ, (Complex.normSq (c k) : ℂ) := by
    dsimp only [S]
    rw [hS_conj, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        hA.2 k k, smul_eq_mul, smul_eq_mul]
      simp only [↓reduceIte, mul_one]
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    · intro l _ hlk
      have hne : k ≠ l := hlk.symm
      simp [Matrix.smul_mul, Matrix.mul_smul, hA.2 k l, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRR : (Rᴴ * R).trace = (Xᴴ * X).trace - ∑ k : κ, (Complex.normSq (c k) : ℂ) := by
    dsimp only [R]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hSX, hXS, hSS]
    ring
  have hre := congrArg Complex.re hRR
  simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re] at hre
  linarith

/-- Real Hermitian Bessel inequality: for any Hermitian `X` and orthonormal Hermitian family `A`,
`∑ k, ((X * A k).trace.re) ^ 2 ≤ (X * X).trace.re`. -/
theorem bessel_sum_re_sq_trace_le {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {A : κ → Matrix α α ℂ} (hA : IsOrthonormalHermitianFamily A)
    {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    (∑ k : κ, ((X * A k).trace.re) ^ 2) ≤ (X * X).trace.re := by
  have hb := bessel_sum_normSq_trace_le hA X
  rw [hX.eq] at hb
  have hterm : ∀ k : κ, Complex.normSq ((A k * X).trace) = ((X * A k).trace.re) ^ 2 := fun k => by
    rw [Matrix.trace_mul_comm (A k) X]
    have him := isHermitian_mul_trace_im_eq_zero hX (hA.1 k)
    rw [Complex.normSq_apply, him]
    ring
  simp_rw [hterm] at hb
  exact hb

/-- Real cross-covariance matrix `C(ρ, A, B)_{i, j} = Re Tr(ρ (A_i ⊗ B_j)) -
Re Tr(ρ_A A_i) · Re Tr(ρ_B B_j)` (Gittsovich et al., *Phys. Rev. A* 78, 052319 (2008), Def. II.2). -/
def crossCovarianceMatrix {α β κA κB : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (A : κA → Matrix α α ℂ) (B : κB → Matrix β β ℂ) : Matrix κA κB ℝ :=
  Matrix.of fun i j =>
    (ρ * kron (A i) (B j)).trace.re -
      (partialTraceB ρ * A i).trace.re * (partialTraceA ρ * B j).trace.re

@[simp]
theorem crossCovarianceMatrix_apply {α β κA κB : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (A : κA → Matrix α α ℂ) (B : κB → Matrix β β ℂ) (i : κA) (j : κB) :
    crossCovarianceMatrix ρ A B i j =
      (ρ * kron (A i) (B j)).trace.re -
        (partialTraceB ρ * A i).trace.re * (partialTraceA ρ * B j).trace.re := rfl

theorem crossCovarianceMatrix_swapBipartite {α β κA κB : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ)
    (A : κA → Matrix α α ℂ) (B : κB → Matrix β β ℂ) :
    crossCovarianceMatrix (swapBipartite ρ) B A = (crossCovarianceMatrix ρ A B)ᵀ := by
  ext j i
  simp only [crossCovarianceMatrix_apply, Matrix.transpose_apply,
    partialTraceB_swapBipartite, partialTraceA_swapBipartite]
  have h1 : (swapBipartite ρ * kron (B j) (A i)).trace = (ρ * kron (A i) (B j)).trace := by
    rw [← swapBipartite_kron, ← swapBipartite_mul, swapBipartite_trace]
  rw [h1]
  ring

theorem gram_isHermitian {κA κB : Type*} [Fintype κA]
    (C : Matrix κA κB ℝ) : (Cᵀ * C).IsHermitian := by
  ext j₁ j₂
  simp [Matrix.mul_apply, mul_comm]

theorem gram_eigenvalues_nonneg {κA κB : Type*} [Fintype κA] [Fintype κB] [DecidableEq κB]
    (C : Matrix κA κB ℝ) (j : κB) :
    0 ≤ (gram_isHermitian C).eigenvalues j := by
  let hH := gram_isHermitian C
  let lam : κB → ℝ := hH.eigenvalues
  let V : Matrix κB κB ℝ := (hH.eigenvectorUnitary : Matrix κB κB ℝ)
  have hV_mem : V ∈ Matrix.unitaryGroup κB ℝ := hH.eigenvectorUnitary.2
  have hV_inv : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hspec : Cᵀ * C = V * Matrix.diagonal lam * Vᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [V, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hdiag : (C * V)ᵀ * (C * V) = Matrix.diagonal lam := by
    calc (C * V)ᵀ * (C * V)
        = Vᵀ * (Cᵀ * C) * V := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * (V * Matrix.diagonal lam * Vᵀ) * V := by rw [hspec]
      _ = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hV_inv, Matrix.one_mul, Matrix.mul_one]
  have hjj : ((C * V)ᵀ * (C * V)) j j = lam j := by
    rw [hdiag, Matrix.diagonal_apply_eq]
  have hsos : ((C * V)ᵀ * (C * V)) j j = ∑ i : κA, ((C * V) i j) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
  change 0 ≤ lam j
  rw [← hjj, hsos]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Trace (nuclear / Schatten-1) norm `‖C‖_Tr = Tr √(Cᵀ C) = ∑_j √(λ_j(Cᵀ C))` of a real matrix
`C : Matrix κA κB ℝ`. -/
noncomputable def nuclearNorm {κA κB : Type*} [Fintype κA] [Fintype κB] [DecidableEq κB]
    (C : Matrix κA κB ℝ) : ℝ :=
  ∑ j : κB, Real.sqrt ((gram_isHermitian C).eigenvalues j)

theorem nuclearNorm_nonneg {κA κB : Type*} [Fintype κA] [Fintype κB] [DecidableEq κB]
    (C : Matrix κA κB ℝ) : 0 ≤ nuclearNorm C :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem isOrthonormalHermitianFamily_orthoLinearComb
    {γ κ ι : Type*} [Fintype γ] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {G : κ → Matrix γ γ ℂ} (hG : IsOrthonormalHermitianFamily G)
    (W : ι → κ → ℝ)
    (hW : ∀ s t : ι, (∑ k : κ, W s k * W t k) = if s = t then 1 else 0) :
    IsOrthonormalHermitianFamily (fun s : ι => ∑ k : κ, (W s k : ℂ) • G k) := by
  refine ⟨fun s => ?_, fun s t => ?_⟩
  · change (∑ k : κ, (W s k : ℂ) • G k)ᴴ = ∑ k : κ, (W s k : ℂ) • G k
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Matrix.conjTranspose_smul, (hG.1 k).eq]; simp
  · rw [Matrix.sum_mul, Matrix.trace_sum]
    trans ∑ k : κ, ((W s k * W t k : ℝ) : ℂ)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          hG.2 k k, smul_eq_mul, smul_eq_mul]
        simp only [↓reduceIte, mul_one]; push_cast; ring
      · intro l _ hlk
        have hne : k ≠ l := hlk.symm
        simp [Matrix.smul_mul, Matrix.mul_smul, hG.2 k l, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hsum : (∑ k : κ, ((W s k * W t k : ℝ) : ℂ)) =
          (((∑ k : κ, W s k * W t k) : ℝ) : ℂ) := by push_cast; rfl
      rw [hsum, hW s t]
      split_ifs <;> simp

/-- Singular-vector rotation reduction: for any Hilbert–Schmidt orthonormal Hermitian families
`A : κA → Matrix α α ℂ` and `B : κB → Matrix β β ℂ`, there exist a finite subset `S : Finset κB`
and rotated orthonormal Hermitian families `A' : ↥S → Matrix α α ℂ`, `B' : ↥S → Matrix β β ℂ`
such that `nuclearNorm (crossCovarianceMatrix ρ A B) = ∑ s : ↥S, crossCovarianceMatrix ρ A' B' s s`. -/
theorem exists_orthonormal_diag_sum_eq_nuclearNorm
    {α β κA κB : Type*} [Fintype α] [Fintype β] [Fintype κA] [DecidableEq κA]
    [Fintype κB] [DecidableEq κB]
    (ρ : Matrix (α × β) (α × β) ℂ)
    {A : κA → Matrix α α ℂ} {B : κB → Matrix β β ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    ∃ (S : Finset κB) (A' : ↥S → Matrix α α ℂ) (B' : ↥S → Matrix β β ℂ),
      IsOrthonormalHermitianFamily A' ∧
      IsOrthonormalHermitianFamily B' ∧
      nuclearNorm (crossCovarianceMatrix ρ A B) =
        ∑ s : ↥S, crossCovarianceMatrix ρ A' B' s s := by
  classical
  let C : Matrix κA κB ℝ := crossCovarianceMatrix ρ A B
  let hH := gram_isHermitian C
  let lam : κB → ℝ := hH.eigenvalues
  let V : Matrix κB κB ℝ := (hH.eigenvectorUnitary : Matrix κB κB ℝ)
  have hV_mem : V ∈ Matrix.unitaryGroup κB ℝ := hH.eigenvectorUnitary.2
  have hV_inv : Vᵀ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hspec : Cᵀ * C = V * Matrix.diagonal lam * Vᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [V, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hgram : (C * V)ᵀ * (C * V) = Matrix.diagonal lam := by
    calc (C * V)ᵀ * (C * V)
        = Vᵀ * (Cᵀ * C) * V := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * (V * Matrix.diagonal lam * Vᵀ) * V := by rw [hspec]
      _ = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hV_inv, Matrix.one_mul, Matrix.mul_one]
  let S : Finset κB := Finset.univ.filter (fun j => 0 < lam j)
  let Ucol : ↥S → κA → ℝ := fun s i => (Real.sqrt (lam s.1))⁻¹ * (C * V) i s.1
  let Vcol : ↥S → κB → ℝ := fun s j => V j s.1
  have hU_ortho : ∀ s t : ↥S, (∑ i : κA, Ucol s i * Ucol t i) = if s = t then 1 else 0 := by
    intro s t
    have hs_pos : 0 < lam s.1 := (Finset.mem_filter.mp s.2).2
    have hgt : (∑ i : κA, (C * V) i s.1 * (C * V) i t.1) = Matrix.diagonal lam s.1 t.1 := by
      have h1 := congrFun (congrFun hgram s.1) t.1
      rw [Matrix.mul_apply] at h1
      simpa only [Matrix.transpose_apply] using h1
    have hpull : (∑ i : κA, Ucol s i * Ucol t i) =
        (Real.sqrt (lam s.1))⁻¹ * (Real.sqrt (lam t.1))⁻¹ *
          (∑ i : κA, (C * V) i s.1 * (C * V) i t.1) := by
      dsimp only [Ucol]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull, hgt]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      have hsq : Real.sqrt (lam s.1) * Real.sqrt (lam s.1) = lam s.1 :=
        Real.mul_self_sqrt (le_of_lt hs_pos)
      have hne : Real.sqrt (lam s.1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
      field_simp [hne]
      linarith
    · have hne_val : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hne_val]
  have hV_ortho : ∀ s t : ↥S, (∑ j : κB, Vcol s j * Vcol t j) = if s = t then 1 else 0 := by
    intro s t
    have hv := congrFun (congrFun hV_inv s.1) t.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hv
    dsimp only [Vcol]
    rw [hv]
    by_cases hst : s = t
    · subst hst; simp
    · have hne_val : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hne_val]
  let A' : ↥S → Matrix α α ℂ := fun s => ∑ i : κA, (Ucol s i : ℂ) • A i
  let B' : ↥S → Matrix β β ℂ := fun s => ∑ j : κB, (Vcol s j : ℂ) • B j
  refine ⟨S, A', B', isOrthonormalHermitianFamily_orthoLinearComb hA Ucol hU_ortho,
    isOrthonormalHermitianFamily_orthoLinearComb hB Vcol hV_ortho, ?_⟩
  have hbilin : ∀ s : ↥S,
      crossCovarianceMatrix ρ A' B' s s =
        ∑ i : κA, ∑ j : κB, Ucol s i * C i j * Vcol s j := fun s => by
    have hkron_lin : kron (A' s) (B' s) =
        ∑ i : κA, ∑ j : κB, ((Ucol s i * Vcol s j : ℝ) : ℂ) • kron (A i) (B j) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [A', B', kron_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have h1 : (ρ * kron (A' s) (B' s)).trace.re =
        ∑ i : κA, ∑ j : κB, Ucol s i * Vcol s j * (ρ * kron (A i) (B j)).trace.re := by
      rw [hkron_lin, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp [Complex.mul_re]
    have h2 : (partialTraceB ρ * A' s).trace.re =
        ∑ i : κA, Ucol s i * (partialTraceB ρ * A i).trace.re := by
      dsimp only [A']
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    have h3 : (partialTraceA ρ * B' s).trace.re =
        ∑ j : κB, Vcol s j * (partialTraceA ρ * B j).trace.re := by
      dsimp only [B']
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    rw [crossCovarianceMatrix_apply, h1, h2, h3]
    have hprod_sum : (∑ i : κA, Ucol s i * (partialTraceB ρ * A i).trace.re) *
        (∑ j : κB, Vcol s j * (partialTraceA ρ * B j).trace.re) =
        ∑ i : κA, ∑ j : κB,
          (Ucol s i * (partialTraceB ρ * A i).trace.re) *
            (Vcol s j * (partialTraceA ρ * B j).trace.re) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hprod_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = Ucol s i * (crossCovarianceMatrix ρ A B i j) * Vcol s j
    rw [crossCovarianceMatrix_apply]; ring
  have hs_eval : ∀ s : ↥S, crossCovarianceMatrix ρ A' B' s s = Real.sqrt (lam s.1) := fun s => by
    rw [hbilin s]
    have hs_pos : 0 < lam s.1 := (Finset.mem_filter.mp s.2).2
    have hCV : ∀ i : κA, (∑ j : κB, Ucol s i * C i j * Vcol s j) =
        (Real.sqrt (lam s.1))⁻¹ * ((C * V) i s.1) ^ 2 := fun i => by
      have hmul : (C * V) i s.1 = ∑ j : κB, C i j * Vcol s j := rfl
      dsimp only [Ucol]
      calc (∑ j : κB, ((Real.sqrt (lam s.1))⁻¹ * (C * V) i s.1) * C i j * Vcol s j)
          = (Real.sqrt (lam s.1))⁻¹ * (C * V) i s.1 * (∑ j : κB, C i j * Vcol s j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (Real.sqrt (lam s.1))⁻¹ * ((C * V) i s.1) ^ 2 := by rw [← hmul]; ring
    simp_rw [hCV, ← Finset.mul_sum]
    have hsq_sum : (∑ i : κA, ((C * V) i s.1) ^ 2) = lam s.1 := by
      have h1 := congrFun (congrFun hgram s.1) s.1
      rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h1
      simpa only [Matrix.transpose_apply, sq] using h1
    rw [hsq_sum]
    have hne : Real.sqrt (lam s.1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
    have hsq : Real.sqrt (lam s.1) * Real.sqrt (lam s.1) = lam s.1 :=
      Real.mul_self_sqrt (le_of_lt hs_pos)
    field_simp [hne]
    linarith
  simp_rw [hs_eval]
  rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => Real.sqrt (lam j))]
  unfold nuclearNorm
  change (∑ j : κB, Real.sqrt (lam j)) = ∑ j ∈ S, Real.sqrt (lam j)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  intro j _ hj
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
  have h0 : lam j = 0 := le_antisymm hj (gram_eigenvalues_nonneg C j)
  rw [h0, Real.sqrt_zero]

/-- Rank-1 projector `|ψ⟩⟨ψ|` associated to a vector `ψ : α → ℂ`. -/
def pureStateProj {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i₁ i₂ => ψ i₁ * star (ψ i₂)

/-- Pure product projector `|ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|` on `Matrix (α × β) (α × β) ℂ`. -/
def pureProductState {α β : Type*} (ψ : α → ℂ) (φ : β → ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  kron (pureStateProj ψ) (pureStateProj φ)

/-- A bipartite quantum state `ρ` is **separable** if it is a convex combination of normalized pure
product projections `|ψ_t⟩⟨ψ_t| ⊗ |φ_t⟩⟨φ_t|` (`∑_i ‖ψ_t i‖^2 = 1`, `∑_j ‖φ_t j‖^2 = 1`). -/
def IsSeparableState {α β : Type*} [Fintype α] [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → α → ℂ) (φ : Fin k → β → ℂ),
    (∀ t, 0 ≤ p t) ∧
    (∑ t : Fin k, p t) = 1 ∧
    (∀ t, (∑ i : α, Complex.normSq (ψ t i)) = 1) ∧
    (∀ t, (∑ j : β, Complex.normSq (φ t j)) = 1) ∧
    ρ = ∑ t : Fin k, (p t : ℂ) • pureProductState (ψ t) (φ t)

end TruthMines.AbsolutePPTSeparability
