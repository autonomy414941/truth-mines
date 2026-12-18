import TruthMines.AbsolutePPTSeparability.CovarianceMatrixDefs
import TruthMines.AbsolutePPTSeparability.OrthogonalRowBessel

/-!
# Two-Copy Bose-Symmetric Extensions, Dual Witnesses, and Affine Right-Inverse Lift

Faithful Lean 4 formalization of the two-copy Bose-symmetric extension separability criterion of
A. C. Doherty, P. A. Parrilo, and F. M. Spedalieri, *"Complete family of separability criteria"*,
*Phys. Rev. A* **69**, 022308 (2004) (`arXiv:quant-ph/0310075`, Section II, Eq. (3)), referenced as
criterion [56] in Section 7 (Outlook) of S. Arunachalam, N. Johnston, and V. Russo,
*"Is Absolute Separability Determined by the Partial Transpose?"*, *Quantum Inf. Comput.*
**15**(7&8), 0694–0720 (2015) (`arXiv:1405.5853v3`):

- `swapB12`, `IsBoseSymmetricTwoCopy`, and `symmProjB12`: tripartite support on
  `ℂ^α ⊗ Sym²(ℂ^β)` inside `(ℂ^α ⊗ ℂ^β) ⊗ ℂ^β`, with the exact projector characterization
  `isBoseSymmetricTwoCopy_iff_mul_symmProj` (`(I_A ⊗ P_{Sym²}) σ = σ ∧ σ (I_A ⊗ P_{Sym²}) = σ`).
- `IsTwoBoseExtendible ρ` and `IsAbsolutelyTwoBoseExtendible ρ`: existence of a positive
  semidefinite Bose-symmetric two-copy extension `σ` with `Tr_{B₂}(σ) = ρ`, and persistence across
  every global unitary conjugate `U ρ Uᴴ` (`U ∈ U(α × β)`).
- `isTwoBoseExtendible_of_isSeparableState`: soundness on all separable quantum states across
  arbitrary finite local dimensions.
- `boseSymmetrize`, `trace_mul_re_nonneg_of_isTwoBoseExtendible`, and
  `isTwoBoseExtendible_of_two_mul_succ_smul_sub_kron_posSemidef`: dual Bose-symmetric entanglement
  witnesses and the exact affine right-inverse extension when `2(n + 1) ρ - ρ_A ⊗ I_n ≥ 0`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Coordinate swap `((a, b₁), b₂) ↦ ((a, b₂), b₁)` exchanging the two copies of subsystem `β` in
`(α × β) × β`. -/
def swapB12 {α β : Type*} (p : (α × β) × β) : (α × β) × β :=
  ((p.1.1, p.2), p.1.2)

@[simp]
theorem swapB12_swapB12 {α β : Type*} (p : (α × β) × β) :
    swapB12 (swapB12 p) = p := by
  rcases p with ⟨⟨a, b₁⟩, b₂⟩; rfl

theorem swapB12_bijective {α β : Type*} :
    Function.Bijective (swapB12 : (α × β) × β → (α × β) × β) :=
  Function.Involutive.bijective swapB12_swapB12

/-- Equiv exchanging the two copies of `β` in `(α × β) × β`. -/
def swapB12Equiv (α β : Type*) : ((α × β) × β) ≃ ((α × β) × β) where
  toFun := swapB12
  invFun := swapB12
  left_inv := swapB12_swapB12
  right_inv := swapB12_swapB12

/-- A tripartite matrix `σ` on `(α × β) × β` is supported on the Bose-symmetric subspace
`ℂ^α ⊗ Sym²(ℂ^β)` if it is invariant on both sides under exchanging the two `β` copies. -/
def IsBoseSymmetricTwoCopy {α β : Type*}
    (σ : Matrix ((α × β) × β) ((α × β) × β) ℂ) : Prop :=
  (∀ p q, σ (swapB12 p) q = σ p q) ∧ (∀ p q, σ p (swapB12 q) = σ p q)

/-- Orthogonal projection `I_α ⊗ P_{Sym²(ℂ^β)} = (1 / 2) • (1 + S_{B₁, B₂})` onto
`ℂ^α ⊗ Sym²(ℂ^β)` (`[DPS04]`, Section II, Eq. (3)). -/
noncomputable def symmProjB12 {α β : Type*} [DecidableEq α] [DecidableEq β] :
    Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.of fun p q =>
    (if p = q then (1 : ℂ) else 0) + (if swapB12 p = q then (1 : ℂ) else 0)

theorem symmProjB12_isHermitian {α β : Type*} [DecidableEq α] [DecidableEq β] :
    (symmProjB12 : Matrix ((α × β) × β) ((α × β) × β) ℂ).IsHermitian := by
  unfold symmProjB12
  refine isHermitian_ofReal_smul (1 / 2) ?_
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_add]
  have h1 : (if q = p then star (1 : ℂ) else star (0 : ℂ)) = if p = q then 1 else 0 := by
    by_cases h : p = q <;> simp [h, eq_comm]
  have h2 : (if swapB12 q = p then star (1 : ℂ) else star (0 : ℂ)) =
      if swapB12 p = q then 1 else 0 := by
    by_cases h : swapB12 p = q
    · subst h; simp [swapB12_swapB12]
    · have h' : swapB12 q ≠ p := fun hqp => h (by rw [← hqp, swapB12_swapB12])
      simp [h, h']
  simp only [apply_ite star]
  rw [h1, h2]

theorem symmProjB12_mul_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix ((α × β) × β) ((α × β) × β) ℂ) (p q : (α × β) × β) :
    (symmProjB12 (α := α) (β := β) * M) p q =
      ((1 / 2 : ℝ) : ℂ) * (M p q + M (swapB12 p) q) := by
  have hdef : (symmProjB12 (α := α) (β := β) * M) p q =
      ((1 / 2 : ℝ) : ℂ) *
        ∑ r : (α × β) × β,
          ((if p = r then (1 : ℂ) else 0) + (if swapB12 p = r then (1 : ℂ) else 0)) * M r q := by
    simp only [symmProjB12, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hdef]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hrp; simp [hrp.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (swapB12 p)]
    · simp
    · intro r _ hrp; simp [hrp.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem mul_symmProjB12_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix ((α × β) × β) ((α × β) × β) ℂ) (p q : (α × β) × β) :
    (M * symmProjB12 (α := α) (β := β)) p q =
      ((1 / 2 : ℝ) : ℂ) * (M p q + M p (swapB12 q)) := by
  have hdef : (M * symmProjB12 (α := α) (β := β)) p q =
      ((1 / 2 : ℝ) : ℂ) *
        ∑ r : (α × β) × β,
          M p r * ((if r = q then (1 : ℂ) else 0) + (if swapB12 r = q then (1 : ℂ) else 0)) := by
    simp only [symmProjB12, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hdef]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hrq; simp [hrq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (swapB12 q)]
    · simp [swapB12_swapB12]
    · intro r _ hrq
      have hne : swapB12 r ≠ q := fun h => hrq (by rw [← h, swapB12_swapB12])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact equivalence with the textbook projector condition
`(I_α ⊗ P_{Sym²}) σ = σ ∧ σ (I_α ⊗ P_{Sym²}) = σ` (`[DPS04]`, Section II, Eq. (3)). -/
theorem isBoseSymmetricTwoCopy_iff_mul_symmProj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (σ : Matrix ((α × β) × β) ((α × β) × β) ℂ) :
    IsBoseSymmetricTwoCopy σ ↔
      symmProjB12 (α := α) (β := β) * σ = σ ∧ σ * symmProjB12 (α := α) (β := β) = σ := by
  constructor
  · rintro ⟨hL, hR⟩
    constructor
    · ext p q; rw [symmProjB12_mul_apply, hL p q]; push_cast; ring
    · ext p q; rw [mul_symmProjB12_apply, hR p q]; push_cast; ring
  · rintro ⟨hL, hR⟩
    have hhalf : ((1 / 2 : ℝ) : ℂ) = 2⁻¹ := by push_cast; norm_num
    constructor
    · intro p q
      have h1 := congrFun (congrFun hL p) q
      rw [symmProjB12_mul_apply, hhalf] at h1
      linear_combination 2 * h1
    · intro p q
      have h2 := congrFun (congrFun hR p) q
      rw [mul_symmProjB12_apply, hhalf] at h2
      linear_combination 2 * h2

/-- A bipartite operator `ρ` on `ℂ^α ⊗ ℂ^β` admits a **two-copy Bose-symmetric extension** on the
second subsystem (`[DPS04]`, Section II, Eq. (3)) if there exists a positive semidefinite
tripartite operator `σ` supported on `ℂ^α ⊗ Sym²(ℂ^β)` whose partial trace over the second copy of
`β` equals `ρ`. -/
def IsTwoBoseExtendible {α β : Type*} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∃ σ : Matrix ((α × β) × β) ((α × β) × β) ℂ,
    σ.PosSemidef ∧ IsBoseSymmetricTwoCopy σ ∧ partialTraceB σ = ρ

/-- A bipartite quantum state `ρ` is **absolutely two-copy Bose-symmetric extendible** if `ρ` is a
normalized quantum state and every global unitary conjugate `U ρ Uᴴ` (`U ∈ U(α × β)`) admits a
two-copy Bose-symmetric extension. -/
def IsAbsolutelyTwoBoseExtendible {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  IsQuantumState ρ ∧
    ∀ U ∈ Matrix.unitaryGroup (α × β) ℂ, IsTwoBoseExtendible (unitaryConj U ρ)

theorem partialTraceB_add {α β : Type*} [Fintype β]
    (A B : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (A + B) = partialTraceB A + partialTraceB B := by
  ext i₁ i₂
  simp [partialTraceB, Finset.sum_add_distrib]

theorem partialTraceB_sub {α β : Type*} [Fintype β]
    (A B : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (A - B) = partialTraceB A - partialTraceB B := by
  ext i₁ i₂
  simp [partialTraceB, Finset.sum_sub_distrib]

theorem partialTraceB_smul {α β : Type*} [Fintype β]
    (c : ℂ) (A : Matrix (α × β) (α × β) ℂ) :
    partialTraceB (c • A) = c • partialTraceB A := by
  ext i₁ i₂
  simp [partialTraceB, Finset.mul_sum]

theorem partialTraceB_zero {α β : Type*} [Fintype β] :
    partialTraceB (0 : Matrix (α × β) (α × β) ℂ) = 0 := by
  ext i₁ i₂
  simp [partialTraceB]

theorem pureStateProj_posSemidef {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (pureStateProj ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [pureStateProj, Matrix.conjTranspose_apply, mul_comm]
  · let z : ℂ := ∑ i : ι, star (x i) * ψ i
    have hq : star x ⬝ᵥ (pureStateProj ψ).mulVec x = (Complex.normSq z : ℂ) := by
      have hz : (Complex.normSq z : ℂ) = z * star z := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hz]
      have hL : star x ⬝ᵥ (pureStateProj ψ).mulVec x =
          ∑ i : ι, ∑ j : ι, star (x i) * (ψ i * star (ψ j) * x j) := by
        simp only [dotProduct, Matrix.mulVec, pureStateProj, Matrix.of_apply, Pi.star_apply,
          Finset.mul_sum]
      have hR : z * star z =
          ∑ i : ι, ∑ j : ι, (star (x i) * ψ i) * (star (ψ j) * x j) := by
        dsimp only [z]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        simp only [star_mul, star_star]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, Complex.le_def]
    simp [Complex.normSq_nonneg z]

theorem kron_posSemidef_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    (kron A (1 : Matrix β β ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨kron_isHermitian hA.1 Matrix.isHermitian_one, fun x => ?_⟩
  have hsum : star x ⬝ᵥ (kron A (1 : Matrix β β ℂ)).mulVec x =
      ∑ b : β, star (fun a => x (a, b)) ⬝ᵥ A.mulVec (fun a => x (a, b)) := by
    simp only [dotProduct, Matrix.mulVec, kron_apply, Matrix.one_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b₂ _ hb₂; simp [hb₂.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  exact Finset.sum_nonneg fun b _ => hA.2 (fun a => x (a, b))

theorem kron_pureStateProj_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (φ : β → ℂ) :
    (kron A (pureStateProj φ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨kron_isHermitian hA.1 (pureStateProj_posSemidef φ).1, fun x => ?_⟩
  let y : α → ℂ := fun a => ∑ b : β, star (φ b) * x (a, b)
  have hq : star x ⬝ᵥ (kron A (pureStateProj φ)).mulVec x = star y ⬝ᵥ A.mulVec y := by
    have hL : star x ⬝ᵥ (kron A (pureStateProj φ)).mulVec x =
        ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
          star (x (a₁, b₁)) * (A a₁ a₂ * (φ b₁ * star (φ b₂)) * x (a₂, b₂)) := by
      simp only [dotProduct, Matrix.mulVec, kron_apply, pureStateProj, Matrix.of_apply,
        Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum]
    have hR' : star y ⬝ᵥ A.mulVec y =
        ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
          star (x (a₁, b₁)) * (A a₁ a₂ * (φ b₁ * star (φ b₂)) * x (a₂, b₂)) := by
      simp only [y, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => by ring
    rw [hL, hR']
  rw [hq]
  exact hA.2 y

theorem isTwoBoseExtendible_zero {α β : Type*} [Fintype α] [Fintype β] :
    IsTwoBoseExtendible (0 : Matrix (α × β) (α × β) ℂ) := by
  refine ⟨0, Matrix.PosSemidef.zero, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, partialTraceB_zero⟩

theorem IsTwoBoseExtendible.add {α β : Type*} [Fintype α] [Fintype β]
    {ρ₁ ρ₂ : Matrix (α × β) (α × β) ℂ}
    (h₁ : IsTwoBoseExtendible ρ₁) (h₂ : IsTwoBoseExtendible ρ₂) :
    IsTwoBoseExtendible (ρ₁ + ρ₂) := by
  rcases h₁ with ⟨σ₁, hσ₁_psd, ⟨hL₁, hR₁⟩, htr₁⟩
  rcases h₂ with ⟨σ₂, hσ₂_psd, ⟨hL₂, hR₂⟩, htr₂⟩
  refine ⟨σ₁ + σ₂, hσ₁_psd.add hσ₂_psd, ⟨fun p q => ?_, fun p q => ?_⟩, ?_⟩
  · simp [hL₁ p q, hL₂ p q]
  · simp [hR₁ p q, hR₂ p q]
  · rw [partialTraceB_add, htr₁, htr₂]

theorem IsTwoBoseExtendible.smul_ofReal {α β : Type*} [Fintype α] [Fintype β]
    {c : ℝ} (hc : 0 ≤ c) {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : IsTwoBoseExtendible ρ) :
    IsTwoBoseExtendible ((c : ℂ) • ρ) := by
  rcases hρ with ⟨σ, hσ_psd, ⟨hL, hR⟩, htr⟩
  have hc_c : (0 : ℂ) ≤ (c : ℂ) := by rw [Complex.le_def]; simp [hc]
  refine ⟨(c : ℂ) • σ, hσ_psd.smul hc_c, ⟨fun p q => ?_, fun p q => ?_⟩, ?_⟩
  · simp [hL p q]
  · simp [hR p q]
  · rw [partialTraceB_smul, htr]

theorem isTwoBoseExtendible_finset_sum {α β ι : Type*} [Fintype α] [Fintype β]
    (s : Finset ι) (f : ι → Matrix (α × β) (α × β) ℂ)
    (hf : ∀ i ∈ s, IsTwoBoseExtendible (f i)) :
    IsTwoBoseExtendible (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTwoBoseExtendible_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any operator `H ⊗ |φ⟩⟨φ|` with `H ≥ 0` and normalized `φ` (`∑_b ‖φ b‖² = 1`) admits the
explicit two-copy Bose-symmetric extension `(H ⊗ |φ⟩⟨φ|) ⊗ |φ⟩⟨φ|`. -/
theorem isTwoBoseExtendible_kron_pureStateProj {α β : Type*} [Fintype α] [Fintype β]
    {H : Matrix α α ℂ} (hH : H.PosSemidef) {φ : β → ℂ}
    (hφ : (∑ b : β, Complex.normSq (φ b)) = 1) :
    IsTwoBoseExtendible (kron H (pureStateProj φ)) := by
  refine ⟨kron (kron H (pureStateProj φ)) (pureStateProj φ),
    kron_pureStateProj_posSemidef (kron_pureStateProj_posSemidef hH φ) φ,
    ⟨fun p q => ?_, fun p q => ?_⟩, ?_⟩
  · rcases p with ⟨⟨a₁, b₁⟩, b₂⟩; rcases q with ⟨⟨a₂, c₁⟩, c₂⟩
    simp only [swapB12, kron_apply, pureStateProj, Matrix.of_apply]; ring
  · rcases p with ⟨⟨a₁, b₁⟩, b₂⟩; rcases q with ⟨⟨a₂, c₁⟩, c₂⟩
    simp only [swapB12, kron_apply, pureStateProj, Matrix.of_apply]; ring
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceB_apply, kron_apply, pureStateProj, Matrix.of_apply, ← Finset.mul_sum]
    have h1 : (∑ j : β, φ j * star (φ j)) = 1 := by
      have hc : (∑ j : β, φ j * star (φ j)) = ((∑ j : β, Complex.normSq (φ j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.mul_conj]
      rw [hc, hφ, Complex.ofReal_one]
    rw [h1, mul_one]

/-- **Soundness on Separable States (`[DPS04]`, Section II)**: every separable quantum state `ρ`
across arbitrary finite dimensions `α, β` admits a two-copy Bose-symmetric extension. -/
theorem isTwoBoseExtendible_of_isSeparableState {α β : Type*} [Fintype α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsSeparableState ρ) :
    IsTwoBoseExtendible ρ := by
  rcases hρ with ⟨k, p, ψ, φ, hp_nn, _, _, hφ_norm, rfl⟩
  refine isTwoBoseExtendible_finset_sum Finset.univ _ fun t _ => ?_
  exact (isTwoBoseExtendible_kron_pureStateProj
    (pureStateProj_posSemidef (ψ t)) (hφ_norm t)).smul_ofReal (hp_nn t)

/-- Bose-symmetrized lift `boseSymmetrize A = (I_α ⊗ P_{Sym²}) (A ⊗ 1) (I_α ⊗ P_{Sym²})`. -/
noncomputable def boseSymmetrize {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) : Matrix ((α × β) × β) ((α × β) × β) ℂ :=
  symmProjB12 * kron A (1 : Matrix β β ℂ) * symmProjB12

theorem boseSymmetrize_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix (α × β) (α × β) ℂ} (hA : A.PosSemidef) :
    (boseSymmetrize A).PosSemidef := by
  have hK : (kron A (1 : Matrix β β ℂ)).PosSemidef := kron_posSemidef_one hA
  let P : Matrix ((α × β) × β) ((α × β) × β) ℂ := symmProjB12 (α := α) (β := β)
  have hP : P.IsHermitian := symmProjB12_isHermitian (α := α) (β := β)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hK ⊢
  refine ⟨?_, fun x => ?_⟩
  · change (P * kron A 1 * P)ᴴ = P * kron A 1 * P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hK.1.eq, Matrix.mul_assoc]
  · change 0 ≤ star x ⬝ᵥ (P * kron A 1 * P).mulVec x
    have hq : star x ⬝ᵥ (P * kron A 1 * P).mulVec x =
        star (P.mulVec x) ⬝ᵥ (kron A 1).mulVec (P.mulVec x) := by
      have h1 : (P * kron A 1 * P).mulVec x = Pᴴ.mulVec ((kron A 1).mulVec (P.mulVec x)) := by
        rw [hP.eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hq]
    exact hK.2 (P.mulVec x)

theorem boseSymmetrize_isBoseSymmetricTwoCopy {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) :
    IsBoseSymmetricTwoCopy (boseSymmetrize A) := by
  unfold boseSymmetrize
  constructor
  · intro p q
    rw [Matrix.mul_assoc, symmProjB12_mul_apply, symmProjB12_mul_apply, swapB12_swapB12, add_comm]
  · intro p q
    rw [mul_symmProjB12_apply, mul_symmProjB12_apply, swapB12_swapB12, add_comm]

theorem trace_mul_re_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let hH := hA.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let lam : ι → ℝ := hH.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hU_inv : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hA_spec : A = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  have hlam_nn : ∀ i : ι, 0 ≤ lam i := fun i => by
    let ui : ι → ℂ := fun x => U x i
    have hnn := (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg ui)).1
    have hdiag_eq : Uᴴ * A * U = Matrix.diagonal (fun r => (lam r : ℂ)) := by
      rw [hA_spec]
      calc Uᴴ * (U * Matrix.diagonal (fun r => (lam r : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun r => (lam r : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => (lam r : ℂ)) := by
            rw [hU_inv, Matrix.one_mul, Matrix.mul_one]
    have hii : (Uᴴ * A * U) i i = (lam i : ℂ) := by rw [hdiag_eq, Matrix.diagonal_apply_eq]
    have hquad : (Uᴴ * A * U) i i = star ui ⬝ᵥ A.mulVec ui := by
      simp only [ui, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hquad] at hii
    have hre := congrArg Complex.re hii
    simp only [Complex.zero_re, Complex.ofReal_re] at hnn hre
    linarith
  have htr : (A * B).trace.re =
      ∑ i : ι, lam i * (star (fun x => U x i) ⬝ᵥ B.mulVec (fun x => U x i)).re := by
    have h1 : (A * B).trace = (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * B * U)).trace := by
      rw [hA_spec]
      calc (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B).trace
          = (U * (Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * B * U)).trace := by
            simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hquad : (Uᴴ * B * U) i i = star (fun x => U x i) ⬝ᵥ B.mulVec (fun x => U x i) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hquad]
    simp [Complex.mul_re]
  rw [htr]
  refine Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam_nn i) (Complex.le_def.mp (hB.dotProduct_mulVec_nonneg _)).1

/-- **Dual Two-Bose Witness Soundness**: if `ρ` is two-copy Bose-symmetric extendible and
`boseSymmetrize W` is positive semidefinite, then `0 ≤ Re Tr(ρ W)`. -/
theorem trace_mul_re_nonneg_of_isTwoBoseExtendible {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {ρ W : Matrix (α × β) (α × β) ℂ}
    (hρ : IsTwoBoseExtendible ρ) (hW : (boseSymmetrize W).PosSemidef) :
    0 ≤ (ρ * W).trace.re := by
  rcases hρ with ⟨σ, hσ_psd, hσ_sym, rfl⟩
  rcases (isBoseSymmetricTwoCopy_iff_mul_symmProj σ).mp hσ_sym with ⟨hL, hR⟩
  have heq : (partialTraceB σ * W).trace = (σ * boseSymmetrize W).trace := by
    rw [← trace_mul_kron_one σ W]
    unfold boseSymmetrize
    calc (σ * kron W 1).trace
        = ((σ * symmProjB12) * kron W 1).trace := by rw [hR]
      _ = (σ * (symmProjB12 * kron W 1)).trace := by rw [Matrix.mul_assoc]
      _ = ((symmProjB12 * kron W 1) * σ).trace := Matrix.trace_mul_comm _ _
      _ = ((symmProjB12 * kron W 1) * (symmProjB12 * σ)).trace := by rw [hL]
      _ = ((symmProjB12 * kron W 1 * symmProjB12) * σ).trace := by simp only [Matrix.mul_assoc]
      _ = (σ * (symmProjB12 * kron W 1 * symmProjB12)).trace := Matrix.trace_mul_comm _ _
  rw [heq]
  exact trace_mul_re_nonneg_of_posSemidef hσ_psd hW

/-- Exact partial-trace formula for `boseSymmetrize A`:
`4 Tr_{B₂}(boseSymmetrize A) = (|β| + 2) A + Tr_B(A) ⊗ I_β`. -/
theorem four_smul_partialTraceB_boseSymmetrize {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) :
    ((4 : ℝ) : ℂ) • partialTraceB (boseSymmetrize A) =
      (((Fintype.card β + 2 : ℕ) : ℝ) : ℂ) • A +
        kron (partialTraceB A) (1 : Matrix β β ℂ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, partialTraceB_apply, kron_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ j : β,
      boseSymmetrize A ((a₁, b₁), j) ((a₂, b₂), j) =
        ((1 / 4 : ℝ) : ℂ) *
          (A (a₁, b₁) (a₂, b₂) +
            (if b₂ = j then A (a₁, b₁) (a₂, b₂) else 0) +
            (if j = b₁ then A (a₁, b₁) (a₂, b₂) else 0) +
            (if b₁ = b₂ then A (a₁, j) (a₂, j) else 0)) := fun j => by
    unfold boseSymmetrize
    rw [mul_symmProjB12_apply, symmProjB12_mul_apply, symmProjB12_mul_apply]
    simp only [swapB12, kron_apply, Matrix.one_apply]
    by_cases h1 : j = b₁ <;> by_cases h2 : j = b₂
    · subst h1; subst h2; simp; ring
    · subst h1; have h2' : b₂ ≠ j := fun h => h2 h.symm; simp [h2, h2']; ring
    · subst h2; have h1' : b₁ ≠ j := fun h => h1 h.symm; simp [h1, h1']; ring
    · have h1' : b₁ ≠ j := fun h => h1 h.symm
      have h2' : b₂ ≠ j := fun h => h2 h.symm
      by_cases h12 : b₁ = b₂
      · subst h12; simp [h1, h1']; ring
      · simp [h1, h1', h2, h2', h12]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hc : ((4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [← mul_assoc, hc, one_mul]
  simp only [Finset.sum_add_distrib]
  have hs1 : (∑ _j : β, A (a₁, b₁) (a₂, b₂)) = (Fintype.card β : ℂ) * A (a₁, b₁) (a₂, b₂) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hs2 : (∑ j : β, if b₂ = j then A (a₁, b₁) (a₂, b₂) else 0) = A (a₁, b₁) (a₂, b₂) := by
    rw [Finset.sum_eq_single b₂]
    · simp
    · intro j _ hjb; simp [hjb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs3 : (∑ j : β, if j = b₁ then A (a₁, b₁) (a₂, b₂) else 0) = A (a₁, b₁) (a₂, b₂) := by
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs4 : (∑ j : β, if b₁ = b₂ then A (a₁, j) (a₂, j) else 0) =
      (∑ j : β, A (a₁, j) (a₂, j)) * (if b₁ = b₂ then 1 else 0) := by
    by_cases h12 : b₁ = b₂ <;> simp [h12]
  rw [hs1, hs2, hs3, hs4]
  push_cast; ring

/-- **Explicit Affine Right-Inverse Criterion**: for any `n ≥ 1` and any bipartite Hermitian
operator `ρ` on `ℂ^α ⊗ ℂ^n`, if `2(n + 1) ρ - Tr_B(ρ) ⊗ I_n` is positive semidefinite, then `ρ`
admits the explicit two-copy Bose-symmetric extension
`boseSymmetrize ((4 / (n + 2)) ρ - (2 / ((n + 1)(n + 2))) (Tr_B(ρ) ⊗ I_n))`. -/
theorem isTwoBoseExtendible_of_two_mul_succ_smul_sub_kron_posSemidef
    {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {ρ : Matrix (α × Fin n) (α × Fin n) ℂ}
    (hcond : ((((2 * ((n : ℝ) + 1) : ℝ)) : ℂ) • ρ -
      kron (partialTraceB ρ) (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef) :
    IsTwoBoseExtendible ρ := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  let c : ℝ := 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  have hc_nn : 0 ≤ c := div_nonneg (by norm_num) (mul_nonneg hn1_pos.le hn2_pos.le)
  have hc_c : (0 : ℂ) ≤ (c : ℂ) := by rw [Complex.le_def]; simp [hc_nn]
  let A : Matrix (α × Fin n) (α × Fin n) ℂ :=
    (c : ℂ) • ((((2 * ((n : ℝ) + 1) : ℝ)) : ℂ) • ρ -
      kron (partialTraceB ρ) (1 : Matrix (Fin n) (Fin n) ℂ))
  have hA_psd : A.PosSemidef := hcond.smul hc_c
  refine ⟨boseSymmetrize A, boseSymmetrize_posSemidef hA_psd,
    boseSymmetrize_isBoseSymmetricTwoCopy A, ?_⟩
  have hpt_kron : partialTraceB (kron (partialTraceB ρ) (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((n : ℝ) : ℂ) • partialTraceB ρ := by
    ext a₁ a₂
    simp only [partialTraceB_apply, kron_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have h1 : ((n : ℂ) + 1) ≠ 0 := by
    have : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1_pos.ne'
    simpa using this
  have h2 : ((n : ℂ) + 2) ≠ 0 := by
    have : (((n : ℝ) + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn2_pos.ne'
    simpa using this
  have hpt_A : partialTraceB A =
      (((2 / ((n : ℝ) + 1) : ℝ)) : ℂ) • partialTraceB ρ := by
    dsimp only [A]
    rw [partialTraceB_smul, partialTraceB_sub, partialTraceB_smul, hpt_kron]
    ext a₁ a₂
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    dsimp only [c]
    push_cast
    field_simp [h1, h2]
    ring
  have h4 := four_smul_partialTraceB_boseSymmetrize A
  rw [Fintype.card_fin, hpt_A] at h4
  ext p q
  have hpq : (((4 : ℝ) : ℂ) • partialTraceB (boseSymmetrize A)) p q =
      ((((n + 2 : ℕ) : ℝ) : ℂ) • A +
        kron ((((2 / ((n : ℝ) + 1) : ℝ)) : ℂ) • partialTraceB ρ)
          (1 : Matrix (Fin n) (Fin n) ℂ)) p q :=
    congrFun (congrFun h4 p) q
  have hgoal : ((4 : ℝ) : ℂ) * partialTraceB (boseSymmetrize A) p q = ((4 : ℝ) : ℂ) * ρ p q := by
    change (((4 : ℝ) : ℂ) • partialTraceB (boseSymmetrize A)) p q = _
    rw [hpq]
    dsimp only [A]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, kron_apply, smul_eq_mul]
    by_cases hpq2 : p.2 = q.2
    · have h1p : (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 = 1 := by
        rw [hpq2, Matrix.one_apply_eq]
      rw [h1p]; dsimp only [c]; push_cast; field_simp [h1, h2]; ring
    · have h1p : (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 = 0 :=
        Matrix.one_apply_ne hpq2
      rw [h1p]; dsimp only [c]; push_cast; field_simp [h1, h2]; ring
  exact mul_left_cancel₀ (by norm_num : ((4 : ℝ) : ℂ) ≠ 0) hgoal

end TruthMines.AbsolutePPTSeparability
