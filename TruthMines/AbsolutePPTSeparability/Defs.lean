import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Bipartite Quantum States, Separability, and Absolute PPT Definitions

Foundational definitions and unconditional structural theorems for the **Absolute PPT = Absolute
Separability** problem on finite-dimensional bipartite quantum systems `ℂ^m ⊗ ℂ^n` represented as
`Matrix (α × β) (α × β) ℂ`:

- `tensorVec a b`: tensor product vector `(a ⊗ b)_{(i, j)} = a_i b_j`.
- `projVec v` and `productProj a b`: rank-one outer products `|v⟩⟨v|` and `|a ⊗ b⟩⟨a ⊗ b|`.
- `IsQuantumState ρ`: positive semidefinite unit-trace density matrices (`ρ.PosSemidef ∧ ρ.trace = 1`).
- `IsSeparableCone ρ` and `IsSeparableState ρ`: finite nonnegative conical combinations of pure
  product rank-one operators `|a_r ⊗ b_r⟩⟨a_r ⊗ b_r|`.
- `partialTransposeB ρ` and `IsPPT ρ`: partial transpose on the second subsystem (`ρ^{Γ_B} ≥ 0`).
- `unitaryConj U ρ`, `IsAbsolutelySeparable ρ`, and `IsAbsolutelyPPT ρ`: separability and PPT
  preserved under every global unitary conjugation `U ρ Uᴴ` (`U ∈ unitaryGroup (α × β) ℂ`).
- `IsSeparableCone.isPPT`, `IsSeparableState.isPPT`, and `IsAbsolutelySeparable.isAbsolutelyPPT`:
  Peres–Horodecki PPT necessity and the unconditional `ASEP ⊆ APPT` inclusion.
- `maximallyMixedState_isAbsolutelySeparable` and `maximallyMixedState_isAbsolutelyPPT`:
  non-vacuity across all nonempty bipartite dimensions.
- `AbsolutePPTImpliesSeparable` and `AbsolutePPTSeparabilityConjecture`: the flagship open
  equivalence `APPT_{m, n} = ASEP_{m, n}` for all `2 ≤ m, n`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

section Definitions

variable {ι α β : Type*}

/-- Tensor product of local vectors `a : α → ℂ` and `b : β → ℂ`, defined by
`(tensorVec a b) (i, j) = a i * b j`. -/
def tensorVec (a : α → ℂ) (b : β → ℂ) : α × β → ℂ :=
  fun p => a p.1 * b p.2

/-- Self-adjoint rank-one operator `|v⟩⟨v| = vecMulVec v (star v)` of a vector `v : ι → ℂ`. -/
def projVec (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

/-- Pure product rank-one operator `|a ⊗ b⟩⟨a ⊗ b|`. -/
def productProj (a : α → ℂ) (b : β → ℂ) : Matrix (α × β) (α × β) ℂ :=
  projVec (tensorVec a b)

/-- A matrix `ρ` is a normalized quantum state (density matrix) if `ρ ≥ 0` and `tr ρ = 1`. -/
def IsQuantumState [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Unnormalized separable cone: finite nonnegative conical combinations of pure product rank-one
operators `|a_r ⊗ b_r⟩⟨a_r ⊗ b_r|` (which by Carathéodory's theorem coincides with the convex
conical hull of pure product states in finite dimensions). -/
def IsSeparableCone (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (a : Fin k → α → ℂ) (b : Fin k → β → ℂ),
    (∀ r, 0 ≤ w r) ∧ ρ = ∑ r : Fin k, (w r : ℂ) • productProj (a r) (b r)

/-- A bipartite density matrix `ρ` is separable if it is a quantum state in `IsSeparableCone`. -/
def IsSeparableState [Fintype α] [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  IsQuantumState ρ ∧ IsSeparableCone ρ

/-- Partial transpose `ρ^{Γ_B}` on the second subsystem `β`:
`(partialTransposeB ρ) (i₁, j₁) (i₂, j₂) = ρ (i₁, j₂) (i₂, j₁)`. -/
def partialTransposeB (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- A bipartite Hermitian operator has positive partial transpose (PPT) if `ρ^{Γ_B}` is positive
semidefinite. -/
def IsPPT (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  (partialTransposeB ρ).PosSemidef

/-- Unitary (or general matrix) conjugation `U * ρ * Uᴴ`. -/
def unitaryConj [Fintype ι] (U ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U * ρ * Uᴴ

/-- A bipartite quantum state `ρ` is **absolutely separable** (`ρ ∈ ASEP`) if `U ρ Uᴴ` lies in the
separable cone for every global unitary `U ∈ U(α × β)`. -/
def IsAbsolutelySeparable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  IsQuantumState ρ ∧
    ∀ U ∈ Matrix.unitaryGroup (α × β) ℂ, IsSeparableCone (unitaryConj U ρ)

/-- A bipartite quantum state `ρ` is **absolutely PPT** (`ρ ∈ APPT`) if `U ρ Uᴴ` is PPT for every
global unitary `U ∈ U(α × β)`. -/
def IsAbsolutelyPPT [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  IsQuantumState ρ ∧
    ∀ U ∈ Matrix.unitaryGroup (α × β) ℂ, IsPPT (unitaryConj U ρ)

/-- Fixed-dimension Absolute PPT implies Absolute Separability statement on `ℂ^m ⊗ ℂ^n`. -/
def AbsolutePPTImpliesSeparable (m n : ℕ) : Prop :=
  ∀ ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
    IsAbsolutelyPPT ρ → IsAbsolutelySeparable ρ

/-- **Absolute PPT = Absolute Separability Conjecture** (Kus–Życzkowski 2001; Hildebrand 2007;
Arunachalam–Johnston–Russo 2015; Ahiable–Kothakonda–Winter 2026): in every bipartite dimension
`m, n ≥ 2`, a quantum state is absolutely PPT if and only if it is absolutely separable. -/
def AbsolutePPTSeparabilityConjecture : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
    ∀ ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      IsAbsolutelyPPT ρ ↔ IsAbsolutelySeparable ρ

end Definitions

section BasicProperties

variable {ι α β : Type*}

@[simp]
theorem projVec_apply (v : ι → ℂ) (p q : ι) :
    projVec v p q = v p * star (v q) := rfl

@[simp]
theorem tensorVec_apply (a : α → ℂ) (b : β → ℂ) (p : α × β) :
    tensorVec a b p = a p.1 * b p.2 := rfl

@[simp]
theorem partialTransposeB_apply (ρ : Matrix (α × β) (α × β) ℂ) (p q : α × β) :
    partialTransposeB ρ p q = ρ (p.1, q.2) (q.1, p.2) := rfl

theorem partialTransposeB_add (A B : Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (A + B) = partialTransposeB A + partialTransposeB B := by
  ext p q
  rfl

theorem partialTransposeB_sub (A B : Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (A - B) = partialTransposeB A - partialTransposeB B := by
  ext p q
  rfl

theorem partialTransposeB_smul (c : ℂ) (A : Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (c • A) = c • partialTransposeB A := by
  ext p q
  rfl

theorem partialTransposeB_sum {γ : Type*} (s : Finset γ)
    (f : γ → Matrix (α × β) (α × β) ℂ) :
    partialTransposeB (∑ r ∈ s, f r) = ∑ r ∈ s, partialTransposeB (f r) := by
  ext p q
  simp [partialTransposeB, Matrix.sum_apply]

/-- Every rank-one self-outer-product `projVec v = |v⟩⟨v|` is positive semidefinite. -/
theorem projVec_posSemidef [Fintype ι] (v : ι → ℂ) : (projVec v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext p q
    simp [projVec, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star x ⬝ᵥ (projVec v).mulVec x =
        star (∑ p : ι, star (v p) * x p) * (∑ p : ι, star (v p) * x p) := by
      calc star x ⬝ᵥ (projVec v).mulVec x
          = ∑ p : ι, star (x p) * ∑ q : ι, (v p * star (v q)) * x q := rfl
        _ = ∑ p : ι, ∑ q : ι, (v p * star (x p)) * (star (v q) * x q) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = (∑ p : ι, v p * star (x p)) * (∑ q : ι, star (v q) * x q) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
        _ = star (∑ p : ι, star (v p) * x p) * (∑ p : ι, star (v p) * x p) := by
            congr 1
            rw [star_sum]
            refine Finset.sum_congr rfl fun p _ => by simp [mul_comm]
    rw [hquad]
    exact star_mul_self_nonneg _

theorem productProj_posSemidef [Fintype α] [Fintype β] (a : α → ℂ) (b : β → ℂ) :
    (productProj a b).PosSemidef :=
  projVec_posSemidef (tensorVec a b)

/-- Partial transpose on `|a ⊗ b⟩⟨a ⊗ b|` simply conjugates the second tensor factor:
`(|a ⊗ b⟩⟨a ⊗ b|)^{Γ_B} = |a ⊗ star b⟩⟨a ⊗ star b|`. -/
theorem partialTransposeB_productProj (a : α → ℂ) (b : β → ℂ) :
    partialTransposeB (productProj a b) = productProj a (star b) := by
  ext p q
  simp only [partialTransposeB_apply, productProj, projVec_apply, tensorVec_apply,
    Pi.star_apply, star_mul, star_star]
  ring

theorem IsSeparableCone.zero : IsSeparableCone (0 : Matrix (α × β) (α × β) ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by simp⟩

theorem IsSeparableCone.productProj (a : α → ℂ) (b : β → ℂ) :
    IsSeparableCone (productProj a b) :=
  ⟨1, fun _ => 1, fun _ => a, fun _ => b, fun _ => zero_le_one, by simp⟩

theorem IsSeparableCone.smul {ρ : Matrix (α × β) (α × β) ℂ} (h : IsSeparableCone ρ)
    {c : ℝ} (hc : 0 ≤ c) : IsSeparableCone ((c : ℂ) • ρ) := by
  rcases h with ⟨k, w, a, b, hw, rfl⟩
  refine ⟨k, fun r => c * w r, a, b, fun r => mul_nonneg hc (hw r), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_mul, smul_smul]

theorem IsSeparableCone.add {ρ₁ ρ₂ : Matrix (α × β) (α × β) ℂ}
    (h₁ : IsSeparableCone ρ₁) (h₂ : IsSeparableCone ρ₂) :
    IsSeparableCone (ρ₁ + ρ₂) := by
  rcases h₁ with ⟨k₁, w₁, a₁, b₁, hw₁, rfl⟩
  rcases h₂ with ⟨k₂, w₂, a₂, b₂, hw₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append w₁ w₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_, ?_⟩
  · intro r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simpa [Fin.append_left] using hw₁ i
    · simpa [Fin.append_right] using hw₂ j
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

theorem IsSeparableCone.sum {γ : Type*} (s : Finset γ)
    (f : γ → Matrix (α × β) (α × β) ℂ) (hf : ∀ x ∈ s, IsSeparableCone (f x)) :
    IsSeparableCone (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSeparableCone.zero
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- **Peres–Horodecki PPT necessity**: every operator in the separable cone has positive partial
transpose. -/
theorem IsSeparableCone.isPPT [Fintype α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (h : IsSeparableCone ρ) :
    IsPPT ρ := by
  rcases h with ⟨k, w, a, b, hw, rfl⟩
  unfold IsPPT
  rw [partialTransposeB_sum]
  refine Matrix.posSemidef_sum Finset.univ fun r _ => ?_
  rw [partialTransposeB_smul, partialTransposeB_productProj]
  have hw' : (0 : ℂ) ≤ (w r : ℂ) := by exact_mod_cast hw r
  exact (productProj_posSemidef (a r) (star (b r))).smul hw'

theorem IsSeparableState.isPPT [Fintype α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (h : IsSeparableState ρ) :
    IsPPT ρ :=
  h.2.isPPT

/-- **Unconditional direction of the flagship conjecture**: every absolutely separable bipartite
quantum state is absolutely PPT (`ASEP ⊆ APPT`). -/
theorem IsAbsolutelySeparable.isAbsolutelyPPT
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (h : IsAbsolutelySeparable ρ) :
    IsAbsolutelyPPT ρ :=
  ⟨h.1, fun U hU => (h.2 U hU).isPPT⟩

end BasicProperties

section NonVacuity

variable (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The bipartite identity matrix decomposes into the sum of computational-basis pure product
projectors `∑_{i, j} |e_i ⊗ e_j⟩⟨e_i ⊗ e_j|`. -/
theorem one_isSeparableCone :
    IsSeparableCone (1 : Matrix (α × β) (α × β) ℂ) := by
  have h1 : (1 : Matrix (α × β) (α × β) ℂ) =
      ∑ p : α × β, productProj (Pi.single p.1 (1 : ℂ)) (Pi.single p.2 (1 : ℂ)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.sum_apply]
    simp only [productProj, projVec_apply, tensorVec_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single i₁]
      · by_cases hj : j₁ = j₂
        · subst hj
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro j _ hjne; simp [Pi.single_eq_of_ne' hjne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [true_and, hj, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj1 : j = j₁
          · subst hj1; simp [Pi.single_eq_of_ne' hj]
          · simp [Pi.single_eq_of_ne' hj1]
      · intro i _ hine
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Pi.single_eq_of_ne' hine]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hi, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi1 : i = i₁
      · subst hi1; simp [Pi.single_eq_of_ne' hi]
      · simp [Pi.single_eq_of_ne' hi1]
  rw [h1]
  exact IsSeparableCone.sum Finset.univ _ fun p _ =>
    IsSeparableCone.productProj _ _

/-- The maximally mixed bipartite state `(card (α × β))⁻¹ • 1`. -/
noncomputable def maximallyMixedState : Matrix (α × β) (α × β) ℂ :=
  (((Fintype.card (α × β) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (α × β) (α × β) ℂ)

/-- **Non-vacuity**: on every nonempty finite bipartite system, `maximallyMixedState α β` is
absolutely separable (and hence absolutely PPT). -/
theorem maximallyMixedState_isAbsolutelySeparable [Nonempty α] [Nonempty β] :
    IsAbsolutelySeparable (maximallyMixedState α β) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (α × β) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α × β)
  refine ⟨⟨?_, ?_⟩, fun U hU => ?_⟩
  · unfold maximallyMixedState
    have hinv : (0 : ℂ) ≤ (((Fintype.card (α × β) : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast inv_nonneg.mpr hcard_pos.le
    exact Matrix.PosSemidef.one.smul hinv
  · unfold maximallyMixedState
    rw [Matrix.trace_smul, Matrix.trace_one]
    have hne : (Fintype.card (α × β) : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    push_cast
    exact inv_mul_cancel₀ hne
  · have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    have hconj : unitaryConj U (maximallyMixedState α β) = maximallyMixedState α β := by
      unfold unitaryConj maximallyMixedState
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU]
    rw [hconj]
    exact (one_isSeparableCone α β).smul (inv_nonneg.mpr hcard_pos.le)

theorem maximallyMixedState_isAbsolutelyPPT [Nonempty α] [Nonempty β] :
    IsAbsolutelyPPT (maximallyMixedState α β) :=
  (maximallyMixedState_isAbsolutelySeparable α β).isAbsolutelyPPT

end NonVacuity

end TruthMines.AbsolutePPTSeparability
