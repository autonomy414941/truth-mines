module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Results.AbsolutePPTSeparability.Defs

/-!
# Explicit Block-Hadamard Schmidt Unitary and Permutation Conjugation

Constructs the real-orthogonal (hence complex-unitary) block-Hadamard rotation `schmidtHadamard`
on `Fin m × Fin n` (`m ≤ n`) together with permutation unitaries `permMatrix π`.

For each off-diagonal pair `{(i, j), (j, i)}` inside the embedded `Fin m × Fin m` block (`i < j`),
`schmidtHadamard hmn` sends the two computational basis states to the maximally entangled/unentangled
Bell-type pair `(1/√2)(|i, j⟩ + |j, i⟩)` and `(1/√2)(|i, j⟩ - |j, i⟩)`, while acting as the
identity on diagonal indices `(i, i)` and on all indices `(i, b)` with `m ≤ b`. Combined with
`permMatrix π`, this provides an explicit, self-contained family of global unitaries driving
Hildebrand's `m × m` Linear Matrix Inequality (LMI) necessity theorem in `HildebrandLMI.lean`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.AbsolutePPTSeparability

/-- Swap `(i, castLE j) ↔ (j, castLE i)` inside the embedded `Fin m × Fin m` square of
`Fin m × Fin n`, fixing all points with `m ≤ p.2.1`. -/
def embeddedTranspose {m n : ℕ} (hmn : m ≤ n) (p : Fin m × Fin n) : Fin m × Fin n :=
  if h : p.2.1 < m then
    (⟨p.2.1, h⟩, Fin.castLE hmn p.1)
  else
    p

@[simp]
theorem embeddedTranspose_involutive {m n : ℕ} (hmn : m ≤ n) (p : Fin m × Fin n) :
    embeddedTranspose hmn (embeddedTranspose hmn p) = p := by
  unfold embeddedTranspose
  split_ifs with h1 h2
  · ext <;> simp
  · exfalso; exact h2 p.1.isLt
  · rfl

theorem embeddedTranspose_eq_self_iff {m n : ℕ} (hmn : m ≤ n) (p : Fin m × Fin n) :
    embeddedTranspose hmn p = p ↔ (m ≤ p.2.1 ∨ p.1.1 = p.2.1) := by
  unfold embeddedTranspose
  by_cases h : p.2.1 < m
  · simp only [h, ↓reduceDIte, Prod.ext_iff, Fin.ext_iff, Fin.val_castLE]
    omega
  · simp only [h, ↓reduceDIte, true_iff]
    left; omega

/-- Explicit real orthogonal (hence complex unitary) Schmidt-Hadamard matrix on `Fin m × Fin n`
(`m ≤ n`), acting as `1` on diagonal `(i, i)` and outside `Fin m × Fin m`, and as a `2 × 2`
Hadamard rotation on each transposed pair `{(i, j), (j, i)}` (`i < j`). -/
noncomputable def schmidtHadamard {m n : ℕ} (hmn : m ≤ n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  Matrix.of fun p q =>
    if q.2.1 < m then
      if q.1.1 = q.2.1 then
        if p = q then 1 else 0
      else if q.1.1 < q.2.1 then
        (if p = q then s else 0) + (if p = embeddedTranspose hmn q then s else 0)
      else
        (if p = embeddedTranspose hmn q then s else 0) - (if p = q then s else 0)
    else
      if p = q then 1 else 0

theorem inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  calc (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hr]
    _ = (2 : ℂ)⁻¹ := by norm_num

/-- Column orthonormality `(schmidtHadamard hmn)ᴴ * schmidtHadamard hmn = 1`. -/
theorem schmidtHadamard_conjTranspose_mul_self {m n : ℕ} (hmn : m ≤ n) :
    (schmidtHadamard hmn)ᴴ * schmidtHadamard hmn = 1 := by
  ext q₁ q₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hstar_s : star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp
  simp only [Matrix.conjTranspose_apply]
  by_cases hq1 : q₁.2.1 < m
  · by_cases heq1 : q₁.1.1 = q₁.2.1
    · have hcol1 : ∀ p, schmidtHadamard hmn p q₁ = if p = q₁ then 1 else 0 := fun p => by
        simp [schmidtHadamard, hq1, heq1]
      simp_rw [hcol1]
      rw [Finset.sum_eq_single q₁]
      · simp only [↓reduceIte, star_one, one_mul]
        by_cases hq2 : q₂.2.1 < m
        · by_cases heq2 : q₂.1.1 = q₂.2.1
          · simp [schmidtHadamard, hq2, heq2]
          · have hne_q : q₁ ≠ q₂ := fun h => heq2 (h ▸ heq1)
            have hne_t : q₁ ≠ embeddedTranspose hmn q₂ := by
              intro h
              have := congrArg (embeddedTranspose hmn) h
              rw [embeddedTranspose_involutive] at this
              have ht1 : embeddedTranspose hmn q₁ = q₁ :=
                (embeddedTranspose_eq_self_iff hmn q₁).mpr (Or.inr heq1)
              rw [ht1] at this
              exact hne_q this
            by_cases hlt2 : q₂.1.1 < q₂.2.1 <;>
              simp [schmidtHadamard, hq2, heq2, hlt2, hne_q, hne_t]
        · have hne : q₁ ≠ q₂ := fun h => hq2 (h ▸ hq1)
          simp [schmidtHadamard, hq2, hne]
      · intro p _ hp; simp [hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · let t₁ := embeddedTranspose hmn q₁
      have hne1 : q₁ ≠ t₁ := by
        intro h
        rcases (embeddedTranspose_eq_self_iff hmn q₁).mp h.symm with hm | hd
        · omega
        · exact heq1 hd
      have hne1' : t₁ ≠ q₁ := Ne.symm hne1
      have hsupp1 : ∀ p, p ≠ q₁ → p ≠ t₁ → schmidtHadamard hmn p q₁ = 0 := fun p hp1 hp2 => by
        by_cases hlt1 : q₁.1.1 < q₁.2.1 <;>
          simp [schmidtHadamard, hq1, heq1, hlt1, hp1, hp2, t₁]
      rw [← Finset.sum_subset (s₁ := {q₁, t₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne1]
        by_cases h2_mem : q₂ = q₁ ∨ q₂ = t₁
        · rcases h2_mem with h21 | h2t
          · rw [h21]
            simp only [↓reduceIte]
            by_cases hlt1 : q₁.1.1 < q₁.2.1
            · simp only [schmidtHadamard, Matrix.of_apply, hq1, heq1, hlt1, ↓reduceIte,
                hne1, hne1', t₁, add_zero, zero_add, hstar_s, inv_sqrt_two_sq]
              norm_num
            · simp only [schmidtHadamard, Matrix.of_apply, hq1, heq1, hlt1, ↓reduceIte,
                hne1, hne1', t₁, sub_zero, zero_sub, star_neg, neg_mul_neg,
                hstar_s, inv_sqrt_two_sq]
              norm_num
          · rw [h2t]
            simp only [hne1, ↓reduceIte]
            have ht_lt : t₁.2.1 < m := by simp [t₁, embeddedTranspose, hq1]
            have ht_ne : t₁.1.1 ≠ t₁.2.1 := by
              simp only [t₁, embeddedTranspose, hq1, ↓reduceDIte, Fin.val_castLE]
              exact Ne.symm heq1
            have ht_inv : embeddedTranspose hmn t₁ = q₁ := embeddedTranspose_involutive hmn q₁
            by_cases hlt1 : q₁.1.1 < q₁.2.1
            · have hnot_t : ¬ (t₁.1.1 < t₁.2.1) := by
                simp only [t₁, embeddedTranspose, hq1, ↓reduceDIte, Fin.val_castLE]; omega
              simp only [schmidtHadamard, Matrix.of_apply, hq1, heq1, hlt1, ht_lt, ht_ne,
                hnot_t, ht_inv, ↓reduceIte, hne1, hne1', t₁,
                add_zero, zero_add, sub_zero, zero_sub, hstar_s]
              ring
            · have hlt_t : t₁.1.1 < t₁.2.1 := by
                simp only [t₁, embeddedTranspose, hq1, ↓reduceDIte, Fin.val_castLE]; omega
              simp only [schmidtHadamard, Matrix.of_apply, hq1, heq1, hlt1, ht_lt, ht_ne,
                hlt_t, ht_inv, ↓reduceIte, hne1, hne1', t₁,
                add_zero, zero_add, sub_zero, zero_sub, star_neg, hstar_s]
              ring
        · push Not at h2_mem
          rcases h2_mem with ⟨hne21, hne2t⟩
          have hne12 : q₁ ≠ q₂ := Ne.symm hne21
          have hnet2 : t₁ ≠ q₂ := Ne.symm hne2t
          simp only [hne12, ↓reduceIte]
          have hne_t21 : q₁ ≠ embeddedTranspose hmn q₂ := fun h =>
            hne2t (by
              have := congrArg (embeddedTranspose hmn) h
              simpa [t₁, embeddedTranspose_involutive] using this.symm)
          have hne_t2t : t₁ ≠ embeddedTranspose hmn q₂ := fun h =>
            hne21 (by
              have := congrArg (embeddedTranspose hmn) h
              simpa [t₁, embeddedTranspose_involutive] using this.symm)
          have h0a : schmidtHadamard hmn q₁ q₂ = 0 := by
            by_cases hq2 : q₂.2.1 < m
            · by_cases heq2 : q₂.1.1 = q₂.2.1
              · simp [schmidtHadamard, hq2, heq2, hne12]
              · by_cases hlt2 : q₂.1.1 < q₂.2.1 <;>
                  simp [schmidtHadamard, hq2, heq2, hlt2, hne12, hne_t21]
            · simp [schmidtHadamard, hq2, hne12]
          have h0b : schmidtHadamard hmn t₁ q₂ = 0 := by
            by_cases hq2 : q₂.2.1 < m
            · by_cases heq2 : q₂.1.1 = q₂.2.1
              · simp [schmidtHadamard, hq2, heq2, hnet2]
              · by_cases hlt2 : q₂.1.1 < q₂.2.1 <;>
                  simp [schmidtHadamard, hq2, heq2, hlt2, hnet2, hne_t2t]
            · simp [schmidtHadamard, hq2, hnet2]
          rw [h0a, h0b, mul_zero, mul_zero, add_zero]
      · intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [hsupp1 p hp.1 hp.2, star_zero, zero_mul]
  · have hcol1 : ∀ p, schmidtHadamard hmn p q₁ = if p = q₁ then 1 else 0 := fun p => by
      simp [schmidtHadamard, hq1]
    simp_rw [hcol1]
    rw [Finset.sum_eq_single q₁]
    · simp only [↓reduceIte, star_one, one_mul]
      by_cases hq2 : q₂.2.1 < m
      · have hne_q : q₁ ≠ q₂ := fun h => hq1 (h ▸ hq2)
        have hne_t : q₁ ≠ embeddedTranspose hmn q₂ := by
          intro h
          have : (embeddedTranspose hmn q₂).2.1 < m := by
            simp [embeddedTranspose, hq2]
          exact hq1 (h ▸ this)
        by_cases heq2 : q₂.1.1 = q₂.2.1
        · simp [schmidtHadamard, hq2, heq2, hne_q]
        · by_cases hlt2 : q₂.1.1 < q₂.2.1 <;>
            simp [schmidtHadamard, hq2, heq2, hlt2, hne_q, hne_t]
      · simp [schmidtHadamard, hq2]
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem schmidtHadamard_mem_unitaryGroup {m n : ℕ} (hmn : m ≤ n) :
    schmidtHadamard hmn ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr (schmidtHadamard_conjTranspose_mul_self hmn)

/-- Permutation matrix `(permMatrix π) p q = δ_{q, π p}`, satisfying
`unitaryConj (permMatrix π) (diagonal d) = diagonal (d ∘ π)`. -/
def permMatrix {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun p q => if q = π p then 1 else 0

theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) :
    permMatrix π ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (π p)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : π p ≠ π q := π.injective.ne hpq
      simp [hpq, hne]
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem permMatrix_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (d : ι → ℂ) :
    unitaryConj (permMatrix π) (Matrix.diagonal d) = Matrix.diagonal (d ∘ π) := by
  ext p q
  unfold unitaryConj permMatrix
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Function.comp_apply]
  rw [Finset.sum_eq_single (π q)]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (π p)]
    · by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq, π.injective.ne hpq]
    · intro r _ hr; simp [hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem schmidtHadamard_refl_comm_diag {n : ℕ} (d : Fin n → ℝ) :
    let δ : Fin n × Fin n → ℝ := fun r => if d r.1 ≠ 0 ∧ d r.2 ≠ 0 then 1 else 0
    (schmidtHadamard (le_refl n))ᴴ * Matrix.diagonal (fun r => (δ r : ℂ)) =
      Matrix.diagonal (fun r => (δ r : ℂ)) * (schmidtHadamard (le_refl n))ᴴ := by
  intro δ
  ext q p
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hH_zero : star (schmidtHadamard (le_refl n) p q) ≠ 0 → δ p = δ q := by
    intro hne
    have hne' : schmidtHadamard (le_refl n) p q ≠ 0 := by
      intro h0; apply hne; simp [h0]
    have hq_lt : q.2.1 < n := q.2.isLt
    have het : embeddedTranspose (le_refl n) q = (q.2, q.1) := by
      unfold embeddedTranspose; simp [hq_lt]
    simp only [schmidtHadamard, Matrix.of_apply, hq_lt, ↓reduceIte, het] at hne'
    by_cases h1 : q.1.1 = q.2.1
    · simp only [h1, ↓reduceIte] at hne'
      by_cases hpq : p = q
      · subst hpq; rfl
      · exact (hne' (by simp [hpq])).elim
    · by_cases h2 : q.1.1 < q.2.1
      · simp only [h1, h2, ↓reduceIte] at hne'
        by_cases hp1 : p = q
        · subst hp1; rfl
        · by_cases hp2 : p = (q.2, q.1)
          · subst hp2; dsimp [δ]; simp [and_comm]
          · exact (hne' (by simp [hp1, hp2])).elim
      · simp only [h1, h2, ↓reduceIte] at hne'
        by_cases hp2 : p = (q.2, q.1)
        · subst hp2; dsimp [δ]; simp [and_comm]
        · by_cases hp1 : p = q
          · subst hp1; rfl
          · exact (hne' (by simp [hp1, hp2])).elim
  simp only [Matrix.conjTranspose_apply]
  by_cases h0 : star (schmidtHadamard (le_refl n) p q) = 0
  · rw [h0]; simp
  · rw [hH_zero h0, mul_comm]

theorem schmidtHadamard_refl_conjTranspose_mul_rows {n : ℕ}
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    (∀ p : Fin n, ∀ x : Fin n × Fin n,
      ((schmidtHadamard (le_refl n))ᴴ * A) (p, p) x = A (p, p) x) ∧
    (∀ {p q : Fin n}, p < q → ∀ x : Fin n × Fin n,
      ((schmidtHadamard (le_refl n))ᴴ * A) (p, q) x =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (A (p, q) x + A (q, p) x) ∧
      ((schmidtHadamard (le_refl n))ᴴ * A) (q, p) x =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (A (p, q) x - A (q, p) x)) := by
  refine ⟨fun p x => ?_, fun {p q} hpq x => ⟨?_, ?_⟩⟩
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, schmidtHadamard, apply_ite star]
  · have het : embeddedTranspose (le_refl n) (p, q) = (q, p) := by
      unfold embeddedTranspose; simp [q.isLt]
    have hne_val : p.1 ≠ q.1 := ne_of_lt hpq
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, schmidtHadamard, hne_val, hpq,
      het, apply_ite (starRingEnd ℂ), add_mul, Finset.sum_add_distrib]
    ring
  · have het : embeddedTranspose (le_refl n) (q, p) = (p, q) := by
      unfold embeddedTranspose; simp [p.isLt]
    have hne_val : q.1 ≠ p.1 := ne_of_gt hpq
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, schmidtHadamard, hne_val,
      not_lt_of_gt hpq, het, apply_ite (starRingEnd ℂ), sub_mul, Finset.sum_sub_distrib]
    ring

end TruthMines.Results.AbsolutePPTSeparability
