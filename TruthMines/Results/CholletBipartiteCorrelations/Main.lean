module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TruthMines.Results.CholletBipartiteCorrelations.Defs
public import TruthMines.Results.CholletBipartiteCorrelations.ScalarGap
public import TruthMines.Results.CholletBipartiteCorrelations.DirectedCycles
public import TruthMines.Results.CholletBipartiteCorrelations.FischerMoments

/-!
# Strong Self-Conjugate Permanent Inequality for Bipartite Supports

This module assembles the main theorem and corollaries of the formalization:

* `bipartiteBlock_log_gap_refined` and `bipartiteBlock_log_gap` (Eq. (7)): quantitative
  logarithmic gap between `per B` and `per (B ⊙ B.map star)` for `B = bipartiteBlock X`.
* `bipartiteBlock_hadamard_star_permanent_le`: `per (B ⊙ B.map star) ≤ per B`.
* `bipartiteBlock_isDirectSum_of_eq`: equality forces a direct sum of `1 × 1` blocks `[1]` and
  `2 × 2` unit-modulus correlation blocks `!![1, ω; star ω, 1]`.
* `strong_self_conjugate_permanent_ineq`: for every finite complex positive semidefinite matrix `A`
  whose off-diagonal support graph is bipartite,
  `(A ⊙ A.map star).permanent ≤ A.permanent * ∏ i, A i i`.
* `strong_self_conjugate_permanent_zero_of_diag_zero`: if some diagonal entry vanishes, both sides
  are zero.
* `bipartite_correlation_log_gap` (Eq. (1)): for positive diagonal,
  `log ((per C).re / (per (C ⊙ C.map star)).re) ≥ (1 / 648) * ∑ e ∈ (supportGraph A).edgeFinset, ...`.
* `strong_self_conjugate_permanent_eq_iff`: exact `↔` equality classification.
* `chollet_self_conjugate_permanent_ineq`: the ordinary self-conjugate Chollet bound
  `(A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.CholletBipartiteCorrelations

section EdgeGapWeight

/-- Symmetric per-edge gap contribution `|c_{uv}|² (1 - |c_{uv}|²)` lifted to unordered pairs.
For Hermitian matrices `C`, `symEdgeGap C s(u, v) = ‖C u v‖² * (1 - ‖C u v‖²)`. -/
theorem symEdgeGap_mk_of_isHermitian {ι : Type*} {C : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (u v : ι) :
    symEdgeGap C s(u, v) = ‖C u v‖ ^ 2 * (1 - ‖C u v‖ ^ 2) := by
  have hsym : C v u = star (C u v) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hC v) u).symm
  simp only [symEdgeGap, Sym2.lift_mk, hsym, norm_star]
  ring

end EdgeGapWeight

section BlockTheorem

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Refined logarithmic gap (Eq. (7), first bound)** for a PSD bipartite block correlation
matrix `B = bipartiteBlock X`. -/
theorem bipartiteBlock_log_gap_refined {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    ∑ i : α, (rowWeightSum X i * (1 - rowWeightSum X i) / 96 +
      ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) / 648) ≤
      Real.log ((bipartiteBlock X).permanent.re /
        ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re) := by
  have hP_ge1 : 1 ≤ (bipartiteBlock X).permanent.re := one_le_bipartiteBlock_permanent_re hB
  have hP_pos : 0 < (bipartiteBlock X).permanent.re := by linarith
  have hdiag : ∀ x : α ⊕ β, bipartiteBlock X x x = 1 := by
    rintro (i | j) <;> simp [bipartiteBlock]
  have hQ_ge1 : 1 ≤ ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re :=
    one_le_hadamard_star_permanent_re hdiag
  have hQ_pos : 0 < ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re := by linarith
  have hlem1 := log_bipartiteBlock_permanent_ge hB
  have hlem2 := hadamard_star_bipartiteBlock_permanent_le hB (t := (17 / 12 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hprod_eq :
      (∏ i : α, (1 + ((17 / 12 : ℝ) - 1) * rowWeightSum X i +
        (2 - (17 / 12 : ℝ)) * rowWeightSqSum X i)) =
      ∏ i : α, (1 + 5 / 12 * rowWeightSum X i + 7 / 12 * rowWeightSqSum X i) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [hprod_eq] at hlem2
  have hfac_pos : ∀ i : α, 0 < 1 + 5 / 12 * rowWeightSum X i + 7 / 12 * rowWeightSqSum X i := by
    intro i
    have hr := rowWeightSum_nonneg X i
    have hs := rowWeightSqSum_nonneg X i
    linarith
  have hlogQ :
      Real.log ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re ≤
        ∑ i : α, Real.log (1 + 5 / 12 * rowWeightSum X i + 7 / 12 * rowWeightSqSum X i) := by
    calc
      Real.log ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re
          ≤ Real.log (∏ i : α, (1 + 5 / 12 * rowWeightSum X i + 7 / 12 * rowWeightSqSum X i)) :=
            Real.log_le_log hQ_pos hlem2
      _ = ∑ i : α, Real.log (1 + 5 / 12 * rowWeightSum X i + 7 / 12 * rowWeightSqSum X i) :=
            Real.log_prod fun i _ => (hfac_pos i).ne'
  rw [Real.log_div hP_pos.ne' hQ_pos.ne']
  have hdiff :
      ∑ i : α, (rowWeightSum X i * Real.log 2 -
          ((rowWeightSum X i) ^ 2 - rowWeightSqSum X i) * Real.log (4 / 3) -
          Real.log (1 + 5 / 12 * rowWeightSum X i + 7 / 12 * rowWeightSqSum X i)) ≤
        Real.log (bipartiteBlock X).permanent.re -
          Real.log ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re := by
    rw [Finset.sum_sub_distrib]
    linarith
  refine le_trans ?_ hdiff
  refine Finset.sum_le_sum fun i _ => ?_
  exact row_scalar_gap (rowWeightSum_nonneg X i) (rowWeightSum_le_one hB i)
    (rowWeightSqSum_nonneg X i) (rowWeightSqSum_le_sq X i)

/-- **Edge-sum logarithmic gap (Eq. (7), second bound)** for `bipartiteBlock X`:
`(1 / 648) ∑_{i, j} ‖X i j‖² (1 - ‖X i j‖²) ≤ log (per B / per (B ⊙ B̄))`. -/
theorem bipartiteBlock_log_gap {X : Matrix α β ℂ} (hB : (bipartiteBlock X).PosSemidef) :
    (1 / 648 : ℝ) * ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) ≤
      Real.log ((bipartiteBlock X).permanent.re /
        ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re) := by
  refine le_trans ?_ (bipartiteBlock_log_gap_refined hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrow : ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) =
      rowWeightSum X i - rowWeightSqSum X i := by
    unfold rowWeightSum rowWeightSqSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrow]
  have hr0 := rowWeightSum_nonneg X i
  have hr1 := rowWeightSum_le_one hB i
  have hprod : 0 ≤ rowWeightSum X i * (1 - rowWeightSum X i) := by nlinarith
  linarith

theorem bipartiteBlock_hadamard_star_permanent_le_re {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re ≤
      (bipartiteBlock X).permanent.re := by
  have hP_pos : 0 < (bipartiteBlock X).permanent.re := by
    linarith [one_le_bipartiteBlock_permanent_re hB]
  have hdiag : ∀ x : α ⊕ β, bipartiteBlock X x x = 1 := by
    rintro (i | j) <;> simp [bipartiteBlock]
  have hQ_pos : 0 < ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re := by
    linarith [one_le_hadamard_star_permanent_re hdiag]
  have hgap_nonneg :
      0 ≤ (1 / 648 : ℝ) * ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (entryWeight_le_one hB i j))
  have hlog_nonneg :
      0 ≤ Real.log ((bipartiteBlock X).permanent.re /
        ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re) :=
    le_trans hgap_nonneg (bipartiteBlock_log_gap hB)
  have hdiv_ge1 :
      1 ≤ (bipartiteBlock X).permanent.re /
        ((bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent).re := by
    have hexp := Real.exp_le_exp.mpr hlog_nonneg
    rw [Real.exp_zero, Real.exp_log (div_pos hP_pos hQ_pos)] at hexp
    exact hexp
  exact (one_le_div hQ_pos).mp hdiv_ge1

theorem bipartiteBlock_hadamard_star_permanent_le {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef) :
    (bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent ≤ (bipartiteBlock X).permanent := by
  rw [Complex.le_def]
  exact ⟨bipartiteBlock_hadamard_star_permanent_le_re hB,
    by rw [hadamard_star_permanent_im, bipartiteBlock_permanent_im hB]⟩

/-- Equality in `per (B ⊙ B̄) = per B` for `B = bipartiteBlock X` forces `B` to be permutationally
equivalent to a direct sum of `1 × 1` blocks `[1]` and `2 × 2` unit-modulus blocks. -/
theorem bipartiteBlock_isDirectSum_of_eq {X : Matrix α β ℂ}
    (hB : (bipartiteBlock X).PosSemidef)
    (heq : (bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent =
      (bipartiteBlock X).permanent) :
    IsDirectSumOfUnitAndTwoByTwoBlocks (bipartiteBlock X) := by
  classical
  -- Step 1: every entry satisfies `X i j = 0 ∨ ‖X i j‖ = 1`.
  have hP_pos : 0 < (bipartiteBlock X).permanent.re := by
    linarith [one_le_bipartiteBlock_permanent_re hB]
  have hsum_le :
      (1 / 648 : ℝ) * ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) ≤ 0 := by
    have hgap := bipartiteBlock_log_gap hB
    rw [heq, div_self hP_pos.ne', Real.log_one] at hgap
    exact hgap
  have hsum_zero : ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) = 0 := by
    have hnn : 0 ≤ ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (entryWeight_le_one hB i j))
    linarith
  have hentry_zero_or_one : ∀ i : α, ∀ j : β, X i j = 0 ∨ ‖X i j‖ = 1 := by
    intro i j
    have hrow0 : ∑ j' : β, ‖X i j'‖ ^ 2 * (1 - ‖X i j'‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => Finset.sum_nonneg fun j' _ =>
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (entryWeight_le_one hB i' j'))).mp
        hsum_zero i (Finset.mem_univ i)
    have hij0 : ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (entryWeight_le_one hB i j'))).mp
        hrow0 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hij0 with h0 | h1
    · left
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · right
      have hsq : ‖X i j‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (X i j)]
  -- Step 2: unit-modulus entries form a partial matching.
  have huniq_row : ∀ i : α, ∀ j₁ j₂ : β, ‖X i j₁‖ = 1 → ‖X i j₂‖ = 1 → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hle : ‖X i j₁‖ ^ 2 + ‖X i j₂‖ ^ 2 ≤ rowWeightSum X i := by
      unfold rowWeightSum
      have hsub : ({j₁, j₂} : Finset β) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ j ∈ ({j₁, j₂} : Finset β), ‖X i j‖ ^ 2 = ‖X i j₁‖ ^ 2 + ‖X i j₂‖ ^ 2 := by
        rw [Finset.sum_pair hne]
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hrow_le := rowWeightSum_le_one hB i
    rw [h1, h2] at hle
    norm_num at hle
    linarith
  have huniq_col : ∀ i₁ i₂ : α, ∀ j : β, ‖X i₁ j‖ = 1 → ‖X i₂ j‖ = 1 → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    by_contra hne
    have hle : ‖X i₁ j‖ ^ 2 + ‖X i₂ j‖ ^ 2 ≤ colWeightSum X j := by
      unfold colWeightSum
      have hsub : ({i₁, i₂} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ i ∈ ({i₁, i₂} : Finset α), ‖X i j‖ ^ 2 = ‖X i₁ j‖ ^ 2 + ‖X i₂ j‖ ^ 2 := by
        rw [Finset.sum_pair hne]
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hcol_le := colWeightSum_le_one hB j
    rw [h1, h2] at hle
    norm_num at hle
    linarith
  -- Step 3: partition `α` and `β` into matched pairs and unmatched isolated vertices.
  let Mα := {i : α // ∃ j : β, ‖X i j‖ = 1}
  let Uα := {i : α // ¬ ∃ j : β, ‖X i j‖ = 1}
  let Mβ := {j : β // ∃ i : α, ‖X i j‖ = 1}
  let Uβ := {j : β // ¬ ∃ i : α, ‖X i j‖ = 1}
  let mate : Mα ≃ Mβ :=
    { toFun := fun i => ⟨Classical.choose i.2, ⟨i.1, Classical.choose_spec i.2⟩⟩
      invFun := fun j => ⟨Classical.choose j.2, ⟨j.1, Classical.choose_spec j.2⟩⟩
      left_inv := fun i => by
        apply Subtype.ext
        have h1 : ‖X i.1 (Classical.choose i.2)‖ = 1 := Classical.choose_spec i.2
        have h2 : ‖X (Classical.choose (⟨i.1, h1⟩ : ∃ a : α, ‖X a (Classical.choose i.2)‖ = 1))
            (Classical.choose i.2)‖ = 1 :=
          Classical.choose_spec (⟨i.1, h1⟩ : ∃ a : α, ‖X a (Classical.choose i.2)‖ = 1)
        exact huniq_col _ _ _ h2 h1
      right_inv := fun j => by
        apply Subtype.ext
        have h1 : ‖X (Classical.choose j.2) j.1‖ = 1 := Classical.choose_spec j.2
        have h2 : ‖X (Classical.choose j.2)
            (Classical.choose (⟨j.1, h1⟩ : ∃ b : β, ‖X (Classical.choose j.2) b‖ = 1))‖ = 1 :=
          Classical.choose_spec (⟨j.1, h1⟩ : ∃ b : β, ‖X (Classical.choose j.2) b‖ = 1)
        exact huniq_row _ _ _ h2 h1 }
  have hmate_norm : ∀ i : Mα, ‖X i.1 (mate i).1‖ = 1 := fun i => Classical.choose_spec i.2
  have hX_eq_zero_of_ne_mate : ∀ (i : α) (j : β),
      (∀ (hi : ∃ b, ‖X i b‖ = 1), (mate ⟨i, hi⟩).1 ≠ j) → X i j = 0 := by
    intro i j hne
    rcases hentry_zero_or_one i j with h0 | h1
    · exact h0
    · exfalso
      have hi : ∃ b, ‖X i b‖ = 1 := ⟨j, h1⟩
      exact hne hi (huniq_row i _ j (hmate_norm ⟨i, hi⟩) h1)
  let k : ℕ := Fintype.card Mα
  let ℓ : ℕ := Fintype.card (Uα ⊕ Uβ)
  let eM : Fin k ≃ Mα := (Fintype.equivFin Mα).symm
  let eU : Fin ℓ ≃ Uα ⊕ Uβ := (Fintype.equivFin (Uα ⊕ Uβ)).symm
  let ω : Fin k → ℂ := fun r => X (eM r).1 (mate (eM r)).1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let e : (Fin 2 × Fin k) ⊕ Fin ℓ ≃ α ⊕ β :=
    { toFun := fun x =>
        match x with
        | Sum.inl (a, r) =>
          if a = 0 then Sum.inl (eM r).1 else Sum.inr (mate (eM r)).1
        | Sum.inr u =>
          match eU u with
          | Sum.inl i => Sum.inl i.1
          | Sum.inr j => Sum.inr j.1
      invFun := fun y =>
        match y with
        | Sum.inl i =>
          if hi : ∃ j : β, ‖X i j‖ = 1 then Sum.inl (0, eM.symm ⟨i, hi⟩)
          else Sum.inr (eU.symm (Sum.inl ⟨i, hi⟩))
        | Sum.inr j =>
          if hj : ∃ i : α, ‖X i j‖ = 1 then Sum.inl (1, eM.symm (mate.symm ⟨j, hj⟩))
          else Sum.inr (eU.symm (Sum.inr ⟨j, hj⟩))
      left_inv := fun x => by
        cases x with
        | inl p =>
          rcases p with ⟨a, r⟩
          fin_cases a
          · simp only [Fin.zero_eta, ↓reduceIte, (eM r).2, ↓reduceDIte]
            simp
          · simp only [Fin.mk_one, h10, ↓reduceIte, (mate (eM r)).2, ↓reduceDIte]
            simp
        | inr u =>
          dsimp only
          cases hu : eU u with
          | inl i =>
            simp only [i.2, ↓reduceDIte]
            have heq_u : eU.symm (Sum.inl i) = u := by rw [← hu, Equiv.symm_apply_apply]
            rw [heq_u]
          | inr j =>
            simp only [j.2, ↓reduceDIte]
            have heq_u : eU.symm (Sum.inr j) = u := by rw [← hu, Equiv.symm_apply_apply]
            rw [heq_u]
      right_inv := fun y => by
        cases y with
        | inl i =>
          by_cases hi : ∃ j : β, ‖X i j‖ = 1
          · simp [hi]
          · simp [hi]
        | inr j =>
          by_cases hj : ∃ i : α, ‖X i j‖ = 1
          · simp [hj]
          · simp [hj] }
  refine ⟨k, ℓ, ω, e, fun r => hmate_norm (eM r), ?_⟩
  ext (⟨a, r⟩ | u) (⟨a', r'⟩ | u')
  · -- Top-left block: `(Fin 2 × Fin k) × (Fin 2 × Fin k)`
    fin_cases a <;> fin_cases a'
    · by_cases hr : r = r'
      · subst hr
        simp [e, bipartiteBlock, Matrix.blockDiagonal_apply, unitModulusBlock]
      · have hne : (eM r).1 ≠ (eM r').1 := fun h => hr (eM.injective (Subtype.ext h))
        simp [e, bipartiteBlock, Matrix.blockDiagonal_apply, hr, Matrix.one_apply_ne hne]
    · by_cases hr : r = r'
      · subst hr
        simp [e, bipartiteBlock, Matrix.blockDiagonal_apply, unitModulusBlock, ω]
      · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Fin.zero_eta, ↓reduceIte,
          Fin.mk_one, h10, bipartiteBlock, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁,
          Matrix.blockDiagonal_apply, hr]
        refine hX_eq_zero_of_ne_mate (eM r).1 (mate (eM r')).1 fun hi heq_m => ?_
        have hsub : (⟨(eM r).1, hi⟩ : Mα) = eM r := Subtype.ext rfl
        rw [hsub] at heq_m
        exact hr (eM.injective (mate.injective (Subtype.ext heq_m)))
    · by_cases hr : r = r'
      · subst hr
        simp [e, bipartiteBlock, Matrix.blockDiagonal_apply, unitModulusBlock, ω,
          Matrix.conjTranspose_apply]
      · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Fin.zero_eta, ↓reduceIte,
          Fin.mk_one, h10, bipartiteBlock, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁,
          Matrix.blockDiagonal_apply, hr, Matrix.conjTranspose_apply]
        have h0 : X (eM r').1 (mate (eM r)).1 = 0 := by
          refine hX_eq_zero_of_ne_mate (eM r').1 (mate (eM r)).1 fun hi heq_m => ?_
          have hsub : (⟨(eM r').1, hi⟩ : Mα) = eM r' := Subtype.ext rfl
          rw [hsub] at heq_m
          exact hr (eM.injective (mate.injective (Subtype.ext heq_m))).symm
        simp [h0]
    · by_cases hr : r = r'
      · subst hr
        simp [e, bipartiteBlock, Matrix.blockDiagonal_apply, unitModulusBlock]
      · have hne : (mate (eM r)).1 ≠ (mate (eM r')).1 := fun h =>
          hr (eM.injective (mate.injective (Subtype.ext h)))
        simp [e, bipartiteBlock, Matrix.blockDiagonal_apply, hr, Matrix.one_apply_ne hne]
  · -- Top-right block: `(Fin 2 × Fin k) × Fin ℓ`
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    fin_cases a
    · cases hu : eU u' with
      | inl i' =>
        have hne : (eM r).1 ≠ i'.1 := fun h => i'.2 (h ▸ (eM r).2)
        simp [e, hu, bipartiteBlock, Matrix.one_apply_ne hne]
      | inr j' =>
        simp only [e, Equiv.coe_fn_mk, Fin.zero_eta, ↓reduceIte, hu, bipartiteBlock,
          Matrix.fromBlocks_apply₁₂]
        refine hX_eq_zero_of_ne_mate (eM r).1 j'.1 fun hi heq_m => ?_
        exact j'.2 ⟨(eM r).1, heq_m ▸ hmate_norm ⟨(eM r).1, hi⟩⟩
    · cases hu : eU u' with
      | inl i' =>
        simp only [e, Equiv.coe_fn_mk, Fin.mk_one, h10, ↓reduceIte, hu, bipartiteBlock,
          Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply]
        have h0 : X i'.1 (mate (eM r)).1 = 0 :=
          hX_eq_zero_of_ne_mate i'.1 (mate (eM r)).1 fun hi _ => False.elim (i'.2 hi)
        simp [h0]
      | inr j' =>
        have hne : (mate (eM r)).1 ≠ j'.1 := fun h => j'.2 (h ▸ (mate (eM r)).2)
        simp [e, hu, bipartiteBlock, Matrix.one_apply_ne hne]
  · -- Bottom-left block: `Fin ℓ × (Fin 2 × Fin k)`
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    fin_cases a'
    · cases hu : eU u with
      | inl i =>
        have hne : i.1 ≠ (eM r').1 := fun h => i.2 (h.symm ▸ (eM r').2)
        simp [e, hu, bipartiteBlock, Matrix.one_apply_ne hne]
      | inr j =>
        simp only [e, Equiv.coe_fn_mk, Fin.zero_eta, ↓reduceIte, hu, bipartiteBlock,
          Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply]
        have h0 : X (eM r').1 j.1 = 0 :=
          hX_eq_zero_of_ne_mate (eM r').1 j.1 fun hi heq_m =>
            j.2 ⟨(eM r').1, heq_m ▸ hmate_norm ⟨(eM r').1, hi⟩⟩
        simp [h0]
    · cases hu : eU u with
      | inl i =>
        simp only [e, Equiv.coe_fn_mk, Fin.mk_one, h10, ↓reduceIte, hu, bipartiteBlock,
          Matrix.fromBlocks_apply₁₂]
        exact hX_eq_zero_of_ne_mate i.1 (mate (eM r')).1 fun hi _ => False.elim (i.2 hi)
      | inr j =>
        have hne : j.1 ≠ (mate (eM r')).1 := fun h => j.2 (h.symm ▸ (mate (eM r')).2)
        simp [e, hu, bipartiteBlock, Matrix.one_apply_ne hne]
  · -- Bottom-right block: `Fin ℓ × Fin ℓ`
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
    cases hu : eU u with
    | inl i =>
      cases hu' : eU u' with
      | inl i' =>
        by_cases h : u = u'
        · subst h
          have hii' : i = i' := Sum.inl.inj (hu.symm.trans hu')
          subst hii'
          simp [e, hu, bipartiteBlock]
        · have hne : i.1 ≠ i'.1 := fun heq_v =>
            h (eU.injective (by rw [hu, hu', Subtype.ext heq_v]))
          simp [e, hu, hu', bipartiteBlock, Matrix.one_apply_ne h, Matrix.one_apply_ne hne]
      | inr j' =>
        have hne : u ≠ u' := fun h => by subst h; rw [hu] at hu'; cases hu'
        simp only [e, Equiv.coe_fn_mk, hu, hu', bipartiteBlock, Matrix.fromBlocks_apply₁₂,
          Matrix.one_apply_ne hne]
        exact hX_eq_zero_of_ne_mate i.1 j'.1 fun hi _ => False.elim (i.2 hi)
    | inr j =>
      cases hu' : eU u' with
      | inl i' =>
        have hne : u ≠ u' := fun h => by subst h; rw [hu] at hu'; cases hu'
        simp only [e, Equiv.coe_fn_mk, hu, hu', bipartiteBlock, Matrix.fromBlocks_apply₂₁,
          Matrix.conjTranspose_apply, Matrix.one_apply_ne hne]
        have h0 : X i'.1 j.1 = 0 :=
          hX_eq_zero_of_ne_mate i'.1 j.1 fun hi _ => False.elim (i'.2 hi)
        simp [h0]
      | inr j' =>
        by_cases h : u = u'
        · subst h
          have hjj' : j = j' := Sum.inr.inj (hu.symm.trans hu')
          subst hjj'
          simp [e, hu, bipartiteBlock]
        · have hne : j.1 ≠ j'.1 := fun heq_v =>
            h (eU.injective (by rw [hu, hu', Subtype.ext heq_v]))
          simp [e, hu, hu', bipartiteBlock, Matrix.one_apply_ne h, Matrix.one_apply_ne hne]

end BlockTheorem

section GeneralTheorems

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Helper connecting the undirected edge sum of `supportGraph C` to the cross-block double sum
under a bipartite block reindexing `C.submatrix e e = bipartiteBlock X`. -/
private lemma sum_edgeFinset_eq_block_sum {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {C : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (e : α ⊕ β ≃ ι) (X : Matrix α β ℂ) (hsub : C.submatrix e e = bipartiteBlock X) :
    letI := Classical.decRel (supportGraph C).Adj
    ∑ ed ∈ (supportGraph C).edgeFinset, symEdgeGap C ed =
      ∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2) := by
  classical
  have hX_eq : ∀ (i : α) (j : β), C (e (Sum.inl i)) (e (Sum.inr j)) = X i j := fun i j => by
    have h := congrFun (congrFun hsub (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.submatrix_apply, bipartiteBlock] using h
  have hL_zero : ∀ i i' : α, i ≠ i' → C (e (Sum.inl i)) (e (Sum.inl i')) = 0 := fun i i' hne => by
    have h := congrFun (congrFun hsub (Sum.inl i)) (Sum.inl i')
    simpa [Matrix.submatrix_apply, bipartiteBlock, Matrix.one_apply_ne hne] using h
  have hR_zero : ∀ j j' : β, j ≠ j' → C (e (Sum.inr j)) (e (Sum.inr j')) = 0 := fun j j' hne => by
    have h := congrFun (congrFun hsub (Sum.inr j)) (Sum.inr j')
    simpa [Matrix.submatrix_apply, bipartiteBlock, Matrix.one_apply_ne hne] using h
  -- Restrict the RHS double sum to nonzero entries `X i j ≠ 0`.
  let nzPairs : Finset (α × β) := Finset.univ.filter fun p => X p.1 p.2 ≠ 0
  have hrhs :
      (∑ i : α, ∑ j : β, ‖X i j‖ ^ 2 * (1 - ‖X i j‖ ^ 2)) =
        ∑ p ∈ nzPairs, ‖X p.1 p.2‖ ^ 2 * (1 - ‖X p.1 p.2‖ ^ 2) := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    have h0 : X p.1 p.2 = 0 := by
      simpa [nzPairs] using hnot
    simp [h0]
  rw [hrhs]
  symm
  refine Finset.sum_nbij (fun p : α × β => s(e (Sum.inl p.1), e (Sum.inr p.2))) ?_ ?_ ?_ ?_
  · intro p hp
    have hnz : X p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      supportGraph_adj_iff_of_isHermitian hC]
    refine ⟨fun heq => Sum.inl_ne_inr (e.injective heq), ?_⟩
    rw [hX_eq]
    exact hnz
  · intro p₁ _ p₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj (e.injective h1)) (Sum.inr.inj (e.injective h2))
    · exact False.elim (Sum.inl_ne_inr (e.injective h1))
  · intro ed hed
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at hed
    induction ed using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, supportGraph_adj_iff_of_isHermitian hC] at hed
      rcases hed with ⟨hne, hCnz⟩
      cases hu : e.symm u with
      | inl i =>
        cases hv : e.symm v with
        | inl i' =>
          have hii' : i ≠ i' := fun h => hne (by
            rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, hu, hv, h])
          exfalso
          apply hCnz
          rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, hu, hv]
          exact hL_zero i i' hii'
        | inr j =>
          have hnz : X i j ≠ 0 := by
            rw [← hX_eq i j, ← hu, ← hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hCnz
          refine ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩), ?_⟩
          simp [← hu, ← hv]
      | inr j =>
        cases hv : e.symm v with
        | inl i =>
          have hCvu : C v u ≠ 0 := by
            have hsym : C v u = star (C u v) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hC v) u).symm
            rw [hsym]
            simpa using hCnz
          have hnz : X i j ≠ 0 := by
            rw [← hX_eq i j, ← hv, ← hu, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hCvu
          refine ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩), ?_⟩
          dsimp only
          rw [← hv, ← hu, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Sym2.eq_swap]
        | inr j' =>
          have hjj' : j ≠ j' := fun h => hne (by
            rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, hu, hv, h])
          exfalso
          apply hCnz
          rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, hu, hv]
          exact hR_zero j j' hjj'
  · intro p _
    rw [symEdgeGap_mk_of_isHermitian hC, hX_eq]

/-- For a unit-diagonal PSD matrix `C` with bipartite off-diagonal support, `per C` is real and
at least `1`. -/
theorem correlation_permanent_im_and_ge_one {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ u, C u u = 1) (hbip : (supportGraph C).IsBipartite) :
    C.permanent.im = 0 ∧ 1 ≤ C.permanent.re := by
  obtain ⟨α, β, _, _, _, _, e, X, hsub, hB⟩ := exists_bipartiteBlock_reindex hC hdiag hbip
  have hP : C.permanent = (bipartiteBlock X).permanent := by
    rw [← TruthMines.Core.LinearAlgebra.permanent_submatrix_equiv e C, hsub]
  rw [hP]
  exact ⟨bipartiteBlock_permanent_im hB, one_le_bipartiteBlock_permanent_re hB⟩

/-- **Quantitative logarithmic gap (Eq. (1))** for a unit-diagonal PSD correlation matrix `C`
with bipartite support. -/
theorem correlation_log_gap {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ u, C u u = 1) (hbip : (supportGraph C).IsBipartite) :
    letI := Classical.decRel (supportGraph C).Adj
    (1 / 648 : ℝ) * ∑ ed ∈ (supportGraph C).edgeFinset, symEdgeGap C ed ≤
      Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re) := by
  classical
  obtain ⟨α, β, _, _, _, _, e, X, hsub, hB⟩ := exists_bipartiteBlock_reindex hC hdiag hbip
  have hP : C.permanent = (bipartiteBlock X).permanent := by
    rw [← TruthMines.Core.LinearAlgebra.permanent_submatrix_equiv e C, hsub]
  have hQ : (C ⊙ C.map star).permanent = (bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent := by
    rw [← TruthMines.Core.LinearAlgebra.permanent_submatrix_equiv e (C ⊙ C.map star), ← hadamard_star_submatrix,
      hsub]
  rw [hP, hQ, sum_edgeFinset_eq_block_sum hC.isHermitian e X hsub]
  exact bipartiteBlock_log_gap hB

/-- **Unit-diagonal strong self-conjugate permanent inequality and equality classification.** -/
theorem correlation_hadamard_star_permanent_le {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ u, C u u = 1) (hbip : (supportGraph C).IsBipartite) :
    (C ⊙ C.map star).permanent ≤ C.permanent := by
  obtain ⟨α, β, _, _, _, _, e, X, hsub, hB⟩ := exists_bipartiteBlock_reindex hC hdiag hbip
  have hP : C.permanent = (bipartiteBlock X).permanent := by
    rw [← TruthMines.Core.LinearAlgebra.permanent_submatrix_equiv e C, hsub]
  have hQ : (C ⊙ C.map star).permanent = (bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent := by
    rw [← TruthMines.Core.LinearAlgebra.permanent_submatrix_equiv e (C ⊙ C.map star), ← hadamard_star_submatrix,
      hsub]
  rw [hP, hQ]
  exact bipartiteBlock_hadamard_star_permanent_le hB

theorem correlation_eq_iff_isDirectSum {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ u, C u u = 1) (hbip : (supportGraph C).IsBipartite) :
    (C ⊙ C.map star).permanent = C.permanent ↔ IsDirectSumOfUnitAndTwoByTwoBlocks C := by
  constructor
  · intro heq
    obtain ⟨α, β, _, _, _, _, e, X, hsub, hB⟩ := exists_bipartiteBlock_reindex hC hdiag hbip
    have hP : C.permanent = (bipartiteBlock X).permanent := by
      rw [← TruthMines.Core.LinearAlgebra.permanent_submatrix_equiv e C, hsub]
    have hQ : (C ⊙ C.map star).permanent =
        (bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent := by
      rw [← TruthMines.Core.LinearAlgebra.permanent_submatrix_equiv e (C ⊙ C.map star), ← hadamard_star_submatrix,
        hsub]
    rw [hP, hQ] at heq
    obtain ⟨k, ℓ, ω, e', hω, hsub'⟩ := bipartiteBlock_isDirectSum_of_eq hB heq
    refine ⟨k, ℓ, ω, e'.trans e, hω, ?_⟩
    rw [← hsub', ← hsub]
    rfl
  · exact permanent_eq_hadamard_star_of_isDirectSum

/-- For any PSD matrix `A` with bipartite off-diagonal support, `A.permanent` is real and
nonnegative, and `∏ i, A i i ≤ A.permanent`. -/
theorem permanent_im_and_prod_diag_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hbip : (supportGraph A).IsBipartite) :
    A.permanent.im = 0 ∧ 0 ≤ A.permanent.re ∧ (∏ i : ι, A i i) ≤ A.permanent := by
  by_cases hpos : ∀ u : ι, A u u ≠ 0
  · let C := diagonalNormalization A
    have hC : C.PosSemidef := posSemidef_diagonalNormalization hA
    have hdiag : ∀ u, C u u = 1 := diagonalNormalization_diag hA hpos
    have hbipC : (supportGraph C).IsBipartite := by
      rw [supportGraph_diagonalNormalization hA hpos]
      exact hbip
    obtain ⟨hC_im, hC_ge1⟩ := correlation_permanent_im_and_ge_one hC hdiag hbipC
    have hprod_eq : ∏ u : ι, A u u = ((∏ u : ι, (A u u).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun u _ => diag_eq_ofReal hA u
    have hprod_pos : 0 < ∏ u : ι, (A u u).re :=
      Finset.prod_pos fun u _ => (diag_ne_zero_iff_re_pos hA u).mp (hpos u)
    have hC_real : C.permanent = (C.permanent.re : ℂ) := by
      apply Complex.ext <;> simp [hC_im]
    have hA_perm : A.permanent = (((∏ u : ι, (A u u).re) * C.permanent.re : ℝ) : ℂ) := by
      rw [permanent_eq_prod_diag_mul_diagonalNormalization hA hpos, hprod_eq, hC_real]
      push_cast; rfl
    refine ⟨by rw [hA_perm, Complex.ofReal_im], ?_, ?_⟩
    · rw [hA_perm, Complex.ofReal_re]
      nlinarith
    · rw [Complex.le_def, hprod_eq, hA_perm, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_im]
      exact ⟨by nlinarith, rfl⟩
  · push Not at hpos
    obtain ⟨u, hu⟩ := hpos
    have hA0 : A.permanent = 0 := permanent_eq_zero_of_diag_eq_zero hA hu
    have hprod0 : ∏ i : ι, A i i = 0 := Finset.prod_eq_zero (Finset.mem_univ u) hu
    simp [hA0, hprod0]

/-- **Main Theorem (Strong self-conjugate permanent inequality for bipartite supports)**:
for every finite complex positive semidefinite matrix `A` whose off-diagonal support graph is
bipartite,
```
(A ⊙ A.map star).permanent ≤ A.permanent * ∏ i, A i i.
``` -/
theorem strong_self_conjugate_permanent_ineq_proof {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hbip : (supportGraph A).IsBipartite) :
    (A ⊙ A.map star).permanent ≤ A.permanent * ∏ i : ι, A i i := by
  by_cases hpos : ∀ u : ι, A u u ≠ 0
  · let C := diagonalNormalization A
    have hC : C.PosSemidef := posSemidef_diagonalNormalization hA
    have hdiag : ∀ u, C u u = 1 := diagonalNormalization_diag hA hpos
    have hbipC : (supportGraph C).IsBipartite := by
      rw [supportGraph_diagonalNormalization hA hpos]
      exact hbip
    have hleC := correlation_hadamard_star_permanent_le hC hdiag hbipC
    have hprod_eq : ∏ u : ι, A u u = ((∏ u : ι, (A u u).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun u _ => diag_eq_ofReal hA u
    have hprod_sq_nonneg : (0 : ℝ) ≤ (∏ u : ι, (A u u).re) ^ 2 := sq_nonneg _
    rw [hadamard_star_permanent_eq_prod_diag_sq_mul_diagonalNormalization hA hpos,
      permanent_eq_prod_diag_mul_diagonalNormalization hA hpos]
    have hrhs_eq :
        (∏ u : ι, A u u) * C.permanent * (∏ u : ι, A u u) =
          (∏ u : ι, A u u) ^ 2 * C.permanent := by ring
    rw [hrhs_eq, hprod_eq]
    rw [Complex.le_def] at hleC ⊢
    rcases hleC with ⟨hle_re, heq_im⟩
    have hsq_ofReal : (((∏ u : ι, (A u u).re : ℝ) : ℂ) ^ 2) =
        (((∏ u : ι, (A u u).re) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsq_ofReal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact ⟨mul_le_mul_of_nonneg_left hle_re hprod_sq_nonneg, by rw [heq_im]⟩
  · push Not at hpos
    obtain ⟨u, hu⟩ := hpos
    rw [hadamard_star_permanent_eq_zero_of_diag_eq_zero hA hu,
      permanent_eq_zero_of_diag_eq_zero hA hu, zero_mul]

/-- Zero-diagonal vanishing: if some diagonal entry of a PSD matrix `A` is zero, both sides of
the strong self-conjugate permanent inequality vanish. -/
theorem strong_self_conjugate_permanent_zero_of_diag_zero_proof {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hzero : ∃ u : ι, A u u = 0) :
    (A ⊙ A.map star).permanent = 0 ∧ A.permanent * ∏ i : ι, A i i = 0 := by
  obtain ⟨u, hu⟩ := hzero
  exact ⟨hadamard_star_permanent_eq_zero_of_diag_eq_zero hA hu,
    by rw [permanent_eq_zero_of_diag_eq_zero hA hu, zero_mul]⟩

/-- **Main Theorem, Equation (1) (Quantitative logarithmic gap over edges)**: for a PSD matrix `A`
with bipartite support and positive diagonal, let `C = diagonalNormalization A`. Then
```
(1 / 648) * ∑ e ∈ (supportGraph A).edgeFinset, symEdgeGap C e
  ≤ Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re).
``` -/
theorem bipartite_correlation_log_gap_proof {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hbip : (supportGraph A).IsBipartite) (hpos : ∀ u : ι, A u u ≠ 0) :
    let C := diagonalNormalization A
    letI := Classical.decRel (supportGraph A).Adj
    (1 / 648 : ℝ) * ∑ ed ∈ (supportGraph A).edgeFinset, symEdgeGap C ed ≤
      Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re) := by
  classical
  let C := diagonalNormalization A
  have hC : C.PosSemidef := posSemidef_diagonalNormalization hA
  have hdiag : ∀ u, C u u = 1 := diagonalNormalization_diag hA hpos
  have hG : supportGraph C = supportGraph A := supportGraph_diagonalNormalization hA hpos
  have hbipC : (supportGraph C).IsBipartite := hG ▸ hbip
  have hgap := correlation_log_gap hC hdiag hbipC
  have hedge : (supportGraph C).edgeFinset = (supportGraph A).edgeFinset := by
    simp [hG]
  simpa [C, hedge] using hgap

/-- **Main Theorem (Equality classification)**: for a PSD matrix `A` with bipartite support and
positive diagonal, equality in the strong self-conjugate permanent inequality holds if and only
if `diagonalNormalization A` is permutationally equivalent to a direct sum of `1 × 1` blocks `[1]`
and `2 × 2` blocks `!![1, ω; star ω, 1]` with `‖ω‖ = 1`. -/
theorem strong_self_conjugate_permanent_eq_iff_proof {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hbip : (supportGraph A).IsBipartite) (hpos : ∀ u : ι, A u u ≠ 0) :
    (A ⊙ A.map star).permanent = A.permanent * ∏ i : ι, A i i ↔
      IsDirectSumOfUnitAndTwoByTwoBlocks (diagonalNormalization A) := by
  let C := diagonalNormalization A
  have hC : C.PosSemidef := posSemidef_diagonalNormalization hA
  have hdiag : ∀ u, C u u = 1 := diagonalNormalization_diag hA hpos
  have hbipC : (supportGraph C).IsBipartite := by
    rw [supportGraph_diagonalNormalization hA hpos]
    exact hbip
  have hprod_ne : (∏ u : ι, A u u) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun u _ => hpos u)
  have hscaled :
      ((A ⊙ A.map star).permanent = A.permanent * ∏ i : ι, A i i) ↔
        (C ⊙ C.map star).permanent = C.permanent := by
    rw [hadamard_star_permanent_eq_prod_diag_sq_mul_diagonalNormalization hA hpos,
      permanent_eq_prod_diag_mul_diagonalNormalization hA hpos]
    have hrhs : (∏ u : ι, A u u) * C.permanent * (∏ u : ι, A u u) =
        (∏ u : ι, A u u) ^ 2 * C.permanent := by ring
    rw [hrhs]
    exact mul_right_inj' hprod_ne
  exact hscaled.trans (correlation_eq_iff_isDirectSum hC hdiag hbipC)

/-- **Corollary (Ordinary self-conjugate Chollet bound for bipartite supports)**:
for every finite complex PSD matrix `A` with bipartite off-diagonal support,
`(A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent`. -/
theorem chollet_self_conjugate_permanent_ineq_proof {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hbip : (supportGraph A).IsBipartite) :
    (A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent := by
  obtain ⟨hA_im, hA_nonneg, hdiag_le⟩ := permanent_im_and_prod_diag_le hA hbip
  have hstar_eq : (A.map star).permanent = A.permanent := by
    rw [TruthMines.Core.LinearAlgebra.permanent_map_star]
    apply Complex.ext
    · simp
    · simp [hA_im]
  rw [hstar_eq]
  refine le_trans (strong_self_conjugate_permanent_ineq_proof hA hbip) ?_
  rw [Complex.le_def] at hdiag_le ⊢
  rcases hdiag_le with ⟨hre_le, him_eq⟩
  have hprod_im : (∏ i : ι, A i i).im = 0 := by rw [him_eq, hA_im]
  simp only [Complex.mul_re, Complex.mul_im, hA_im, hprod_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact ⟨mul_le_mul_of_nonneg_left hre_le hA_nonneg, trivial⟩

end GeneralTheorems

end TruthMines.Results.CholletBipartiteCorrelations
