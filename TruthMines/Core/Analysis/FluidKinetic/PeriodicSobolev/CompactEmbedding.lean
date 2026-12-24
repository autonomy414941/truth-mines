module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.Space

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rellich–Kondrachov Compact Embedding on `𝕋^d`

This module proves the periodic Rellich–Kondrachov theorem for arbitrary dimension `d : ℕ` and
real Sobolev indices `t < s`:

* `freqCutoffCLM s t R : H^s(𝕋^d) →L[ℂ] H^t(𝕋^d)`: Fourier truncation to the finite frequency
  cube `freqCube d R = [-R, R]^d`.
* `isCompactOperator_freqCutoffCLM`: every finite frequency truncation has finite-dimensional range
  and is therefore a compact linear operator.
* `opNorm_inclusion_sub_freqCutoff_le`: explicit operator-norm tail bound
  `‖inclusionCLM hst - freqCutoffCLM s t R‖ ≤ (1 + (2π (R + 1))²) ^ (-(s - t) / 2)`.
* `isCompactOperator_inclusionCLM`: for every `t < s`, `inclusionCLM hst.le : H^s(𝕋^d) →L[ℂ] H^t(𝕋^d)`
  is a compact operator (`IsCompactOperator`).
* `isCompact_closure_image_bounded_inclusion` and `totallyBounded_image_bounded_inclusion`:
  bounded subsets of `H^s(𝕋^d)` have relatively compact (and totally bounded) images in `H^t(𝕋^d)`.
* `exists_convergent_subseq_of_bounded`: every bounded sequence in `H^s(𝕋^d)` admits a strongly
  convergent subsequence in `H^t(𝕋^d)`.
* `isCompactOperator_toL2CLM` and `exists_convergent_subseq_L2_of_bounded`: compact embedding
  `H^s(𝕋^d) ↪ L²(𝕋^d)` for every `0 < s`.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic

noncomputable section

open Filter Topology Metric Set

variable {d : ℕ} {s t : ℝ}

/-- Finite-rank Fourier truncation onto `freqCube d R = [-R, R]^d`, viewed as a continuous linear
operator `H^s(𝕋^d) →L[ℂ] H^t(𝕋^d)`. -/
def freqCutoffCLM (s t : ℝ) (R : ℕ) : PeriodicSobolev d s →L[ℂ] PeriodicSobolev d t :=
  PeriodicSobolev.multiplierCLM s t
    (fun k => if k ∈ freqCube d R then 1 else 0)
    (le_trans (sobolevWeight_nonneg (t - s) 0)
      (Finset.le_sup' (fun k => sobolevWeight (t - s) k)
        (mem_freqCube_iff.mpr fun _ => by simp : (0 : Fin d → ℤ) ∈ freqCube d R)))
    fun k => by
      split_ifs with hk
      · rw [norm_one, one_mul]
        exact Finset.le_sup' (fun j => sobolevWeight (t - s) j) hk
      · rw [norm_zero, zero_mul]
        exact le_trans (sobolevWeight_nonneg (t - s) 0)
          (Finset.le_sup' (fun j => sobolevWeight (t - s) j)
            (mem_freqCube_iff.mpr fun _ => by simp : (0 : Fin d → ℤ) ∈ freqCube d R))

@[simp]
theorem coeff_freqCutoffCLM (s t : ℝ) (R : ℕ) (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (freqCutoffCLM s t R f).coeff k = if k ∈ freqCube d R then f.coeff k else 0 := by
  simp [freqCutoffCLM]

theorem freqCutoffCLM_mem_span (s t : ℝ) (R : ℕ) (f : PeriodicSobolev d s) :
    freqCutoffCLM s t R f ∈
      Submodule.span ℂ ((PeriodicSobolev.mode (d := d) t) '' (freqCube d R : Set (Fin d → ℤ))) := by
  have heq : freqCutoffCLM s t R f = ∑ k ∈ freqCube d R, f.coeff k • PeriodicSobolev.mode t k := by
    apply PeriodicSobolev.ext_coeff
    intro m
    simp only [coeff_freqCutoffCLM, PeriodicSobolev.coeff_sum, PeriodicSobolev.coeff_smul,
      PeriodicSobolev.coeff_mode, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [heq]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- Every finite frequency truncation `freqCutoffCLM s t R` is a compact operator because its image
lies in the finite-dimensional span of `{mode t k | k ∈ freqCube d R}`. -/
theorem isCompactOperator_freqCutoffCLM (s t : ℝ) (R : ℕ) :
    IsCompactOperator (freqCutoffCLM (d := d) s t R) := by
  let V : Submodule ℂ (PeriodicSobolev d t) :=
    Submodule.span ℂ ((PeriodicSobolev.mode (d := d) t) '' (freqCube d R : Set (Fin d → ℤ)))
  have : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ
      ((freqCube d R).finite_toSet.image (PeriodicSobolev.mode t))
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  let T : PeriodicSobolev d s →L[ℂ] V :=
    (freqCutoffCLM (d := d) s t R).codRestrict V (freqCutoffCLM_mem_span s t R)
  have hT_bdd : Bornology.IsBounded (T '' ball (0 : PeriodicSobolev d s) 1) :=
    T.lipschitzWith.isBounded_image isBounded_ball
  have hT_comp : IsCompactOperator T :=
    (isCompactOperator_iff_isCompact_closure_image_ball T.toLinearMap (r := 1) one_pos).mpr
      hT_bdd.isCompact_closure
  have hsub :
      (V.subtypeL.comp T : PeriodicSobolev d s → PeriodicSobolev d t) =
        freqCutoffCLM (d := d) s t R := by
    ext f
    rfl
  rw [← hsub]
  exact hT_comp.clm_comp V.subtypeL

/-- Explicit operator-norm tail estimate for frequency truncation:
`‖inclusionCLM hst - freqCutoffCLM s t R‖ ≤ freqTailBound (s - t) R`. -/
theorem opNorm_inclusion_sub_freqCutoff_le (hst : t ≤ s) (R : ℕ) :
    ‖PeriodicSobolev.inclusionCLM (d := d) hst - freqCutoffCLM (d := d) s t R‖ ≤
      freqTailBound (s - t) R := by
  let tail : PeriodicSobolev d s →L[ℂ] PeriodicSobolev d t :=
    PeriodicSobolev.multiplierCLM s t
      (fun k => if k ∈ freqCube d R then 0 else 1) (freqTailBound_nonneg (s - t) R) fun k => by
        split_ifs with hk
        · rw [norm_zero, zero_mul]
          exact freqTailBound_nonneg (s - t) R
        · rw [norm_one, one_mul]
          exact sobolevWeight_tail_le hst hk
  have heq : PeriodicSobolev.inclusionCLM (d := d) hst - freqCutoffCLM (d := d) s t R = tail := by
    ext f : 1
    apply PeriodicSobolev.ext_coeff
    intro k
    simp only [sub_apply, PeriodicSobolev.coeff_sub,
      PeriodicSobolev.coeff_inclusionCLM, coeff_freqCutoffCLM, tail,
      PeriodicSobolev.coeff_multiplierCLM]
    split_ifs <;> simp
  rw [heq]
  exact PeriodicSobolev.opNorm_multiplierCLM_le _ _ _ _ _

/-- **Periodic Rellich–Kondrachov Theorem**: for any dimension `d : ℕ` and any real Sobolev
indices `t < s`, the continuous inclusion `inclusionCLM hst.le : H^s(𝕋^d) →L[ℂ] H^t(𝕋^d)` is a
compact operator. -/
theorem isCompactOperator_inclusionCLM (hst : t < s) :
    IsCompactOperator (PeriodicSobolev.inclusionCLM (d := d) hst.le) := by
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun R : ℕ => freqCutoffCLM (d := d) s t R) ?_
    (Eventually.of_forall fun R => isCompactOperator_freqCutoffCLM s t R)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_)
    (tendsto_freqTailBound_zero (sub_pos.mpr hst))
  rw [norm_sub_rev]
  exact opNorm_inclusion_sub_freqCutoff_le hst.le R

/-- Every bounded subset of `H^s(𝕋^d)` has relatively compact image in `H^t(𝕋^d)` for `t < s`. -/
theorem isCompact_closure_image_bounded_inclusion (hst : t < s)
    {S : Set (PeriodicSobolev d s)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (PeriodicSobolev.inclusionCLM hst.le '' S)) :=
  (isCompactOperator_inclusionCLM hst).isCompact_closure_image_of_bounded hS

/-- Every bounded subset of `H^s(𝕋^d)` has totally bounded image in `H^t(𝕋^d)` for `t < s`. -/
theorem totallyBounded_image_bounded_inclusion (hst : t < s)
    {S : Set (PeriodicSobolev d s)} (hS : Bornology.IsBounded S) :
    TotallyBounded (PeriodicSobolev.inclusionCLM hst.le '' S) :=
  (isCompact_closure_image_bounded_inclusion hst hS).totallyBounded.subset subset_closure

/-- Sequential Rellich–Kondrachov compactness: every bounded sequence in `H^s(𝕋^d)` has a
subsequence that converges strongly in `H^t(𝕋^d)` whenever `t < s`. -/
theorem exists_convergent_subseq_of_bounded (hst : t < s)
    (u : ℕ → PeriodicSobolev d s) {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : PeriodicSobolev d t) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun n => PeriodicSobolev.inclusionCLM hst.le (u (φ n))) atTop (nhds v) := by
  have hS : Bornology.IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM n
  have hcomp : IsCompact (closure (PeriodicSobolev.inclusionCLM hst.le '' range u)) :=
    isCompact_closure_image_bounded_inclusion hst hS
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩)
  exact ⟨v, φ, hφ, hv⟩

/-- For every `0 < s`, the embedding `toL2CLM hs.le : H^s(𝕋^d) →L[ℂ] L²(𝕋^d)` is a compact
operator. -/
theorem isCompactOperator_toL2CLM (hs : 0 < s) :
    IsCompactOperator (PeriodicSobolev.toL2CLM (d := d) hs.le) :=
  (isCompactOperator_inclusionCLM hs).clm_comp
    (PeriodicSobolev.toL2Equiv d).toContinuousLinearEquiv.toContinuousLinearMap

/-- Every bounded sequence in `H^s(𝕋^d)` (`0 < s`) has a subsequence converging strongly in
`L²(UnitAddTorus (Fin d))`. -/
theorem exists_convergent_subseq_L2_of_bounded (hs : 0 < s)
    (u : ℕ → PeriodicSobolev d s) {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : TorusL2 d) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun n => PeriodicSobolev.toL2CLM hs.le (u (φ n))) atTop (nhds v) := by
  obtain ⟨w, φ, hφ, hw⟩ := exists_convergent_subseq_of_bounded hs u hM
  refine ⟨PeriodicSobolev.toL2Equiv d w, φ, hφ, ?_⟩
  exact ((PeriodicSobolev.toL2Equiv d).continuous.tendsto w).comp hw

end

end TruthMines.Core.Analysis.FluidKinetic
