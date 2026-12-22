module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Balanced finite-dimensional trace-norm factorization

The Fourier algebra proof uses a rank-one expansion of a finite block
with balanced factor norms, and the optimal lower bound against any
other rank-one expansion. Construct the polar contraction on the
Mathlib orthonormal eigenbasis of the Gram operator; no invertibility
of the block is assumed.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Module
open scoped InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.FiniteFourierTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

private abbrev D (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Fin (finrank ℂ E)

private def singularBasis (A : E →L[ℂ] E) : OrthonormalBasis (D E) ℂ E :=
  A.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

private def σ (A : E →L[ℂ] E) (i : D E) : ℝ := A.toLinearMap.singularValues i

omit [CompleteSpace E] in
private theorem σ_nonneg (A : E →L[ℂ] E) (i : D E) : 0 ≤ σ A i :=
  A.toLinearMap.singularValues_nonneg i

private theorem gram_singularBasis (A : E →L[ℂ] E) (i : D E) :
    A.adjoint (A (singularBasis A i)) = ((σ A i ^ 2 : ℝ) : ℂ) • singularBasis A i := by
  let T := A.toLinearMap
  calc
    A.adjoint (A (singularBasis A i)) = (T.adjoint ∘ₗ T) (singularBasis A i) := by
      change A.adjoint (A (singularBasis A i)) =
        T.adjoint.toContinuousLinearMap (A (singularBasis A i))
      rw [LinearMap.adjoint_toContinuousLinearMap]
      rfl
    _ = (T.isSymmetric_adjoint_comp_self.eigenvalues rfl i : ℂ) • singularBasis A i :=
      T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
    _ = _ := by rw [← T.sq_singularValues_fin rfl]; rfl

private theorem norm_A_singularBasis (A : E →L[ℂ] E) (i : D E) :
    ‖A (singularBasis A i)‖ = σ A i := by
  let w := singularBasis A i
  have hw : ‖w‖ = 1 := (singularBasis A).orthonormal.norm_eq_one i
  have he : ⟪A w, A w⟫_ℂ = ((σ A i ^ 2 : ℝ) : ℂ) := by
    rw [← A.adjoint_inner_right]
    change ⟪singularBasis A i, A.adjoint (A (singularBasis A i))⟫_ℂ = _
    rw [gram_singularBasis, inner_smul_right]
    change ((σ A i ^ 2 : ℝ) : ℂ) * ⟪w,w⟫_ℂ = _
    simp [inner_self_eq_norm_sq_to_K, hw]
  have heR := congrArg Complex.re he
  have hl : (⟪A w, A w⟫_ℂ).re = ‖A w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (A w)).symm
  rw [hl, Complex.ofReal_re] at heR
  have hn := norm_nonneg (A w)
  have hσ := σ_nonneg A i
  change ‖A w‖ = σ A i
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hn, abs_of_nonneg hσ] using congrArg Real.sqrt heR

private def x (A : E →L[ℂ] E) (i : D E) : E :=
  ((Real.sqrt (σ A i) : ℝ) : ℂ) • singularBasis A i

private def y (A : E →L[ℂ] E) (i : D E) : E :=
  (((Real.sqrt (σ A i) : ℝ) : ℂ)⁻¹) • A (singularBasis A i)

omit [CompleteSpace E] in
private theorem x_norm (A : E →L[ℂ] E) (i : D E) :
    ‖x A i‖ = Real.sqrt (σ A i) := by
  rw [x, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    (singularBasis A).orthonormal.norm_eq_one, mul_one]

private theorem y_norm (A : E →L[ℂ] E) (i : D E) :
    ‖y A i‖ = Real.sqrt (σ A i) := by
  rw [y, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_A_singularBasis]
  by_cases h : Real.sqrt (σ A i) = 0
  · simp [h]
  · let k := Real.sqrt (σ A i)
    change k⁻¹ * σ A i = k
    calc
      k⁻¹ * σ A i = k⁻¹ * (k * k) := by rw [← pow_two, Real.sq_sqrt (σ_nonneg A i)]
      _ = k := by rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

private theorem rankOne_xy (A : E →L[ℂ] E) (i : D E) :
    rankOne ℂ (y A i) (x A i) = rankOne ℂ (A (singularBasis A i)) (singularBasis A i) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [rankOne_apply, rankOne_apply, x, y, inner_smul_left, smul_smul, Complex.conj_ofReal]
  by_cases he : Real.sqrt (σ A i) = 0
  · have hσ : σ A i = 0 := by rw [← Real.sq_sqrt (σ_nonneg A i), he]; norm_num
    have hv : A (singularBasis A i) = 0 :=
      norm_eq_zero.mp ((norm_A_singularBasis A i).trans hσ)
    simp [hv]
  · have he' : ((Real.sqrt (σ A i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast he
    rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ he', one_mul]

/-- Rank-one expansion with equal squared norms given by the singular values. -/
theorem exists_balancedTraceDecomposition (A : E →L[ℂ] E) :
    ∃ (u v : Fin (finrank ℂ E) → E), (∑ i, rankOne ℂ (v i) (u i)) = A ∧
      (∀ i, ‖u i‖ ^ 2 = A.toLinearMap.singularValues i) ∧
      (∀ i, ‖v i‖ ^ 2 = A.toLinearMap.singularValues i) := by
  refine ⟨x A, y A, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro w
    simp only [rankOne_xy, sum_apply, rankOne_apply,
      ← map_smul, ← map_sum, (singularBasis A).sum_repr']
  · intro i
    change ‖x A i‖ ^ 2 = σ A i
    rw [x_norm, Real.sq_sqrt (σ_nonneg A i)]
  · intro i
    change ‖y A i‖ ^ 2 = σ A i
    rw [y_norm, Real.sq_sqrt (σ_nonneg A i)]

private def outUnit (A : E →L[ℂ] E) (i : D E) : E :=
  ((σ A i : ℝ) : ℂ)⁻¹ • A (singularBasis A i)

private theorem outUnit_norm_le (A : E →L[ℂ] E) (i : D E) : ‖outUnit A i‖ ≤ 1 := by
  rw [outUnit, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (σ_nonneg A i), norm_A_singularBasis]
  by_cases hz : σ A i = 0
  · simp [hz]
  · rw [inv_mul_cancel₀ hz]

private theorem outUnit_inner_ne (A : E →L[ℂ] E) {i j : D E} (hij : i ≠ j) :
    ⟪outUnit A i, outUnit A j⟫_ℂ = 0 := by
  rw [outUnit, outUnit, inner_smul_left, inner_smul_right, ← A.adjoint_inner_right,
    gram_singularBasis, inner_smul_right]
  simp [(singularBasis A).orthonormal.inner_eq_zero hij]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
private theorem normSq_sum_orthogonal {ι : Type*} [Fintype ι] (z : ι → E)
    (h : ∀ i j, i ≠ j → ⟪z i, z j⟫_ℂ = 0) :
    ‖∑ i, z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  classical
  have hs : ⟪∑ i, z i, ∑ i, z i⟫_ℂ = ∑ i, ⟪z i,z i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact h i j (Ne.symm hji)
    · simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hs]
  change Complex.re (∑ i, ⟪z i,z i⟫_ℂ) = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (z i)).symm)

private def polarPart (A : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ i, rankOne ℂ (outUnit A i) (singularBasis A i)

omit [CompleteSpace E] in
private theorem polarPart_on_basis (A : E →L[ℂ] E) (i : D E) :
    polarPart A (singularBasis A i) = outUnit A i := by
  classical
  simp only [polarPart, sum_apply, rankOne_apply]
  rw [Finset.sum_eq_single i]
  · simp [inner_self_eq_norm_sq_to_K, (singularBasis A).orthonormal.norm_eq_one i]
  · intro j _ hji
    rw [(singularBasis A).orthonormal.inner_eq_zero hji, zero_smul]
  · simp

private theorem polarPart_norm_le (A : E →L[ℂ] E) : ‖polarPart A‖ ≤ 1 := by
  apply (polarPart A).opNorm_le_bound (by norm_num)
  intro w
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [polarPart, sum_apply, rankOne_apply]
  rw [normSq_sum_orthogonal]
  · rw [← (singularBasis A).sum_sq_norm_inner_right w]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_smul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (outUnit_norm_le A i) 2)
  · intro i j hij
    rw [inner_smul_left, inner_smul_right, outUnit_inner_ne A hij, mul_zero, mul_zero]

/-- The trace norm in finite dimension, using the actual Mathlib singular values. -/
def finiteTraceNorm (A : E →L[ℂ] E) : ℝ :=
  ∑ i : Fin (finrank ℂ E), A.toLinearMap.singularValues i

omit [CompleteSpace E] in
theorem finiteTraceNorm_nonneg (A : E →L[ℂ] E) : 0 ≤ finiteTraceNorm A :=
  Finset.sum_nonneg (fun i _ => A.toLinearMap.singularValues_nonneg i)

private theorem polarPart_trace (A : E →L[ℂ] E) :
    ((polarPart A).adjoint.comp A).trace ℂ E = (finiteTraceNorm A : ℂ) := by
  rw [LinearMap.trace_eq_sum_inner _ (singularBasis A), finiteTraceNorm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change ⟪singularBasis A i, (polarPart A).adjoint (A (singularBasis A i))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, polarPart_on_basis, outUnit, inner_smul_left,
    inner_self_eq_norm_sq_to_K, norm_A_singularBasis]
  change star ((σ A i : ℂ)⁻¹) * ((σ A i : ℝ) : ℂ) ^ 2 = (σ A i : ℂ)
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  by_cases hz : σ A i = 0
  · simp [hz]
  · have hc : (σ A i : ℂ) ≠ 0 := by exact_mod_cast hz
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Trace-norm optimality among arbitrary finite rank-one expansions. -/
theorem finiteTraceNorm_le_sum_norm_products {ι : Type*} [Fintype ι] (A : E →L[ℂ] E)
    (u v : ι → E) (hA : (∑ i, rankOne ℂ (v i) (u i)) = A) :
    finiteTraceNorm A ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
  let P := (polarPart A).adjoint
  have hP : ‖P‖ ≤ 1 :=
    ((ContinuousLinearMap.adjoint : (E →L[ℂ] E) ≃ₗᵢ⋆[ℂ] (E →L[ℂ] E)).norm_map
      (polarPart A)).trans_le (polarPart_norm_le A)
  have hc : P.comp A = ∑ i, rankOne ℂ (P (v i)) (u i) := by
    apply ContinuousLinearMap.ext
    intro w
    change P (A w) = _
    rw [← hA]
    simp only [sum_apply, rankOne_apply, map_sum, map_smul]
  have hTr := polarPart_trace A
  change (P.comp A).trace ℂ E = _ at hTr
  have hsum : (finiteTraceNorm A : ℂ) = ∑ i, ⟪u i, P (v i)⟫_ℂ := by
    rw [← hTr, hc, ContinuousLinearMap.toLinearMap_sum, map_sum]
    simp only [trace_rankOne]
  have hr : finiteTraceNorm A = ∑ i, (⟪u i, P (v i)⟫_ℂ).re := by
    simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hsum
  rw [hr]
  refine Finset.sum_le_sum (fun i _ => ?_)
  calc
    (⟪u i, P (v i)⟫_ℂ).re ≤ ‖u i‖ * ‖P (v i)‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖u i‖ * ‖v i‖ := mul_le_mul_of_nonneg_left
      ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)) (norm_nonneg _)

theorem norm_trace_le_finiteTraceNorm (A : E →L[ℂ] E) :
    ‖LinearMap.trace ℂ E A.toLinearMap‖ ≤ finiteTraceNorm A := by
  obtain ⟨u,v,hA,hu,hv⟩ := exists_balancedTraceDecomposition A
  have hall (i) : ‖u i‖ * ‖v i‖ = A.toLinearMap.singularValues i := by
    have hm : ‖u i‖ = ‖v i‖ := by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
        using congrArg Real.sqrt ((hu i).trans (hv i).symm)
    rw [hm, ← pow_two, hv]
  calc
    _ = ‖∑ i, ⟪u i, v i⟫_ℂ‖ := by
      rw [← hA, ContinuousLinearMap.toLinearMap_sum, map_sum]
      simp only [trace_rankOne]
    _ ≤ ∑ i, ‖⟪u i, v i⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (norm_inner_le_norm (u i) (v i)).trans_eq (hall i))

theorem finiteTraceNorm_smul_one (z : ℂ) :
    finiteTraceNorm (z • (1 : E →L[ℂ] E)) = (finrank ℂ E : ℝ) * ‖z‖ := by
  let b := stdOrthonormalBasis ℂ E
  let A : E →L[ℂ] E := z • 1
  have he : (∑ i, rankOne ℂ (z • b i) (b i)) = A := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [sum_apply, rankOne_apply, A, smul_apply]
    simp_rw [← smul_comm z]
    rw [← Finset.smul_sum]
    change z • (∑ i, ⟪b i, x⟫_ℂ • b i) = z • x
    congr 1
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  refine le_antisymm ?_ ?_
  · exact (finiteTraceNorm_le_sum_norm_products A (fun i => b i) (fun i => z • b i) he).trans_eq (by
      simp [norm_smul, b.orthonormal.norm_eq_one])
  · calc
      _ = ‖LinearMap.trace ℂ E (z • (1 : Module.End ℂ E))‖ := by
        rw [map_smul, LinearMap.trace_one, norm_smul, Complex.norm_natCast, mul_comm]
      _ ≤ finiteTraceNorm A := norm_trace_le_finiteTraceNorm A

/-- A right singular basis and normalized test directions. Zero singular
values use the zero test vector, so no inverse of a singular block is needed. -/
theorem finiteSingularDirections (A : E →L[ℂ] E) {n : ℕ} (hn : finrank ℂ E = n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ E, ∃ u : Fin n → E,
      (∀ j, ‖u j‖ ≤ 1) ∧
      ∀ j, ⟪u j, A (b j)⟫_ℂ = (A.toLinearMap.singularValues j : ℂ) := by
  let e := finCongr hn.symm
  let b := (singularBasis A).reindex e.symm
  have hr (j : Fin n) : ‖A (b j)‖ = A.toLinearMap.singularValues j := by
    have hj : (e j).val = j.val := rfl
    simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, σ, hj]
      using norm_A_singularBasis A (e j)
  let u (j : Fin n) := if ‖A (b j)‖ = 0 then (0 : E) else ((‖A (b j)‖⁻¹ : ℝ) : ℂ) • A (b j)
  refine ⟨b,u,?_,?_⟩
  · intro j
    by_cases hj : ‖A (b j)‖ = 0
    · simp [u,hj]
    · change ‖if ‖A (b j)‖ = 0 then (0 : E) else ((‖A (b j)‖⁻¹ : ℝ) : ℂ) • A (b j)‖ ≤ 1
      rw [ite_eq_right hj, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hj]
  · intro j
    rw [← hr j]
    by_cases hj : ‖A (b j)‖ = 0
    · simp [u,hj]
    · change ⟪(if ‖A (b j)‖ = 0 then (0 : E) else ((‖A (b j)‖⁻¹ : ℝ) : ℂ) • A (b j)), A (b j)⟫_ℂ = _
      rw [ite_eq_right hj, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      push_cast
      have hcomplex : (‖A (b j)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      field_simp [hcomplex]
      rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.FiniteFourierTrace
