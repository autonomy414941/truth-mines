import TruthMines.SelfSimilarVacuumTwist.ThirdOrderEvaluation
import TruthMines.SelfSimilarVacuumTwist.PolarAdjointIBP

/-!
# Quantitative Finite-`ε` Bi-Cone Non-Existence for 4D Self-Similar Einstein Vacuum Spacetimes

This module completes the non-perturbative proof of `BiConeFeffermanGrahamFiniteEpsObstruction`
(`biConeFeffermanGrahamFiniteEpsObstruction`) and its one-parameter bi-cone rigidity corollary
(`no_oneParam_biCone_selfSimilarVacuum_family`) by combining:

1. Exact domain-intrinsic matrix-inverse differentiation on `SelfSimilarDoubleCone` and the
   exact finite-dimensional algebraic Neumann identity decomposing the full 4D Ricci tensor
   `ricciTensorWithin SelfSimilarDoubleCone (fun y => minkowskiMetric + K y) x` into
   `linearizedRicciWithin` + `quadraticRicciBilinWithin` + `cubicRicciWithin` +
   `quarticRicciRemWithin` at every point `x ∈ SelfSimilarDoubleCone` with `|K x μ ν| ≤ 1 / 16`;
2. Multilinearity and explicit rational `C⁰(UnitRadiusDoubleConeSlice)` bounds for the quadratic,
   cubic, and quartic Ricci curvature operators together with the compositional `C²(W₁)` bound
   `BoundedC2WithinOnUnitSlice fgAxialQuadrupoleWave 1200`;
3. Linearity and explicit `C⁰(W₁)` sup-norm bounds for `axialLambdaIBP` and `polarAdjointMIBP`,
   together with both full 4D Cartesian multivariable integration-by-parts identities
   (`axialLambdaIBP_linearizedRicciWithin_eq_zero` and `polarAdjointMIBP_linearizedRicciWithin_eq`)
   and the exact third-order rational evaluation `16 / 33`
   (`nonPerturbativeAdjointFunctional_thirdOrder_fg_eq`).
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Domain-Intrinsic `partialDerivWithin` Calculus and Matrix-Inverse Differentiation -/

private theorem partialDerivWithin_cone_of_hasFDerivWithinAt
    {f : Spacetime4 → ℝ} {f' : Spacetime4 →L[ℝ] ℝ} {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone)
    (hf : HasFDerivWithinAt f f' SelfSimilarDoubleCone x) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone f α x = f' (Pi.single α 1) := by
  rw [partialDerivWithin, hf.fderivWithin (uniqueDiffOn_selfSimilarDoubleCone x hx)]

private theorem partialDerivWithin_cone_congr_nhdsWithin
    {f g : Spacetime4 → ℝ} {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    (heq : f =ᶠ[𝓝[SelfSimilarDoubleCone] x] g) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone f α x =
      partialDerivWithin SelfSimilarDoubleCone g α x := by
  rw [partialDerivWithin, partialDerivWithin,
    heq.fderivWithin_eq (heq.self_of_nhdsWithin hx)]

private theorem partialDerivWithin_cone_add
    {f g : Spacetime4 → ℝ} {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    (hf : DifferentiableWithinAt ℝ f SelfSimilarDoubleCone x)
    (hg : DifferentiableWithinAt ℝ g SelfSimilarDoubleCone x) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone (fun y => f y + g y) α x =
      partialDerivWithin SelfSimilarDoubleCone f α x +
        partialDerivWithin SelfSimilarDoubleCone g α x := by
  change partialDerivWithin SelfSimilarDoubleCone (f + g) α x = _
  rw [partialDerivWithin_cone_of_hasFDerivWithinAt hx
    (hf.hasFDerivWithinAt.add hg.hasFDerivWithinAt)]
  rfl

private theorem partialDerivWithin_cone_sub
    {f g : Spacetime4 → ℝ} {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    (hf : DifferentiableWithinAt ℝ f SelfSimilarDoubleCone x)
    (hg : DifferentiableWithinAt ℝ g SelfSimilarDoubleCone x) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone (fun y => f y - g y) α x =
      partialDerivWithin SelfSimilarDoubleCone f α x -
        partialDerivWithin SelfSimilarDoubleCone g α x := by
  change partialDerivWithin SelfSimilarDoubleCone (f - g) α x = _
  rw [partialDerivWithin_cone_of_hasFDerivWithinAt hx
    (hf.hasFDerivWithinAt.sub hg.hasFDerivWithinAt)]
  rfl

private theorem partialDerivWithin_cone_const_mul
    (c : ℝ) {f : Spacetime4 → ℝ} {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    (hf : DifferentiableWithinAt ℝ f SelfSimilarDoubleCone x) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone (fun y => c * f y) α x =
      c * partialDerivWithin SelfSimilarDoubleCone f α x := by
  rw [partialDerivWithin_cone_of_hasFDerivWithinAt hx (hf.hasFDerivWithinAt.const_mul c)]
  rfl

private theorem partialDerivWithin_cone_mul
    {f g : Spacetime4 → ℝ} {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    (hf : DifferentiableWithinAt ℝ f SelfSimilarDoubleCone x)
    (hg : DifferentiableWithinAt ℝ g SelfSimilarDoubleCone x) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone (fun y => f y * g y) α x =
      partialDerivWithin SelfSimilarDoubleCone f α x * g x +
        f x * partialDerivWithin SelfSimilarDoubleCone g α x := by
  change partialDerivWithin SelfSimilarDoubleCone (f * g) α x = _
  rw [partialDerivWithin_cone_of_hasFDerivWithinAt hx
    (hf.hasFDerivWithinAt.mul hg.hasFDerivWithinAt)]
  simp [partialDerivWithin, mul_comm]
  ring

private theorem differentiableWithinAt_fin4_sum
    {F : Fin 4 → Spacetime4 → ℝ} {x : Spacetime4}
    (hF : ∀ i : Fin 4, DifferentiableWithinAt ℝ (F i) SelfSimilarDoubleCone x) :
    DifferentiableWithinAt ℝ (fun y => ∑ i : Fin 4, F i y) SelfSimilarDoubleCone x := by
  have heq : (fun y => ∑ i : Fin 4, F i y) =
      fun y => ((F 0 y + F 1 y) + F 2 y) + F 3 y := by
    funext y; rw [Fin.sum_univ_four]
  rw [heq]
  exact (((hF 0).fun_add (hF 1)).fun_add (hF 2)).fun_add (hF 3)

private theorem partialDerivWithin_cone_fin4_sum
    {F : Fin 4 → Spacetime4 → ℝ} {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    (hF : ∀ i : Fin 4, DifferentiableWithinAt ℝ (F i) SelfSimilarDoubleCone x) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone (fun y => ∑ i : Fin 4, F i y) α x =
      ∑ i : Fin 4, partialDerivWithin SelfSimilarDoubleCone (F i) α x := by
  have heq : (fun y => ∑ i : Fin 4, F i y) =
      fun y => ((F 0 y + F 1 y) + F 2 y) + F 3 y := by
    funext y; rw [Fin.sum_univ_four]
  rw [heq,
    partialDerivWithin_cone_add hx (((hF 0).fun_add (hF 1)).fun_add (hF 2)) (hF 3) α,
    partialDerivWithin_cone_add hx ((hF 0).fun_add (hF 1)) (hF 2) α,
    partialDerivWithin_cone_add hx (hF 0) (hF 1) α,
    Fin.sum_univ_four]

private theorem differentiableWithinAt_det4
    {M : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hM : ∀ μ ν : Fin 4, DifferentiableWithinAt ℝ (fun y => M y μ ν) SelfSimilarDoubleCone x) :
    DifferentiableWithinAt ℝ (fun y => (M y).det) SelfSimilarDoubleCone x := by
  have hsub : ∀ (A : Fin 3 → Fin 3 → Spacetime4 → ℝ),
      (∀ i j : Fin 3, DifferentiableWithinAt ℝ (A i j) SelfSimilarDoubleCone x) →
      DifferentiableWithinAt ℝ (fun y => (Matrix.of fun i j => A i j y).det)
        SelfSimilarDoubleCone x := by
    intro A hA
    have h3 : (fun y => (Matrix.of fun i j => A i j y).det) =
        fun y =>
          A 0 0 y * A 1 1 y * A 2 2 y + A 0 1 y * A 1 2 y * A 2 0 y +
            A 0 2 y * A 1 0 y * A 2 1 y -
          (A 0 2 y * A 1 1 y * A 2 0 y + A 0 0 y * A 1 2 y * A 2 1 y +
            A 0 1 y * A 1 0 y * A 2 2 y) := by
      funext y
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply]
      ring
    rw [h3]
    exact (((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).add
      (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add
      (((hA 0 2).mul (hA 1 0)).mul (hA 2 1))).sub
      (((((hA 0 2).mul (hA 1 1)).mul (hA 2 0)).add
        (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).add
        (((hA 0 1).mul (hA 1 0)).mul (hA 2 2)))
  have h4 : (fun y => (M y).det) =
      fun y => ∑ j : Fin 4,
        (-1 : ℝ) ^ (j : ℕ) * M y 0 j *
          (Matrix.of fun p q : Fin 3 => M y p.succ (j.succAbove q)).det := by
    funext y
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [h4]
  refine differentiableWithinAt_fin4_sum fun j => ?_
  exact ((differentiableWithinAt_const _).mul (hM 0 j)).mul
    (hsub _ fun p q => hM p.succ (j.succAbove q))

private theorem differentiableWithinAt_adjugate4
    {M : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hM : ∀ μ ν : Fin 4, DifferentiableWithinAt ℝ (fun y => M y μ ν) SelfSimilarDoubleCone x)
    (γ δ : Fin 4) :
    DifferentiableWithinAt ℝ (fun y => (M y).adjugate γ δ) SelfSimilarDoubleCone x := by
  have heq : (fun y => (M y).adjugate γ δ) =
      fun y => (-1 : ℝ) ^ ((δ : ℕ) + (γ : ℕ)) *
        ((M y).submatrix δ.succAbove γ.succAbove).det := by
    funext y
    exact Matrix.adjugate_fin_succ_eq_det_submatrix (M y) γ δ
  rw [heq]
  refine (differentiableWithinAt_const _).mul ?_
  have h3 : (fun y => ((M y).submatrix δ.succAbove γ.succAbove).det) =
      fun y =>
        let A (i j : Fin 3) := M y (δ.succAbove i) (γ.succAbove j)
        A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 -
          (A 0 2 * A 1 1 * A 2 0 + A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2) := by
    funext y
    rw [Matrix.det_fin_three]
    dsimp [Matrix.submatrix_apply]
    ring
  rw [h3]
  have hA : ∀ i j : Fin 3,
      DifferentiableWithinAt ℝ (fun y => M y (δ.succAbove i) (γ.succAbove j))
        SelfSimilarDoubleCone x := fun i j => hM _ _
  exact (((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).add
    (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add
    (((hA 0 2).mul (hA 1 0)).mul (hA 2 1))).sub
    (((((hA 0 2).mul (hA 1 1)).mul (hA 2 0)).add
      (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).add
      (((hA 0 1).mul (hA 1 0)).mul (hA 2 2)))

private theorem eventually_abs_le_one_eighth_of_le_one_sixteenth
    {K : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hK_cont : ∀ μ ν : Fin 4, ContinuousOn (fun y => K y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone)
    (hKx : ∀ μ ν : Fin 4, |K x μ ν| ≤ (1 / 16 : ℝ)) :
    ∀ᶠ y in 𝓝[SelfSimilarDoubleCone] x, ∀ μ ν : Fin 4, |K y μ ν| ≤ (1 / 8 : ℝ) := by
  have hsingle : ∀ μ ν : Fin 4,
      ∀ᶠ y in 𝓝[SelfSimilarDoubleCone] x, |K y μ ν| ≤ (1 / 8 : ℝ) := by
    intro μ ν
    have hcont : ContinuousWithinAt (fun y => |K y μ ν|) SelfSimilarDoubleCone x :=
      continuous_abs.continuousAt.comp_continuousWithinAt ((hK_cont μ ν).continuousWithinAt hx)
    have hlt : |K x μ ν| < (1 / 8 : ℝ) := by linarith [hKx μ ν]
    filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with y hy
    exact le_of_lt hy
  rw [eventually_all]; intro μ
  rw [eventually_all]; intro ν
  exact hsingle μ ν

theorem differentiableWithinAt_minkowski_add_inv_entry
    {K : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hKC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => K y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone)
    (hKx : ∀ μ ν : Fin 4, |K x μ ν| ≤ (1 / 16 : ℝ)) (γ δ : Fin 4) :
    DifferentiableWithinAt ℝ (fun y => (minkowskiMetric + K y)⁻¹ γ δ)
      SelfSimilarDoubleCone x := by
  let G : Spacetime4 → MetricTensor4 := fun y => minkowskiMetric + K y
  have hG_diff : ∀ μ ν : Fin 4,
      DifferentiableWithinAt ℝ (fun y => G y μ ν) SelfSimilarDoubleCone x := fun μ ν =>
    (differentiableWithinAt_const _).fun_add
      ((hKC2 μ ν x hx).differentiableWithinAt (by norm_num))
  have hGx_bound : ∀ μ ν : Fin 4, |G x μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ) := by
    intro μ ν
    have hsub : G x μ ν - minkowskiMetric μ ν = K x μ ν := by
      simp [G, Matrix.add_apply]
    rw [hsub]; linarith [hKx μ ν]
  have hdet_ne : (G x).det ≠ 0 := by
    linarith [det_le_neg_of_maxDiff_le_one_eighth (G x) hGx_bound]
  have hdet_diff : DifferentiableWithinAt ℝ (fun y => (G y).det) SelfSimilarDoubleCone x :=
    differentiableWithinAt_det4 hG_diff
  have hdet_inv_diff :
      DifferentiableWithinAt ℝ (fun y => ((G y).det)⁻¹) SelfSimilarDoubleCone x :=
    ((hasFDerivAt_inv hdet_ne).comp_hasFDerivWithinAt x
      hdet_diff.hasFDerivWithinAt).differentiableWithinAt
  have hadj_diff := differentiableWithinAt_adjugate4 hG_diff γ δ
  have hprod_diff := hdet_inv_diff.fun_mul hadj_diff
  have hev := eventually_abs_le_one_eighth_of_le_one_sixteenth
    (fun μ ν => (hKC2 μ ν).continuousOn) hx hKx
  have heq : (fun y => ((G y).det)⁻¹ * (G y).adjugate γ δ) =ᶠ[𝓝[SelfSimilarDoubleCone] x]
      fun y => (G y)⁻¹ γ δ := by
    filter_upwards [hev] with y _hy
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact hprod_diff.congr_of_eventuallyEq heq.symm
    (by dsimp [G]; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul])

theorem partialDerivWithin_cone_minkowski_add_inv
    {K : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hKC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => K y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone)
    (hKx : ∀ μ ν : Fin 4, |K x μ ν| ≤ (1 / 16 : ℝ)) (γ δ σ : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone
        (fun y => (minkowskiMetric + K y)⁻¹ γ δ) σ x =
      -∑ μ : Fin 4, ∑ ν : Fin 4,
        (minkowskiMetric + K x)⁻¹ γ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ ν) σ x *
          (minkowskiMetric + K x)⁻¹ ν δ := by
  let G : Spacetime4 → MetricTensor4 := fun y => minkowskiMetric + K y
  have hK_diff : ∀ μ ν : Fin 4,
      DifferentiableWithinAt ℝ (fun y => K y μ ν) SelfSimilarDoubleCone x := fun μ ν =>
    (hKC2 μ ν x hx).differentiableWithinAt (by norm_num)
  have hG_diff : ∀ μ ν : Fin 4,
      DifferentiableWithinAt ℝ (fun y => G y μ ν) SelfSimilarDoubleCone x := fun μ ν =>
    (differentiableWithinAt_const _).fun_add (hK_diff μ ν)
  have hinv_diff : ∀ μ ν : Fin 4,
      DifferentiableWithinAt ℝ (fun y => (G y)⁻¹ μ ν) SelfSimilarDoubleCone x := fun μ ν =>
    differentiableWithinAt_minkowski_add_inv_entry hKC2 hx hKx μ ν
  have hev := eventually_abs_le_one_eighth_of_le_one_sixteenth
    (fun μ ν => (hKC2 μ ν).continuousOn) hx hKx
  have hGx_bound : ∀ μ ν : Fin 4, |G x μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ) := by
    intro μ ν
    have : G x μ ν - minkowskiMetric μ ν = K x μ ν := by simp [G]
    rw [this]; linarith [hKx μ ν]
  have hGx_unit : IsUnit (G x).det :=
    isUnit_iff_ne_zero.mpr (by linarith [det_le_neg_of_maxDiff_le_one_eighth (G x) hGx_bound])
  have hleft_inv : (G x)⁻¹ * G x = 1 := Matrix.nonsing_inv_mul (G x) hGx_unit
  have hrow_zero : ∀ ρ : Fin 4,
      ∑ ν : Fin 4,
        (partialDerivWithin SelfSimilarDoubleCone (fun y => K y ρ ν) σ x * (G x)⁻¹ ν δ +
          G x ρ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ ν δ) σ x) = 0 := by
    intro ρ
    have hmul_ev : (fun y => ∑ ν : Fin 4, G y ρ ν * (G y)⁻¹ ν δ) =ᶠ[𝓝[SelfSimilarDoubleCone] x]
        fun _ => (1 : MetricTensor4) ρ δ := by
      filter_upwards [hev] with y hy
      have hy_bound : ∀ μ ν : Fin 4, |G y μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ) := by
        intro μ ν
        have : G y μ ν - minkowskiMetric μ ν = K y μ ν := by simp [G]
        rw [this]; exact hy μ ν
      have hy_unit : IsUnit (G y).det :=
        isUnit_iff_ne_zero.mpr (by linarith [det_le_neg_of_maxDiff_le_one_eighth (G y) hy_bound])
      have hmul : (G y * (G y)⁻¹) ρ δ = (1 : MetricTensor4) ρ δ := by
        rw [Matrix.mul_nonsing_inv (G y) hy_unit]
      simpa [Matrix.mul_apply] using hmul
    have hd_zero :
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => ∑ ν : Fin 4, G y ρ ν * (G y)⁻¹ ν δ) σ x = 0 := by
      rw [partialDerivWithin_cone_congr_nhdsWithin hx hmul_ev σ, partialDerivWithin_const]
    rw [partialDerivWithin_cone_fin4_sum hx
      (fun ν => (hG_diff ρ ν).fun_mul (hinv_diff ν δ)) σ] at hd_zero
    have hterm : ∀ ν : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (fun y => G y ρ ν * (G y)⁻¹ ν δ) σ x =
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y ρ ν) σ x * (G x)⁻¹ ν δ +
            G x ρ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ ν δ) σ x := by
      intro ν
      rw [partialDerivWithin_cone_mul hx (hG_diff ρ ν) (hinv_diff ν δ) σ]
      have hGK : partialDerivWithin SelfSimilarDoubleCone (fun y => G y ρ ν) σ x =
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y ρ ν) σ x := by
        change partialDerivWithin SelfSimilarDoubleCone
          (fun y => minkowskiMetric ρ ν + K y ρ ν) σ x = _
        rw [partialDerivWithin_cone_add hx (differentiableWithinAt_const _) (hK_diff ρ ν) σ,
          partialDerivWithin_const, zero_add]
      rw [hGK]
    simpa only [hterm] using hd_zero
  have hcomb :
      ∑ ρ : Fin 4, (G x)⁻¹ γ ρ *
        (∑ ν : Fin 4,
          (partialDerivWithin SelfSimilarDoubleCone (fun y => K y ρ ν) σ x * (G x)⁻¹ ν δ +
            G x ρ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ ν δ) σ x)) = 0 := by
    simp only [hrow_zero, mul_zero, Finset.sum_const_zero]
  have hexpand :
      ∑ ρ : Fin 4, (G x)⁻¹ γ ρ *
        (∑ ν : Fin 4,
          (partialDerivWithin SelfSimilarDoubleCone (fun y => K y ρ ν) σ x * (G x)⁻¹ ν δ +
            G x ρ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ ν δ) σ x)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (G x)⁻¹ γ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ ν) σ x *
          (G x)⁻¹ ν δ) +
      partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ γ δ) σ x := by
    have hsplit :
        ∑ ρ : Fin 4, (G x)⁻¹ γ ρ *
          (∑ ν : Fin 4,
            (partialDerivWithin SelfSimilarDoubleCone (fun y => K y ρ ν) σ x * (G x)⁻¹ ν δ +
              G x ρ ν * partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ ν δ) σ x)) =
        (∑ ρ : Fin 4, ∑ ν : Fin 4,
          (G x)⁻¹ γ ρ *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K y ρ ν) σ x * (G x)⁻¹ ν δ) +
        ∑ ν : Fin 4, (∑ ρ : Fin 4, (G x)⁻¹ γ ρ * G x ρ ν) *
          partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ ν δ) σ x := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hsplit]
    have hid : ∀ ν : Fin 4,
        (∑ ρ : Fin 4, (G x)⁻¹ γ ρ * G x ρ ν) = (1 : MetricTensor4) γ ν := by
      intro ν
      have hentry := congr_fun (congr_fun hleft_inv γ) ν
      simpa [Matrix.mul_apply] using hentry
    have hsecond :
        (∑ ν : Fin 4, (∑ ρ : Fin 4, (G x)⁻¹ γ ρ * G x ρ ν) *
          partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ ν δ) σ x) =
        partialDerivWithin SelfSimilarDoubleCone (fun y => (G y)⁻¹ γ δ) σ x := by
      simp only [hid, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsecond]
  rw [hexpand] at hcomb
  linarith

/-! ## Part 2: Exact Quartic Ricci Remainder and Non-Perturbative 4D Ricci Decomposition -/

/-- Exact derivative-free quartic-and-higher remainder `Rem_{≥ 4}^U(K)` of the 4D Ricci curvature
tensor `Ric^U(η + K)` around Minkowski spacetime `η`. It contains no derivatives of `(η + K)⁻¹`
and satisfies `Ric^W(η + K) = D Ric^W_η(K) + Ric^(2),W(K, K) + Ric^(3),W(K) + Rem_{≥ 4}^W(K)`
identically wherever `|K(x)_{μν}| ≤ 1 / 16`. -/
noncomputable def quarticRicciRemWithin (U : Set Spacetime4)
    (K : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  let A : MetricTensor4 := (minkowskiMetric + K x)⁻¹
  let H : MetricTensor4 := K x
  let E0 : MetricTensor4 := minkowskiMetric
  let E1 : MetricTensor4 := -(minkowskiMetric * H * minkowskiMetric)
  let Ege2 : MetricTensor4 := A * H * minkowskiMetric * H * minkowskiMetric
  let Ege3 : MetricTensor4 := -(A * H * minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric)
  let D1Mat (σ : Fin 4) : MetricTensor4 :=
    Matrix.of fun μ ν => partialDerivWithin U (fun y => K y μ ν) σ x
  let RdA (σ : Fin 4) : MetricTensor4 :=
    -(E1 * D1Mat σ * E1 + (E0 + E1) * D1Mat σ * Ege2 + Ege2 * D1Mat σ * A)
  let G1 (γ a b : Fin 4) : ℝ :=
    ∑ δ : Fin 4, E0 γ δ * preChristoffelWithin U K x δ a b
  let g2 (γ a b : Fin 4) : ℝ :=
    ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin U K x δ a b
  let Gge2 (γ a b : Fin 4) : ℝ :=
    ∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin U K x δ a b
  let Chr (γ a b : Fin 4) : ℝ :=
    ∑ δ : Fin 4, A γ δ * preChristoffelWithin U K x δ a b
  Matrix.of fun α β =>
    ∑ γ : Fin 4,
      ((∑ δ : Fin 4,
          (Ege3 γ δ *
              (dPreChristoffelWithin U K x δ α β γ - dPreChristoffelWithin U K x δ α γ β) +
            RdA γ γ δ * preChristoffelWithin U K x δ α β -
            RdA β γ δ * preChristoffelWithin U K x δ α γ)) +
        ∑ ρ : Fin 4,
          ((g2 γ γ ρ * g2 ρ α β + (G1 γ γ ρ + g2 γ γ ρ) * Gge2 ρ α β +
              Gge2 γ γ ρ * Chr ρ α β) -
            (g2 γ β ρ * g2 ρ α γ + (G1 γ β ρ + g2 γ β ρ) * Gge2 ρ α γ +
              Gge2 γ β ρ * Chr ρ α γ)))

private theorem neumann_step_minkowski {A H : MetricTensor4}
    (hright : A * (minkowskiMetric + H) = 1) :
    A = minkowskiMetric - A * H * minkowskiMetric := by
  have h1 : A * (minkowskiMetric + H) * minkowskiMetric = (1 : MetricTensor4) * minkowskiMetric :=
    congrArg (· * minkowskiMetric) hright
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc A minkowskiMetric minkowskiMetric,
    minkowskiMetric_mul_self, Matrix.mul_one, Matrix.one_mul] at h1
  ext i j
  have hij := congr_fun (congr_fun h1 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
  linarith

private theorem neumann_decomp_two {A H : MetricTensor4}
    (hright : A * (minkowskiMetric + H) = 1) :
    A = minkowskiMetric + (-(minkowskiMetric * H * minkowskiMetric)) +
      (A * H * minkowskiMetric * H * minkowskiMetric) := by
  have hs := neumann_step_minkowski hright
  ext i j
  have hstep1 := congr_fun (congr_fun hs i) j
  have hstep2 : (A * H * minkowskiMetric) i j =
      ((minkowskiMetric - A * H * minkowskiMetric) * H * minkowskiMetric) i j := by
    rw [← hs]
  simp only [Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hstep1 hstep2 ⊢
  have hassoc : (A * H * minkowskiMetric * H * minkowskiMetric) i j =
      ((A * H * minkowskiMetric) * H * minkowskiMetric) i j := rfl
  linarith

private theorem neumann_decomp_three {A H : MetricTensor4}
    (hright : A * (minkowskiMetric + H) = 1) :
    A = minkowskiMetric + (-(minkowskiMetric * H * minkowskiMetric)) +
      (minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric) +
      (-(A * H * minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric)) := by
  have hs := neumann_step_minkowski hright
  have hd2 := neumann_decomp_two hright
  ext i j
  have h2 := congr_fun (congr_fun hd2 i) j
  have h3 : (A * H * minkowskiMetric * H * minkowskiMetric) i j =
      ((minkowskiMetric - A * H * minkowskiMetric) * H * minkowskiMetric *
        H * minkowskiMetric) i j := by
    rw [← hs]
  simp only [Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at h2 h3 ⊢
  linarith

theorem ricciTensorWithin_eq_taylor3_add_quarticRem
    {K : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hKC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => K y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone)
    (hKx : ∀ μ ν : Fin 4, |K x μ ν| ≤ (1 / 16 : ℝ)) :
    ricciTensorWithin SelfSimilarDoubleCone (fun y => minkowskiMetric + K y) x =
      linearizedRicciWithin SelfSimilarDoubleCone K x +
        quadraticRicciBilinWithin SelfSimilarDoubleCone K K x +
        cubicRicciWithin SelfSimilarDoubleCone K x +
        quarticRicciRemWithin SelfSimilarDoubleCone K x := by
  let g : Spacetime4 → MetricTensor4 := fun y => minkowskiMetric + K y
  let A : MetricTensor4 := (minkowskiMetric + K x)⁻¹
  let H : MetricTensor4 := K x
  have hGx_bound : ∀ μ ν : Fin 4, |g x μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ) := by
    intro μ ν
    have : g x μ ν - minkowskiMetric μ ν = K x μ ν := by simp [g]
    rw [this]; linarith [hKx μ ν]
  have hGx_unit : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (by linarith [det_le_neg_of_maxDiff_le_one_eighth (g x) hGx_bound])
  have hright : A * (minkowskiMetric + H) = 1 := Matrix.nonsing_inv_mul (g x) hGx_unit
  have hd2 := neumann_decomp_two hright
  have hd3 := neumann_decomp_three hright
  have hK1_diff : ∀ μ ν α : Fin 4,
      DifferentiableWithinAt ℝ
        (fun y => partialDerivWithin SelfSimilarDoubleCone (fun z => K z μ ν) α y)
        SelfSimilarDoubleCone x := fun μ ν α =>
    ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two (hKC2 μ ν) α) x hx).differentiableWithinAt
      (by norm_num)
  have hg_pd : ∀ μ ν α : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun z => g z μ ν) α y =
        partialDerivWithin SelfSimilarDoubleCone (fun z => K z μ ν) α y := by
    intro μ ν α y hy
    change partialDerivWithin SelfSimilarDoubleCone
      (fun z => minkowskiMetric μ ν + K z μ ν) α y = _
    rw [partialDerivWithin_cone_add hy (differentiableWithinAt_const _)
      ((hKC2 μ ν y hy).differentiableWithinAt (by norm_num)) α,
      partialDerivWithin_const, zero_add]
  have hchr_eq : ∀ γ a b : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      christoffelWithin SelfSimilarDoubleCone g y γ a b =
        ∑ δ : Fin 4, (g y)⁻¹ γ δ * preChristoffelWithin SelfSimilarDoubleCone K y δ a b := by
    intro γ a b y hy
    unfold christoffelWithin preChristoffelWithin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hg_pd δ b a y hy, hg_pd δ a b y hy, hg_pd a b δ y hy]
    ring
  have hpre_diff : ∀ δ a b : Fin 4,
      DifferentiableWithinAt ℝ
        (fun y => preChristoffelWithin SelfSimilarDoubleCone K y δ a b)
        SelfSimilarDoubleCone x := by
    intro δ a b
    unfold preChristoffelWithin
    exact (differentiableWithinAt_const _).fun_mul
      (((hK1_diff δ b a).fun_add (hK1_diff δ a b)).fun_sub (hK1_diff a b δ))
  have hpre_pd : ∀ δ a b σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => preChristoffelWithin SelfSimilarDoubleCone K y δ a b) σ x =
        dPreChristoffelWithin SelfSimilarDoubleCone K x δ a b σ := by
    intro δ a b σ
    unfold preChristoffelWithin dPreChristoffelWithin
    rw [partialDerivWithin_cone_const_mul (1 / 2 : ℝ) hx
      (((hK1_diff δ b a).fun_add (hK1_diff δ a b)).fun_sub (hK1_diff a b δ)) σ,
      partialDerivWithin_cone_sub hx ((hK1_diff δ b a).fun_add (hK1_diff δ a b)) (hK1_diff a b δ) σ,
      partialDerivWithin_cone_add hx (hK1_diff δ b a) (hK1_diff δ a b) σ]
  have hinv_diff : ∀ γ δ : Fin 4,
      DifferentiableWithinAt ℝ (fun y => (g y)⁻¹ γ δ) SelfSimilarDoubleCone x := fun γ δ =>
    differentiableWithinAt_minkowski_add_inv_entry hKC2 hx hKx γ δ
  have hchr_pd : ∀ γ a b σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a b) σ x =
        ∑ δ : Fin 4,
          (partialDerivWithin SelfSimilarDoubleCone (fun y => (g y)⁻¹ γ δ) σ x *
              preChristoffelWithin SelfSimilarDoubleCone K x δ a b +
            A γ δ * dPreChristoffelWithin SelfSimilarDoubleCone K x δ a b σ) := by
    intro γ a b σ
    have heq : Set.EqOn (fun y => christoffelWithin SelfSimilarDoubleCone g y γ a b)
        (fun y => ∑ δ : Fin 4,
          (g y)⁻¹ γ δ * preChristoffelWithin SelfSimilarDoubleCone K y δ a b)
        SelfSimilarDoubleCone :=
      fun y hy => hchr_eq γ a b y hy
    rw [partialDerivWithin, fderivWithin_congr heq (heq hx), ← partialDerivWithin,
      partialDerivWithin_cone_fin4_sum hx (fun δ => (hinv_diff γ δ).fun_mul (hpre_diff δ a b)) σ]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [partialDerivWithin_cone_mul hx (hinv_diff γ δ) (hpre_diff δ a b) σ, hpre_pd δ a b σ]
  have hlin_chr_eq : ∀ γ a b : Fin 4, ∀ y : Spacetime4,
      linearizedChristoffelWithin SelfSimilarDoubleCone K y γ a b =
        ∑ δ : Fin 4, minkowskiMetric γ δ *
          preChristoffelWithin SelfSimilarDoubleCone K y δ a b := by
    intro γ a b y
    unfold linearizedChristoffelWithin preChristoffelWithin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => by ring
  have hlin_chr_pd : ∀ γ a b σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K y γ a b) σ x =
        ∑ δ : Fin 4, minkowskiMetric γ δ *
          dPreChristoffelWithin SelfSimilarDoubleCone K x δ a b σ := by
    intro γ a b σ
    have hrew : (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone K y γ a b) =
        fun y => ∑ δ : Fin 4, minkowskiMetric γ δ *
          preChristoffelWithin SelfSimilarDoubleCone K y δ a b := by
      funext y; exact hlin_chr_eq γ a b y
    rw [hrew, partialDerivWithin_cone_fin4_sum hx
      (fun δ => (differentiableWithinAt_const _).fun_mul (hpre_diff δ a b)) σ]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [partialDerivWithin_cone_const_mul _ hx (hpre_diff δ a b) σ, hpre_pd δ a b σ]
  dsimp only [g] at hchr_eq hchr_pd
  ext α β
  simp only [ricciTensorWithin, riemannTensorWithin, linearizedRicciWithin,
    quadraticRicciBilinWithin, cubicRicciWithin, cubicRicciTrilinWithin, quarticRicciRemWithin,
    Matrix.add_apply, Matrix.of_apply]
  simp only [hchr_pd, hchr_eq _ _ _ x hx, hlin_chr_pd,
    partialDerivWithin_cone_minkowski_add_inv hKC2 hx hKx]
  have hA2 : ∀ i j : Fin 4,
      A i j = (minkowskiMetric + (-(minkowskiMetric * H * minkowskiMetric)) +
        (A * H * minkowskiMetric * H * minkowskiMetric)) i j :=
    fun i j => congr_fun (congr_fun hd2 i) j
  have hA3 : ∀ i j : Fin 4,
      A i j = (minkowskiMetric + (-(minkowskiMetric * H * minkowskiMetric)) +
        (minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric) +
        (-(A * H * minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric))) i j :=
    fun i j => congr_fun (congr_fun hd3 i) j
  have hmink_left : ∀ (M : MetricTensor4) (i j : Fin 4),
      (minkowskiMetric * M) i j = minkowskiMetric i i * M i j := by
    intro M i j
    fin_cases i <;>
      (simp only [minkowskiMetric, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_four]
       norm_num)
  have hmink_right : ∀ (M : MetricTensor4) (i j : Fin 4),
      (M * minkowskiMetric) i j = M i j * minkowskiMetric j j := by
    intro M i j
    fin_cases j <;>
      (simp only [minkowskiMetric, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_four]
       norm_num)
  let E0 : MetricTensor4 := minkowskiMetric
  let E1 : MetricTensor4 := -(minkowskiMetric * H * minkowskiMetric)
  let E2 : MetricTensor4 := minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric
  let Ege2 : MetricTensor4 := A * H * minkowskiMetric * H * minkowskiMetric
  let Ege3 : MetricTensor4 :=
    -(A * H * minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric)
  let D1Mat (σ : Fin 4) : MetricTensor4 :=
    Matrix.of fun μ ν => partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ ν) σ x
  have hE1_diag : ∀ γ δ : Fin 4,
      E1 γ δ = -(minkowskiMetric γ γ * H γ δ * minkowskiMetric δ δ) := by
    intro γ δ
    dsimp only [E1]
    rw [Matrix.neg_apply, hmink_right, hmink_left]
  have hE2_diag : ∀ γ δ : Fin 4,
      E2 γ δ = ∑ μ : Fin 4,
        minkowskiMetric γ γ * H γ μ * minkowskiMetric μ μ * H μ δ * minkowskiMetric δ δ := by
    intro γ δ
    dsimp only [E2]
    rw [hmink_right, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hmink_right, hmink_left]
  have hdA_id : ∀ γ δ σ : Fin 4,
      (-∑ μ : Fin 4, ∑ ν : Fin 4,
        (minkowskiMetric + K x)⁻¹ γ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ ν) σ x *
          (minkowskiMetric + K x)⁻¹ ν δ) =
      -(minkowskiMetric γ γ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) σ x *
          minkowskiMetric δ δ) +
        (∑ μ : Fin 4,
          minkowskiMetric γ γ *
            (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) σ x * H μ δ +
              H γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) σ x) *
            minkowskiMetric μ μ * minkowskiMetric δ δ) +
        (-(E1 * D1Mat σ * E1 + (E0 + E1) * D1Mat σ * Ege2 + Ege2 * D1Mat σ * A)) γ δ := by
    intro γ δ σ
    have hmat : -(A * D1Mat σ * A) =
        -(E0 * D1Mat σ * E0) - (E0 * D1Mat σ * E1 + E1 * D1Mat σ * E0) -
          (E1 * D1Mat σ * E1 + (E0 + E1) * D1Mat σ * Ege2 + Ege2 * D1Mat σ * A) := by
      have hsubA : A = E0 + E1 + Ege2 := hd2
      have hexp : A * D1Mat σ * A =
          ((E0 + E1) + Ege2) * D1Mat σ * A := by rw [← hsubA]
      have hexp2 : ((E0 + E1) + Ege2) * D1Mat σ * A =
          (E0 + E1) * D1Mat σ * ((E0 + E1) + Ege2) + Ege2 * D1Mat σ * A := by
        rw [Matrix.add_mul, Matrix.add_mul]
        conv_lhs => arg 1; arg 2; rw [hsubA]
      rw [hexp, hexp2]
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply]
      ring
    have hm_ij := congr_fun (congr_fun hmat γ) δ
    have hlhs : (-∑ μ : Fin 4, ∑ ν : Fin 4,
        (minkowskiMetric + K x)⁻¹ γ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ ν) σ x *
          (minkowskiMetric + K x)⁻¹ ν δ) =
        (-(A * D1Mat σ * A)) γ δ := by
      dsimp only [A]
      simp only [D1Mat, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
      ring
    rw [hlhs, hm_ij]
    have ht0 : (E0 * D1Mat σ * E0) γ δ =
        minkowskiMetric γ γ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) σ x *
          minkowskiMetric δ δ := by
      dsimp only [E0]
      rw [hmink_right, hmink_left]
      rfl
    have ht1 : (E0 * D1Mat σ * E1) γ δ =
        -∑ μ : Fin 4, minkowskiMetric γ γ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) σ x *
          minkowskiMetric μ μ * H μ δ * minkowskiMetric δ δ := by
      dsimp only [E0]
      rw [Matrix.mul_apply]
      have : ∀ μ : Fin 4, (minkowskiMetric * D1Mat σ) γ μ * E1 μ δ =
          -(minkowskiMetric γ γ *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) σ x *
            minkowskiMetric μ μ * H μ δ * minkowskiMetric δ δ) := by
        intro μ
        rw [hmink_left, hE1_diag]
        dsimp only [D1Mat, Matrix.of_apply]
        ring
      simp only [this, Finset.sum_neg_distrib]
    have ht2 : (E1 * D1Mat σ * E0) γ δ =
        -∑ μ : Fin 4, minkowskiMetric γ γ * H γ μ * minkowskiMetric μ μ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) σ x *
          minkowskiMetric δ δ := by
      dsimp only [E0]
      rw [hmink_right, Matrix.mul_apply, Finset.sum_mul]
      have : ∀ μ : Fin 4, E1 γ μ * D1Mat σ μ δ * minkowskiMetric δ δ =
          -(minkowskiMetric γ γ * H γ μ * minkowskiMetric μ μ *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) σ x *
            minkowskiMetric δ δ) := by
        intro μ
        rw [hE1_diag]
        dsimp only [D1Mat, Matrix.of_apply]
        ring
      simp only [this, Finset.sum_neg_distrib]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
    rw [ht0, ht1, ht2]
    simp only [Fin.sum_univ_four]
    ring
  have hE0_sum : ∀ (f : Fin 4 → ℝ) (γ : Fin 4),
      (∑ δ : Fin 4, minkowskiMetric γ δ * f δ) = minkowskiMetric γ γ * f γ := by
    intro f γ
    fin_cases γ <;>
      (simp only [minkowskiMetric, Matrix.diagonal_apply, Fin.sum_univ_four]
       norm_num)
  simp only [hdA_id, hE0_sum]
  have hA3_use : ∀ γ δ : Fin 4,
      A γ δ = minkowskiMetric γ δ + E1 γ δ + E2 γ δ + Ege3 γ δ := fun γ δ => by
    simpa only [E1, E2, Ege3, Matrix.add_apply] using hA3 γ δ
  have hChr_decomp : ∀ γ a b : Fin 4,
      (∑ δ : Fin 4, A γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b) =
        minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ a b +
          (∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b) +
          (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b) := by
    intro γ a b
    rw [← hE0_sum (fun δ => preChristoffelWithin SelfSimilarDoubleCone K x δ a b) γ]
    have hsum : (∑ δ : Fin 4, A γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b) =
        ∑ δ : Fin 4, (minkowskiMetric γ δ + E1 γ δ + Ege2 γ δ) *
          preChristoffelWithin SelfSimilarDoubleCone K x δ a b := by
      refine Finset.sum_congr rfl fun δ _ => ?_
      have := hA2 γ δ
      simp only [E1, Ege2, Matrix.add_apply] at this ⊢
      rw [this]
    rw [hsum]
    simp only [Fin.sum_univ_four]
    ring
  have hDPre_decomp : ∀ γ : Fin 4,
      (∑ δ : Fin 4, A γ δ * dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ) -
        (∑ δ : Fin 4, A γ δ * dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) =
      minkowskiMetric γ γ *
          (dPreChristoffelWithin SelfSimilarDoubleCone K x γ α β γ -
            dPreChristoffelWithin SelfSimilarDoubleCone K x γ α γ β) +
        (∑ δ : Fin 4, E1 γ δ *
          (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
            dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        (∑ δ : Fin 4, E2 γ δ *
          (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
            dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        (∑ δ : Fin 4, Ege3 γ δ *
          (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
            dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) := by
    intro γ
    rw [← hE0_sum (fun δ =>
      dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
        dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) γ]
    simp only [hA3_use γ, Fin.sum_univ_four]
    ring
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have h1 := hDPre_decomp γ
  have hc1 : ∀ ρ : Fin 4,
      (∑ δ : Fin 4, A γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
        (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) =
      (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ) *
          (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α β) +
        ((minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ) *
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
          (∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α β)) +
        ((∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
          (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ +
              ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
          (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β)) := by
    intro ρ
    conv_lhs =>
      arg 1; rw [hChr_decomp γ γ ρ]
    have hsplit_l :
        (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ +
            (∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) +
            (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ)) *
          (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) =
        (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ +
            (∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ)) *
          (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α β +
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
            (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β)) +
        (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
          (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) := by
      rw [add_mul]
      congr 1
      rw [hChr_decomp ρ α β]
    rw [hsplit_l]
    ring
  have hc2 : ∀ ρ : Fin 4,
      (∑ δ : Fin 4, A γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
        (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) =
      (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ) *
          (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α γ) +
        ((minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ) *
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
          (∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α γ)) +
        ((∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
          (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ +
              ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
          (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) := by
    intro ρ
    conv_lhs =>
      arg 1; rw [hChr_decomp γ β ρ]
    have hsplit_l :
        (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ +
            (∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) +
            (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ)) *
          (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) =
        (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ +
            (∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ)) *
          (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α γ +
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
            (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) +
        (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
          (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) := by
      rw [add_mul]
      congr 1
      rw [hChr_decomp ρ α γ]
    rw [hsplit_l]
    ring
  dsimp only [A] at hDPre_decomp hc1 hc2 ⊢
  have hrearr :
      (∑ δ : Fin 4,
          ((-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) γ x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) γ x * H μ δ +
                    H γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) γ x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 +
                Ege2 * D1Mat γ * (minkowskiMetric + K x)⁻¹)) γ δ) *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α β +
            (minkowskiMetric + K x)⁻¹ γ δ *
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ)) -
        (∑ δ : Fin 4,
          ((-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) β x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) β x * H μ δ +
                    H γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) β x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 +
                Ege2 * D1Mat β * (minkowskiMetric + K x)⁻¹)) γ δ) *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α γ +
            (minkowskiMetric + K x)⁻¹ γ δ *
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) =
      ((∑ δ : Fin 4,
          (minkowskiMetric + K x)⁻¹ γ δ *
            dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ) -
        (∑ δ : Fin 4,
          (minkowskiMetric + K x)⁻¹ γ δ *
            dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
      ((∑ δ : Fin 4,
          (-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) γ x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) γ x * H μ δ +
                    H γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) γ x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 +
                Ege2 * D1Mat γ * (minkowskiMetric + K x)⁻¹)) γ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α β) -
        (∑ δ : Fin 4,
          (-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) β x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) β x * H μ δ +
                    H γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) β x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 +
                Ege2 * D1Mat β * (minkowskiMetric + K x)⁻¹)) γ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hrearr, hDPre_decomp γ]
  simp only [hc1, hc2]
  simp only [hE1_diag, hE2_diag]
  dsimp only [A, H]
  have hd_eq :
      minkowskiMetric γ γ *
          (dPreChristoffelWithin SelfSimilarDoubleCone K x γ α β γ -
            dPreChristoffelWithin SelfSimilarDoubleCone K x γ α γ β) +
        (∑ δ : Fin 4,
          -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        (∑ δ : Fin 4,
          (∑ μ : Fin 4,
            minkowskiMetric γ γ * K x γ μ * minkowskiMetric μ μ * K x μ δ *
              minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        (∑ δ : Fin 4,
          Ege3 γ δ *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        ((∑ δ : Fin 4,
          (-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) γ x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) γ x * K x μ δ +
                    K x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) γ x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 +
                Ege2 * D1Mat γ * (minkowskiMetric + K x)⁻¹)) γ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α β) -
        (∑ δ : Fin 4,
          (-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) β x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) β x * K x μ δ +
                    K x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) β x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 +
                Ege2 * D1Mat β * (minkowskiMetric + K x)⁻¹)) γ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) =
      (minkowskiMetric γ γ * dPreChristoffelWithin SelfSimilarDoubleCone K x γ α β γ -
        minkowskiMetric γ γ * dPreChristoffelWithin SelfSimilarDoubleCone K x γ α γ β) +
      (∑ δ : Fin 4,
        (-(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) -
          minkowskiMetric γ γ *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) γ x *
            minkowskiMetric δ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β +
          minkowskiMetric γ γ *
            partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) β x *
            minkowskiMetric δ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) +
      (∑ δ : Fin 4,
        ((∑ μ : Fin 4,
            minkowskiMetric γ γ * K x γ μ * minkowskiMetric μ μ * K x μ δ *
              minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) +
          (∑ μ : Fin 4,
            minkowskiMetric γ γ *
              (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) γ x * K x μ δ +
                K x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) γ x) *
              minkowskiMetric μ μ * minkowskiMetric δ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α β -
          (∑ μ : Fin 4,
            minkowskiMetric γ γ *
              (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) β x * K x μ δ +
                K x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) β x) *
              minkowskiMetric μ μ * minkowskiMetric δ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) +
      (∑ δ : Fin 4,
        (Ege3 γ δ *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) +
          (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 +
            Ege2 * D1Mat γ * (minkowskiMetric + K x)⁻¹)) γ δ *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α β -
          (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 +
            Ege2 * D1Mat β * (minkowskiMetric + K x)⁻¹)) γ δ *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) := by
    have hlin : minkowskiMetric γ γ *
        (dPreChristoffelWithin SelfSimilarDoubleCone K x γ α β γ -
          dPreChristoffelWithin SelfSimilarDoubleCone K x γ α γ β) =
        minkowskiMetric γ γ * dPreChristoffelWithin SelfSimilarDoubleCone K x γ α β γ -
          minkowskiMetric γ γ * dPreChristoffelWithin SelfSimilarDoubleCone K x γ α γ β := by ring
    rw [hlin]
    suffices hsum :
        (∑ δ : Fin 4,
          -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        (∑ δ : Fin 4,
          (∑ μ : Fin 4,
            minkowskiMetric γ γ * K x γ μ * minkowskiMetric μ μ * K x μ δ *
              minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        (∑ δ : Fin 4,
          Ege3 γ δ *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)) +
        ((∑ δ : Fin 4,
          (-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) γ x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) γ x * K x μ δ +
                    K x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) γ x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 +
                Ege2 * D1Mat γ * (minkowskiMetric + K x)⁻¹)) γ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α β) -
        (∑ δ : Fin 4,
          (-(minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) β x *
                minkowskiMetric δ δ) +
              (∑ μ : Fin 4,
                minkowskiMetric γ γ *
                  (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) β x * K x μ δ +
                    H γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) β x) *
                  minkowskiMetric μ μ * minkowskiMetric δ δ) +
              (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 +
                Ege2 * D1Mat β * (minkowskiMetric + K x)⁻¹)) γ δ) *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) =
        (∑ δ : Fin 4,
          (-(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
              (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
                dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) -
            minkowskiMetric γ γ *
              partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) γ x *
              minkowskiMetric δ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β +
            minkowskiMetric γ γ *
              partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ δ) β x *
              minkowskiMetric δ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) +
        (∑ δ : Fin 4,
          ((∑ μ : Fin 4,
              minkowskiMetric γ γ * K x γ μ * minkowskiMetric μ μ * K x μ δ *
                minkowskiMetric δ δ) *
              (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
                dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) +
            (∑ μ : Fin 4,
              minkowskiMetric γ γ *
                (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) γ x * K x μ δ +
                  K x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) γ x) *
                minkowskiMetric μ μ * minkowskiMetric δ δ) *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α β -
            (∑ μ : Fin 4,
              minkowskiMetric γ γ *
                (partialDerivWithin SelfSimilarDoubleCone (fun y => K y γ μ) β x * K x μ δ +
                  K x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ δ) β x) *
                minkowskiMetric μ μ * minkowskiMetric δ δ) *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) +
        (∑ δ : Fin 4,
          (Ege3 γ δ *
              (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
                dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) +
            (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 +
              Ege2 * D1Mat γ * (minkowskiMetric + K x)⁻¹)) γ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α β -
            (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 +
              Ege2 * D1Mat β * (minkowskiMetric + K x)⁻¹)) γ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) by
      dsimp only [H] at hsum; linarith
    dsimp only [H]
    rw [← sub_eq_zero]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun δ _ => ?_
    ring
  rw [hd_eq]
  have hr_eq :
      (∑ ρ : Fin 4,
        ((minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α β) +
          (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ *
              (∑ δ : Fin 4, -(minkowskiMetric ρ ρ * K x ρ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
            (∑ δ : Fin 4, -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α β)) +
          ((∑ δ : Fin 4, -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
              (∑ δ : Fin 4, -(minkowskiMetric ρ ρ * K x ρ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
            (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ +
                ∑ δ : Fin 4, -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
                  preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
              (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
            (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
              (∑ δ : Fin 4, (minkowskiMetric + K x)⁻¹ ρ δ *
                preChristoffelWithin SelfSimilarDoubleCone K x δ α β))) -
        (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α γ) +
          (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ *
              (∑ δ : Fin 4, -(minkowskiMetric ρ ρ * K x ρ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
            (∑ δ : Fin 4, -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α γ)) +
          ((∑ δ : Fin 4, -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
              (∑ δ : Fin 4, -(minkowskiMetric ρ ρ * K x ρ δ * minkowskiMetric δ δ) *
                preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
            (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ +
                ∑ δ : Fin 4, -(minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ) *
                  preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
              (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
            (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
              (∑ δ : Fin 4, (minkowskiMetric + K x)⁻¹ ρ δ *
                preChristoffelWithin SelfSimilarDoubleCone K x δ α γ))))) =
      (∑ ρ : Fin 4,
        (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α β) -
          minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α γ))) +
      (∑ ρ : Fin 4,
        (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ γ ρ *
            (-∑ δ : Fin 4, minkowskiMetric ρ ρ * K x ρ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α β) -
          minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone K x γ β ρ *
            (-∑ δ : Fin 4, minkowskiMetric ρ ρ * K x ρ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
          (-∑ δ : Fin 4, minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α β) -
          (-∑ δ : Fin 4, minkowskiMetric γ γ * K x γ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone K x ρ α γ))) +
      (∑ ρ : Fin 4,
        (((∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
          ((∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) +
              ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
          (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
            (∑ δ : Fin 4, (minkowskiMetric + K x)⁻¹ ρ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α β)) -
        ((∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
          ((∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) +
              ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
          (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
            (∑ δ : Fin 4, (minkowskiMetric + K x)⁻¹ ρ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)))) := by
    dsimp only [E0]
    simp only [hE0_sum, hE1_diag]
    dsimp only [H]
    rw [← sub_eq_zero]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      neg_mul]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    ring
  rw [hr_eq]
  dsimp only [E0, E1, Ege2, Ege3, D1Mat, A, H]
  simp only [hE0_sum]
  ring

/-! ## Part 3: Multilinearity and Explicit `C²(W₁)` / `C⁰(W₁)` Curvature Bounds -/

private theorem preChristoffelWithin_cone_add_smul
    (ε : ℝ) {F Z : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hFC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => F y μ ν) SelfSimilarDoubleCone)
    (hZC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone) (δ a b : Fin 4) :
    preChristoffelWithin SelfSimilarDoubleCone (fun y => ε • F y + Z y) x δ a b =
      ε * preChristoffelWithin SelfSimilarDoubleCone F x δ a b +
        preChristoffelWithin SelfSimilarDoubleCone Z x δ a b := by
  have hpd : ∀ μ ν σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => (ε • F y + Z y) μ ν) σ x =
        ε * partialDerivWithin SelfSimilarDoubleCone (fun y => F y μ ν) σ x +
          partialDerivWithin SelfSimilarDoubleCone (fun y => Z y μ ν) σ x := by
    intro μ ν σ
    change partialDerivWithin SelfSimilarDoubleCone (fun y => ε * F y μ ν + Z y μ ν) σ x = _
    have hdF := (hFC2 μ ν x hx).differentiableWithinAt (by norm_num)
    have hdZ := (hZC2 μ ν x hx).differentiableWithinAt (by norm_num)
    rw [partialDerivWithin_cone_add hx (hdF.const_mul ε) hdZ σ,
      partialDerivWithin_cone_const_mul ε hx hdF σ]
  unfold preChristoffelWithin
  rw [hpd, hpd, hpd]
  ring

private theorem dPreChristoffelWithin_cone_add_smul
    (ε : ℝ) {F Z : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hFC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => F y μ ν) SelfSimilarDoubleCone)
    (hZC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone) (δ a b σ : Fin 4) :
    dPreChristoffelWithin SelfSimilarDoubleCone (fun y => ε • F y + Z y) x δ a b σ =
      ε * dPreChristoffelWithin SelfSimilarDoubleCone F x δ a b σ +
        dPreChristoffelWithin SelfSimilarDoubleCone Z x δ a b σ := by
  have hpd2 : ∀ μ ν α β : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
          (fun z => partialDerivWithin SelfSimilarDoubleCone
            (fun y => (ε • F y + Z y) μ ν) α z) β x =
        ε * partialDerivWithin SelfSimilarDoubleCone
            (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => F y μ ν) α z) β x +
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => Z y μ ν) α z) β x := by
    intro μ ν α β
    have heq : Set.EqOn
        (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => (ε • F y + Z y) μ ν) α z)
        (fun z => ε * partialDerivWithin SelfSimilarDoubleCone (fun y => F y μ ν) α z +
          partialDerivWithin SelfSimilarDoubleCone (fun y => Z y μ ν) α z)
        SelfSimilarDoubleCone := by
      intro z hz
      change partialDerivWithin SelfSimilarDoubleCone (fun y => ε * F y μ ν + Z y μ ν) α z = _
      have hdF := (hFC2 μ ν z hz).differentiableWithinAt (by norm_num)
      have hdZ := (hZC2 μ ν z hz).differentiableWithinAt (by norm_num)
      rw [partialDerivWithin_cone_add hz (hdF.const_mul ε) hdZ α,
        partialDerivWithin_cone_const_mul ε hz hdF α]
    have hdF1 := ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two (hFC2 μ ν) α) x hx).differentiableWithinAt
      (by norm_num)
    have hdZ1 := ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two (hZC2 μ ν) α) x hx).differentiableWithinAt
      (by norm_num)
    rw [partialDerivWithin, fderivWithin_congr heq (heq hx), ← partialDerivWithin,
      partialDerivWithin_cone_add hx (hdF1.const_mul ε) hdZ1 β,
      partialDerivWithin_cone_const_mul ε hx hdF1 β]
  unfold dPreChristoffelWithin
  rw [hpd2, hpd2, hpd2]
  ring

private theorem linearizedRicciWithin_cone_add_smul
    (ε : ℝ) {F Z : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hFC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => F y μ ν) SelfSimilarDoubleCone)
    (hZC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone) :
    linearizedRicciWithin SelfSimilarDoubleCone (fun y => ε • F y + Z y) x =
      ε • linearizedRicciWithin SelfSimilarDoubleCone F x +
        linearizedRicciWithin SelfSimilarDoubleCone Z x := by
  have hchr_lin : ∀ (H : Spacetime4 → MetricTensor4),
      (∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => H y μ ν) SelfSimilarDoubleCone) →
      ∀ γ a b σ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone
            (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ a b) σ x =
          ∑ δ : Fin 4, minkowskiMetric γ δ *
            dPreChristoffelWithin SelfSimilarDoubleCone H x δ a b σ := by
    intro H hHC2 γ a b σ
    have hpre_diff : ∀ δ : Fin 4,
        DifferentiableWithinAt ℝ
          (fun y => preChristoffelWithin SelfSimilarDoubleCone H y δ a b)
          SelfSimilarDoubleCone x := by
      intro δ
      have h1 : ∀ μ ν ρ : Fin 4,
          DifferentiableWithinAt ℝ
            (fun y => partialDerivWithin SelfSimilarDoubleCone (fun z => H z μ ν) ρ y)
            SelfSimilarDoubleCone x :=
        fun μ ν ρ => ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two
          (hHC2 μ ν) ρ) x hx).differentiableWithinAt (by norm_num)
      unfold preChristoffelWithin
      exact (differentiableWithinAt_const _).fun_mul
        (((h1 δ b a).fun_add (h1 δ a b)).fun_sub (h1 a b δ))
    have hpre_pd : ∀ δ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => preChristoffelWithin SelfSimilarDoubleCone H y δ a b) σ x =
          dPreChristoffelWithin SelfSimilarDoubleCone H x δ a b σ := by
      intro δ
      have h1 : ∀ μ ν ρ : Fin 4,
          DifferentiableWithinAt ℝ
            (fun y => partialDerivWithin SelfSimilarDoubleCone (fun z => H z μ ν) ρ y)
            SelfSimilarDoubleCone x :=
        fun μ ν ρ => ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two
          (hHC2 μ ν) ρ) x hx).differentiableWithinAt (by norm_num)
      unfold preChristoffelWithin dPreChristoffelWithin
      rw [partialDerivWithin_cone_const_mul (1 / 2 : ℝ) hx
        (((h1 δ b a).fun_add (h1 δ a b)).fun_sub (h1 a b δ)) σ,
        partialDerivWithin_cone_sub hx ((h1 δ b a).fun_add (h1 δ a b)) (h1 a b δ) σ,
        partialDerivWithin_cone_add hx (h1 δ b a) (h1 δ a b) σ]
    have hrew : (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ a b) =
        fun y => ∑ δ : Fin 4, minkowskiMetric γ δ *
          preChristoffelWithin SelfSimilarDoubleCone H y δ a b := by
      funext y; unfold linearizedChristoffelWithin preChristoffelWithin
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ => by ring
    rw [hrew, partialDerivWithin_cone_fin4_sum hx
      (fun δ => (differentiableWithinAt_const _).fun_mul (hpre_diff δ)) σ]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [partialDerivWithin_cone_const_mul _ hx (hpre_diff δ) σ, hpre_pd δ]
  have hK_C2 : ∀ μ ν : Fin 4,
      ContDiffOn ℝ 2 (fun y => (ε • F y + Z y) μ ν) SelfSimilarDoubleCone := fun μ ν =>
    ((hFC2 μ ν).const_smul ε).add (hZC2 μ ν)
  ext α β
  simp only [linearizedRicciWithin, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hchr_lin (fun y => ε • F y + Z y) hK_C2, hchr_lin (fun y => ε • F y + Z y) hK_C2,
    hchr_lin F hFC2, hchr_lin F hFC2, hchr_lin Z hZC2, hchr_lin Z hZC2]
  simp only [dPreChristoffelWithin_cone_add_smul ε hFC2 hZC2 hx, Fin.sum_univ_four]
  ring

private theorem quadraticRicciBilinWithin_cone_add_smul
    (ε : ℝ) {F Z : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hFC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => F y μ ν) SelfSimilarDoubleCone)
    (hZC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone) :
    quadraticRicciBilinWithin SelfSimilarDoubleCone
        (fun y => ε • F y + Z y) (fun y => ε • F y + Z y) x =
      (ε ^ 2) • quadraticRicciBilinWithin SelfSimilarDoubleCone F F x +
        ε • quadraticRicciSymWithin SelfSimilarDoubleCone F Z x +
        quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x := by
  have hpd : ∀ μ ν σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => (ε • F y + Z y) μ ν) σ x =
        ε * partialDerivWithin SelfSimilarDoubleCone (fun y => F y μ ν) σ x +
          partialDerivWithin SelfSimilarDoubleCone (fun y => Z y μ ν) σ x := by
    intro μ ν σ
    change partialDerivWithin SelfSimilarDoubleCone (fun y => ε * F y μ ν + Z y μ ν) σ x = _
    have hdF := (hFC2 μ ν x hx).differentiableWithinAt (by norm_num)
    have hdZ := (hZC2 μ ν x hx).differentiableWithinAt (by norm_num)
    rw [partialDerivWithin_cone_add hx (hdF.const_mul ε) hdZ σ,
      partialDerivWithin_cone_const_mul ε hx hdF σ]
  ext α β
  simp only [quadraticRicciSymWithin, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [quadraticRicciBilinWithin, Matrix.of_apply]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [hpd, preChristoffelWithin_cone_add_smul ε hFC2 hZC2 hx,
    dPreChristoffelWithin_cone_add_smul ε hFC2 hZC2 hx]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  ring

private theorem cubicRicciWithin_cone_add_smul
    (ε : ℝ) {F Z : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hFC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => F y μ ν) SelfSimilarDoubleCone)
    (hZC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ ν) SelfSimilarDoubleCone)
    (hx : x ∈ SelfSimilarDoubleCone) :
    cubicRicciWithin SelfSimilarDoubleCone (fun y => ε • F y + Z y) x -
        (ε ^ 3) • cubicRicciWithin SelfSimilarDoubleCone F x =
      (ε ^ 2) • (cubicRicciTrilinWithin SelfSimilarDoubleCone F F Z x +
          cubicRicciTrilinWithin SelfSimilarDoubleCone F Z F x +
          cubicRicciTrilinWithin SelfSimilarDoubleCone Z F F x) +
        ε • (cubicRicciTrilinWithin SelfSimilarDoubleCone F Z Z x +
          cubicRicciTrilinWithin SelfSimilarDoubleCone Z F Z x +
          cubicRicciTrilinWithin SelfSimilarDoubleCone Z Z F x) +
        cubicRicciTrilinWithin SelfSimilarDoubleCone Z Z Z x := by
  have hpd : ∀ μ ν σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => (ε • F y + Z y) μ ν) σ x =
        ε * partialDerivWithin SelfSimilarDoubleCone (fun y => F y μ ν) σ x +
          partialDerivWithin SelfSimilarDoubleCone (fun y => Z y μ ν) σ x := by
    intro μ ν σ
    change partialDerivWithin SelfSimilarDoubleCone (fun y => ε * F y μ ν + Z y μ ν) σ x = _
    have hdF := (hFC2 μ ν x hx).differentiableWithinAt (by norm_num)
    have hdZ := (hZC2 μ ν x hx).differentiableWithinAt (by norm_num)
    rw [partialDerivWithin_cone_add hx (hdF.const_mul ε) hdZ σ,
      partialDerivWithin_cone_const_mul ε hx hdF σ]
  ext α β
  simp only [cubicRicciWithin, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [cubicRicciTrilinWithin, Matrix.of_apply]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [hpd, preChristoffelWithin_cone_add_smul ε hFC2 hZC2 hx,
    dPreChristoffelWithin_cone_add_smul ε hFC2 hZC2 hx]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Fin.sum_univ_four]
  ring

/-! ### Compositional `C²(W₁)` Bound for `fgAxialQuadrupoleWave` -/

private lemma abs_coord_le_one_of_mem_unitSlice {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) (μ : Fin 4) : |x μ| ≤ 1 := by
  rcases hx with ⟨hr2, ht⟩
  unfold spatialRadiusSq at hr2
  fin_cases μ
  · exact ht
  · dsimp; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · dsimp; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · dsimp; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma unitSlice_subset_cone :
    UnitRadiusDoubleConeSlice ⊆ SelfSimilarDoubleCone := by
  intro x ⟨hr2, ht⟩
  refine ⟨by linarith, ?_⟩
  rw [hr2]
  nlinarith [abs_le.mp ht]

private lemma abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) :
    |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hA

private lemma abs_add_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a + b| ≤ A + B :=
  le_trans (abs_add_le a b) (add_le_add ha hb)

private lemma abs_sub_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a - b| ≤ A + B := by
  rw [sub_eq_add_neg]; exact abs_add_le' ha (by simpa only [abs_neg] using hb)

theorem contDiffOn_fgAxialQuadrupoleWave (μ ν : Fin 4) :
    ContDiffOn ℝ 2 (fun x => fgAxialQuadrupoleWave x μ ν) SelfSimilarDoubleCone := by
  have hU_open : IsOpen {x : Spacetime4 | 0 < spatialRadiusSq x} :=
    isOpen_lt continuous_const (by unfold spatialRadiusSq; fun_prop)
  have hnum : ContDiff ℝ 2 (fgQuadrupoleNum μ ν) := by
    unfold fgQuadrupoleNum fgWaveFactor1Num fgPolyA fgPolyB azimCoord spatialRadiusSq
    fin_cases μ <;> fin_cases ν <;> dsimp <;> fun_prop
  have hr_smooth : ContDiffOn ℝ 2 (fun x => 2 * spatialRadius x ^ 5) SelfSimilarDoubleCone := by
    have hr : ContDiffOn ℝ 2 spatialRadius SelfSimilarDoubleCone := by
      unfold spatialRadius
      refine ContDiffOn.sqrt (by unfold spatialRadiusSq; fun_prop) fun x hx => ne_of_gt hx.1
    exact contDiffOn_const.mul (hr.pow 5)
  have hdiv : ContDiffOn ℝ 2 (fun x => fgQuadrupoleNum μ ν x / (2 * spatialRadius x ^ 5))
      SelfSimilarDoubleCone := by
    refine hnum.contDiffOn.div hr_smooth fun x hx => ?_
    have hrpos : 0 < spatialRadius x := Real.sqrt_pos.mpr hx.1
    positivity
  exact hdiv.congr fun x _ => fgAxialQuadrupoleWave_eq_num_div x μ ν

theorem boundedC2WithinOnUnitSlice_fgAxialQuadrupoleWave :
    BoundedC2WithinOnUnitSlice fgAxialQuadrupoleWave 1200 := by
  intro x hx μ ν
  have hx_cone : x ∈ SelfSimilarDoubleCone := unitSlice_subset_cone hx
  have hr2 : spatialRadiusSq x = 1 := hx.1
  have hr1 : spatialRadius x = 1 := by unfold spatialRadius; rw [hr2, Real.sqrt_one]
  have hc : ∀ i : Fin 4, |x i| ≤ 1 := abs_coord_le_one_of_mem_unitSlice hx
  have hsq : ∀ i : Fin 4, |x i ^ 2| ≤ 1 := by
    intro i; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hc i)
  have hsq_val : ∀ i : Fin 4, x i ^ 2 ≤ 1 := by
    intro i; have := hsq i; rwa [abs_of_nonneg (sq_nonneg _)] at this
  have hprod : ∀ i j : Fin 4, |x i| * |x j| ≤ 1 := fun i j => by
    calc |x i| * |x j| ≤ 1 * 1 := mul_le_mul (hc i) (hc j) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsc : ∀ α : Fin 4, |spatialCoord α x| ≤ 1 := by
    intro α; fin_cases α <;> simp [spatialCoord, hc]
  have hscd : ∀ α β : Fin 4, |spatialCoordDeriv1 α β| ≤ 1 := by
    intro α β; fin_cases α <;> fin_cases β <;> norm_num [spatialCoordDeriv1]
  have haz : ∀ α : Fin 4, |azimCoord α x| ≤ 1 := by
    intro α; fin_cases α <;> simp [azimCoord, hc]
  have hazd : ∀ α β : Fin 4, |azimuthalKillingDeriv1 α β| ≤ 1 := by
    intro α β; fin_cases α <;> fin_cases β <;> norm_num [azimuthalKillingDeriv1]
  have hpA : |fgPolyA x| ≤ 6 := by
    unfold fgPolyA; rw [hr2]
    have h1 : |3 * x 3| ≤ 3 := by rw [abs_mul]; norm_num; linarith [hc 3]
    have h2 : |x 0| ≤ 1 := hc 0
    have h3 : |x 0 ^ 2 + 1| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith [hsq_val 0]
    have p1 := abs_mul_le' h1 h2 (by norm_num)
    have p2 := abs_mul_le' p1 h3 (by norm_num)
    linarith
  have hpB : |fgPolyB x| ≤ 12 := by
    unfold fgPolyB; rw [hr2]
    have h1 : |3 * x 3| ≤ 3 := by rw [abs_mul]; norm_num; linarith [hc 3]
    have h2 : |3 * x 0 ^ 2 - 1| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg (x 0), hsq_val 0]
    have p1 := abs_mul_le' h1 h2 (by norm_num)
    linarith
  have hwf0 : ∀ i : Fin 4, |fgWaveFactor1Num i x| ≤ 12 := by
    intro i; fin_cases i
    · dsimp [fgWaveFactor1Num]; linarith
    · dsimp [fgWaveFactor1Num]; rw [abs_neg]; linarith [abs_mul_le' hpB (hc 1) (by norm_num)]
    · dsimp [fgWaveFactor1Num]; rw [abs_neg]; linarith [abs_mul_le' hpB (hc 2) (by norm_num)]
    · dsimp [fgWaveFactor1Num]; rw [abs_neg]; linarith [abs_mul_le' hpB (hc 3) (by norm_num)]
  have hq0 : ∀ i j : Fin 4, |fgQuadrupoleNum i j x| ≤ 24 := by
    intro i j; unfold fgQuadrupoleNum
    linarith [abs_add_le'
      (abs_mul_le' (hwf0 i) (haz j) (by norm_num))
      (abs_mul_le' (haz i) (hwf0 j) (by norm_num))]
  have hpA1 : ∀ α : Fin 4, |fgPolyADeriv1 α x| ≤ 12 := by
    intro α; fin_cases α
    · dsimp [fgPolyADeriv1]; rw [hr2]
      have h1 : |3 * x 3| ≤ 3 := by rw [abs_mul]; norm_num; linarith [hc 3]
      have h2 : |3 * x 0 ^ 2 + 1| ≤ 4 := by
        rw [abs_of_nonneg (by positivity)]; linarith [hsq_val 0]
      linarith [abs_mul_le' h1 h2 (by norm_num)]
    · dsimp [fgPolyADeriv1]
      have h1 : |6 * x 3| ≤ 6 := by rw [abs_mul]; norm_num; linarith [hc 3]
      linarith [abs_mul_le' (abs_mul_le' h1 (hc 0) (by norm_num)) (hc 1) (by norm_num)]
    · dsimp [fgPolyADeriv1]
      have h1 : |6 * x 3| ≤ 6 := by rw [abs_mul]; norm_num; linarith [hc 3]
      linarith [abs_mul_le' (abs_mul_le' h1 (hc 0) (by norm_num)) (hc 2) (by norm_num)]
    · dsimp [fgPolyADeriv1]; rw [hr2]
      have h1 : |3 * x 0 * (x 0 ^ 2 + 1)| ≤ 6 := by
        have a1 : |3 * x 0| ≤ 3 := by rw [abs_mul]; norm_num; linarith [hc 0]
        have a2 : |x 0 ^ 2 + 1| ≤ 2 := by
          rw [abs_of_nonneg (by positivity)]; linarith [hsq_val 0]
        linarith [abs_mul_le' a1 a2 (by norm_num)]
      have h2 : |6 * x 3 ^ 2 * x 0| ≤ 6 := by
        have b1 : |6 * x 3 ^ 2| ≤ 6 := by
          rw [abs_of_nonneg (by positivity)]; linarith [hsq_val 3]
        linarith [abs_mul_le' b1 (hc 0) (by norm_num)]
      linarith [abs_add_le' h1 h2]
  have hpB1 : ∀ α : Fin 4, |fgPolyBDeriv1 α x| ≤ 18 := by
    intro α; fin_cases α
    · dsimp [fgPolyBDeriv1]
      have h1 : |18 * x 3| ≤ 18 := by rw [abs_mul]; norm_num; linarith [hc 3]
      linarith [abs_mul_le' h1 (hc 0) (by norm_num)]
    · dsimp [fgPolyBDeriv1]
      have h1 : |(-6 : ℝ) * x 3| ≤ 6 := by rw [abs_mul]; norm_num; linarith [hc 3]
      linarith [abs_mul_le' h1 (hc 1) (by norm_num)]
    · dsimp [fgPolyBDeriv1]
      have h1 : |(-6 : ℝ) * x 3| ≤ 6 := by rw [abs_mul]; norm_num; linarith [hc 3]
      linarith [abs_mul_le' h1 (hc 2) (by norm_num)]
    · dsimp [fgPolyBDeriv1]; rw [hr2]
      have h1 : |3 * (3 * x 0 ^ 2 - 1)| ≤ 12 := by
        have a2 : |3 * x 0 ^ 2 - 1| ≤ 4 := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg (x 0), hsq_val 0]
        rw [abs_mul]; norm_num; linarith
      have h2 : |6 * x 3 ^ 2| ≤ 6 := by
        rw [abs_of_nonneg (by positivity)]; linarith [hsq_val 3]
      linarith [abs_sub_le' h1 h2]
  have hwf1 : ∀ i α : Fin 4, |fgWaveFactor1NumDeriv1 i α x| ≤ 30 := by
    intro i α; fin_cases i
    · dsimp [fgWaveFactor1NumDeriv1]; linarith [hpA1 α]
    · dsimp [fgWaveFactor1NumDeriv1]; rw [abs_neg]
      linarith [abs_add_le'
        (abs_mul_le' (hpB1 α) (hc 1) (by norm_num))
        (abs_mul_le' hpB (hscd 1 α) (by norm_num))]
    · dsimp [fgWaveFactor1NumDeriv1]; rw [abs_neg]
      linarith [abs_add_le'
        (abs_mul_le' (hpB1 α) (hc 2) (by norm_num))
        (abs_mul_le' hpB (hscd 2 α) (by norm_num))]
    · dsimp [fgWaveFactor1NumDeriv1]; rw [abs_neg]
      linarith [abs_add_le'
        (abs_mul_le' (hpB1 α) (hc 3) (by norm_num))
        (abs_mul_le' hpB (hscd 3 α) (by norm_num))]
  have hqnd1 : ∀ i j α : Fin 4, |fgQuadrupoleNumDeriv1 i j α x| ≤ 84 := by
    intro i j α; unfold fgQuadrupoleNumDeriv1
    have t1 := abs_mul_le' (hwf1 i α) (haz j) (by norm_num)
    have t2 := abs_mul_le' (hwf0 i) (hazd j α) (by norm_num)
    have t3 := abs_mul_le' (hazd i α) (hwf0 j) (by norm_num)
    have t4 := abs_mul_le' (haz i) (hwf1 j α) (by norm_num)
    linarith [abs_add_le' (abs_add_le' (abs_add_le' t1 t2) t3) t4]
  have hq1 : ∀ i j α : Fin 4, |fgQuadrupoleFirstDerivNum i j α x| ≤ 204 := by
    intro i j α; unfold fgQuadrupoleFirstDerivNum; rw [hr2, one_mul]
    have t2 : |5 * spatialCoord α x * fgQuadrupoleNum i j x| ≤ 120 := by
      have s1 : |5 * spatialCoord α x| ≤ 5 := by rw [abs_mul]; norm_num; linarith [hsc α]
      linarith [abs_mul_le' s1 (hq0 i j) (by norm_num)]
    linarith [abs_sub_le' (hqnd1 i j α) t2]
  have hpA2 : ∀ α β : Fin 4, |fgPolyADeriv2 α β x| ≤ 36 := by
    have hnn : 0 ≤ 3 * (3 * x 0 ^ 2 + 1) + 6 * x 3 ^ 2 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 3)]
    intro α β
    fin_cases α <;> fin_cases β <;> dsimp [fgPolyADeriv2]
    all_goals try rw [hr2]
    all_goals try (norm_num; done)
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 3 0]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 3 1]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 3 2]
    · rw [abs_of_nonneg hnn]; linarith [hsq_val 0, hsq_val 3]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 3 1]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 3 0]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 0 1]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 3 2]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 3 0]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 0 2]
    · rw [abs_of_nonneg hnn]; linarith [hsq_val 0, hsq_val 3]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 0 1]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 0 2]
    · rw [abs_mul, abs_mul]; norm_num; linarith [hprod 0 3]
  have hpB2 : ∀ α β : Fin 4, |fgPolyBDeriv2 α β x| ≤ 18 := by
    intro α β
    fin_cases α <;> fin_cases β <;> dsimp [fgPolyBDeriv2]
    all_goals
      try (norm_num; done)
    all_goals
      (rw [abs_mul]; norm_num; first | linarith [hc 0] | linarith [hc 1] | linarith [hc 2] | linarith [hc 3])
  have hwf2 : ∀ i α β : Fin 4, |fgWaveFactor1NumDeriv2 i α β x| ≤ 72 := by
    intro i α β; fin_cases i
    · dsimp [fgWaveFactor1NumDeriv2]; linarith [hpA2 α β]
    · dsimp [fgWaveFactor1NumDeriv2]; rw [abs_neg]
      linarith [abs_add_le' (abs_add_le'
        (abs_mul_le' (hpB2 α β) (hc 1) (by norm_num))
        (abs_mul_le' (hpB1 α) (hscd 1 β) (by norm_num)))
        (abs_mul_le' (hpB1 β) (hscd 1 α) (by norm_num))]
    · dsimp [fgWaveFactor1NumDeriv2]; rw [abs_neg]
      linarith [abs_add_le' (abs_add_le'
        (abs_mul_le' (hpB2 α β) (hc 2) (by norm_num))
        (abs_mul_le' (hpB1 α) (hscd 2 β) (by norm_num)))
        (abs_mul_le' (hpB1 β) (hscd 2 α) (by norm_num))]
    · dsimp [fgWaveFactor1NumDeriv2]; rw [abs_neg]
      linarith [abs_add_le' (abs_add_le'
        (abs_mul_le' (hpB2 α β) (hc 3) (by norm_num))
        (abs_mul_le' (hpB1 α) (hscd 3 β) (by norm_num)))
        (abs_mul_le' (hpB1 β) (hscd 3 α) (by norm_num))]
  have hqnd2 : ∀ i j α β : Fin 4, |fgQuadrupoleNumDeriv2 i j α β x| ≤ 264 := by
    intro i j α β; unfold fgQuadrupoleNumDeriv2
    have t1 := abs_mul_le' (hwf2 i α β) (haz j) (by norm_num)
    have t2 := abs_mul_le' (hwf1 i α) (hazd j β) (by norm_num)
    have t3 := abs_mul_le' (hwf1 i β) (hazd j α) (by norm_num)
    have t4 := abs_mul_le' (hazd i α) (hwf1 j β) (by norm_num)
    have t5 := abs_mul_le' (hazd i β) (hwf1 j α) (by norm_num)
    have t6 := abs_mul_le' (haz i) (hwf2 j α β) (by norm_num)
    linarith [abs_add_le' (abs_add_le' (abs_add_le' (abs_add_le' (abs_add_le' t1 t2) t3) t4) t5) t6]
  have hq1d1 : ∀ i j α β : Fin 4, |fgQuadrupoleFirstDerivNumDeriv1 i j α β x| ≤ 972 := by
    intro i j α β; unfold fgQuadrupoleFirstDerivNumDeriv1; rw [hr2, one_mul]
    have t1 : |2 * spatialCoord β x * fgQuadrupoleNumDeriv1 i j α x| ≤ 168 := by
      have s1 : |2 * spatialCoord β x| ≤ 2 := by rw [abs_mul]; norm_num; linarith [hsc β]
      linarith [abs_mul_le' s1 (hqnd1 i j α) (by norm_num)]
    have t3 : |5 * (spatialCoordDeriv1 α β * fgQuadrupoleNum i j x +
        spatialCoord α x * fgQuadrupoleNumDeriv1 i j β x)| ≤ 540 := by
      have inner : |spatialCoordDeriv1 α β * fgQuadrupoleNum i j x +
          spatialCoord α x * fgQuadrupoleNumDeriv1 i j β x| ≤ 108 := by
        linarith [abs_add_le'
          (abs_mul_le' (hscd α β) (hq0 i j) (by norm_num))
          (abs_mul_le' (hsc α) (hqnd1 i j β) (by norm_num))]
      rw [abs_mul]; norm_num; linarith
    linarith [abs_sub_le' (abs_add_le' t1 (hqnd2 i j α β)) t3]
  have hq2 : ∀ i j α β : Fin 4, |fgQuadrupoleSecondDerivNum i j α β x| ≤ 2400 := by
    intro i j α β; unfold fgQuadrupoleSecondDerivNum; rw [hr2, one_mul]
    have t2 : |7 * spatialCoord β x * fgQuadrupoleFirstDerivNum i j α x| ≤ 1428 := by
      have s1 : |7 * spatialCoord β x| ≤ 7 := by rw [abs_mul]; norm_num; linarith [hsc β]
      linarith [abs_mul_le' s1 (hq1 i j α) (by norm_num)]
    linarith [abs_sub_le' (hq1d1 i j α β) t2]
  refine ⟨?_, ?_, ?_⟩
  · have h := jetHWithin_fg_cone hx_cone μ ν
    unfold jetHWithin at h
    rw [h, hr1]; norm_num
    rw [abs_div]; norm_num; linarith [hq0 μ ν]
  · intro α
    have h := jetD1Within_fg_cone hx_cone μ ν α
    unfold jetD1Within at h
    rw [h, hr1]; norm_num
    rw [abs_div]; norm_num; linarith [hq1 μ ν α]
  · intro α β
    have h := jetD2Within_fg_cone hx_cone μ ν α β
    unfold jetD2Within at h
    rw [h, hr1]; norm_num
    rw [abs_div]; norm_num; linarith [hq2 μ ν α β]

/-! ### Entrywise Bounds for `quadraticRicciBilinWithin`, `cubicRicciTrilinWithin`, and `quarticRicciRemWithin` -/

private lemma abs_fin4_sum_le {f : Fin 4 → ℝ} {B : ℝ} (hf : ∀ i : Fin 4, |f i| ≤ B) :
    |∑ i : Fin 4, f i| ≤ 4 * B := by
  rw [Fin.sum_univ_four]
  have h1 := abs_add_le' (hf 0) (hf 1)
  have h2 := abs_add_le' h1 (hf 2)
  have h3 := abs_add_le' h2 (hf 3)
  linarith

private lemma abs_minkowskiMetric_le_one (μ ν : Fin 4) : |minkowskiMetric μ ν| ≤ 1 := by
  fin_cases μ <;> fin_cases ν <;> norm_num [minkowskiMetric]

private lemma abs_preChristoffelWithin_le {K : Spacetime4 → MetricTensor4} {B : ℝ}
    (hB : BoundedC2WithinOnUnitSlice K B) {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) (δ a b : Fin 4) :
    |preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤ 2 * B := by
  have h0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x hx 0 0).1
  unfold preChristoffelWithin
  rw [abs_mul]; norm_num
  have h1 := (hB x hx δ b).2.1 a
  have h2 := (hB x hx δ a).2.1 b
  have h3 := (hB x hx a b).2.1 δ
  linarith [abs_sub_le' (abs_add_le' h1 h2) h3]

private lemma abs_dPreChristoffelWithin_le {K : Spacetime4 → MetricTensor4} {B : ℝ}
    (hB : BoundedC2WithinOnUnitSlice K B) {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) (δ a b σ : Fin 4) :
    |dPreChristoffelWithin SelfSimilarDoubleCone K x δ a b σ| ≤ 2 * B := by
  have h0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x hx 0 0).1
  unfold dPreChristoffelWithin
  rw [abs_mul]; norm_num
  have h1 := (hB x hx δ b).2.2 a σ
  have h2 := (hB x hx δ a).2.2 b σ
  have h3 := (hB x hx a b).2.2 δ σ
  linarith [abs_sub_le' (abs_add_le' h1 h2) h3]

theorem abs_quadraticRicciBilinWithin_le
    {P Q : Spacetime4 → MetricTensor4} {BP BQ : ℝ}
    (hP : BoundedC2WithinOnUnitSlice P BP) (hQ : BoundedC2WithinOnUnitSlice Q BQ)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) (α β : Fin 4) :
    |quadraticRicciBilinWithin SelfSimilarDoubleCone P Q x α β| ≤ 256 * BP * BQ := by
  have hBP0 : 0 ≤ BP := le_trans (abs_nonneg _) (hP x hx 0 0).1
  have hBQ0 : 0 ≤ BQ := le_trans (abs_nonneg _) (hQ x hx 0 0).1
  simp only [quadraticRicciBilinWithin, Matrix.of_apply]
  have hgamma : ∀ γ : Fin 4,
      |(∑ δ : Fin 4,
          (-(minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ) *
              (dPreChristoffelWithin SelfSimilarDoubleCone Q x δ α β γ -
                dPreChristoffelWithin SelfSimilarDoubleCone Q x δ α γ β) -
            (minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ δ) γ x *
                minkowskiMetric δ δ) *
              preChristoffelWithin SelfSimilarDoubleCone Q x δ α β +
            (minkowskiMetric γ γ *
                partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ δ) β x *
                minkowskiMetric δ δ) *
              preChristoffelWithin SelfSimilarDoubleCone Q x δ α γ)) +
        ∑ ρ : Fin 4,
          ((minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ γ ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone Q x ρ α β) -
            (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ β ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone Q x ρ α γ))| ≤
        64 * BP * BQ := by
    intro γ
    have hdelta : ∀ δ : Fin 4,
        |-(minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone Q x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone Q x δ α γ β) -
          (minkowskiMetric γ γ *
              partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ δ) γ x *
              minkowskiMetric δ δ) *
            preChristoffelWithin SelfSimilarDoubleCone Q x δ α β +
          (minkowskiMetric γ γ *
              partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ δ) β x *
              minkowskiMetric δ δ) *
            preChristoffelWithin SelfSimilarDoubleCone Q x δ α γ| ≤ 8 * BP * BQ := by
      intro δ
      have hp0 : |-(minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ)| ≤ BP := by
        rw [abs_neg]
        have := abs_mul_le'
          (abs_mul_le' (abs_minkowskiMetric_le_one γ γ) (hP x hx γ δ).1 (by norm_num))
          (abs_minkowskiMetric_le_one δ δ) (by linarith)
        linarith
      have hqd : |dPreChristoffelWithin SelfSimilarDoubleCone Q x δ α β γ -
          dPreChristoffelWithin SelfSimilarDoubleCone Q x δ α γ β| ≤ 4 * BQ := by
        linarith [abs_sub_le'
          (abs_dPreChristoffelWithin_le hQ hx δ α β γ)
          (abs_dPreChristoffelWithin_le hQ hx δ α γ β)]
      have hp1g : |minkowskiMetric γ γ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ δ) γ x *
          minkowskiMetric δ δ| ≤ BP := by
        have := abs_mul_le'
          (abs_mul_le' (abs_minkowskiMetric_le_one γ γ) ((hP x hx γ δ).2.1 γ) (by norm_num))
          (abs_minkowskiMetric_le_one δ δ) (by linarith)
        linarith
      have hp1b : |minkowskiMetric γ γ *
          partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ δ) β x *
          minkowskiMetric δ δ| ≤ BP := by
        have := abs_mul_le'
          (abs_mul_le' (abs_minkowskiMetric_le_one γ γ) ((hP x hx γ δ).2.1 β) (by norm_num))
          (abs_minkowskiMetric_le_one δ δ) (by linarith)
        linarith
      have t1 := abs_mul_le' hp0 hqd hBP0
      have t2 := abs_mul_le' hp1g (abs_preChristoffelWithin_le hQ hx δ α β) hBP0
      have t3 := abs_mul_le' hp1b (abs_preChristoffelWithin_le hQ hx δ α γ) hBP0
      linarith [abs_add_le' (abs_sub_le' t1 t2) t3]
    have hrho : ∀ ρ : Fin 4,
        |(minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ γ ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone Q x ρ α β) -
          (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ β ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone Q x ρ α γ)| ≤
          8 * BP * BQ := by
      intro ρ
      have a1 : |minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ γ ρ| ≤
          2 * BP := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one γ γ)
          (abs_preChristoffelWithin_le hP hx γ γ ρ) (by norm_num)]
      have b1 : |minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone Q x ρ α β| ≤
          2 * BQ := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one ρ ρ)
          (abs_preChristoffelWithin_le hQ hx ρ α β) (by norm_num)]
      have a2 : |minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ β ρ| ≤
          2 * BP := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one γ γ)
          (abs_preChristoffelWithin_le hP hx γ β ρ) (by norm_num)]
      have b2 : |minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone Q x ρ α γ| ≤
          2 * BQ := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one ρ ρ)
          (abs_preChristoffelWithin_le hQ hx ρ α γ) (by norm_num)]
      have p1 := abs_mul_le' a1 b1 (by linarith)
      have p2 := abs_mul_le' a2 b2 (by linarith)
      linarith [abs_sub_le' p1 p2]
    linarith [abs_add_le' (abs_fin4_sum_le hdelta) (abs_fin4_sum_le hrho)]
  linarith [abs_fin4_sum_le hgamma]

theorem abs_cubicRicciTrilinWithin_le
    {P Q S : Spacetime4 → MetricTensor4} {BP BQ BS : ℝ}
    (hP : BoundedC2WithinOnUnitSlice P BP)
    (hQ : BoundedC2WithinOnUnitSlice Q BQ)
    (hS : BoundedC2WithinOnUnitSlice S BS)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) (α β : Fin 4) :
    |cubicRicciTrilinWithin SelfSimilarDoubleCone P Q S x α β| ≤ 1792 * BP * BQ * BS := by
  have hBP0 : 0 ≤ BP := le_trans (abs_nonneg _) (hP x hx 0 0).1
  have hBQ0 : 0 ≤ BQ := le_trans (abs_nonneg _) (hQ x hx 0 0).1
  have hBS0 : 0 ≤ BS := le_trans (abs_nonneg _) (hS x hx 0 0).1
  have hPQ0 : 0 ≤ BP * BQ := mul_nonneg hBP0 hBQ0
  have hePQ : ∀ γ δ : Fin 4,
      |∑ μ : Fin 4, minkowskiMetric γ γ * P x γ μ * minkowskiMetric μ μ * Q x μ δ *
        minkowskiMetric δ δ| ≤ 4 * (BP * BQ) := by
    intro γ δ
    refine abs_fin4_sum_le fun μ => ?_
    have p1 := abs_mul_le' (abs_minkowskiMetric_le_one γ γ) (hP x hx γ μ).1 (by norm_num)
    have p2 := abs_mul_le' p1 (abs_minkowskiMetric_le_one μ μ) (by linarith)
    have p3 := abs_mul_le' p2 (hQ x hx μ δ).1 (by linarith)
    have p4 := abs_mul_le' p3 (abs_minkowskiMetric_le_one δ δ) (by linarith)
    linarith
  have hdePQ : ∀ γ δ σ : Fin 4,
      |∑ μ : Fin 4, minkowskiMetric γ γ *
        (partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ μ) σ x * Q x μ δ +
          P x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => Q y μ δ) σ x) *
        minkowskiMetric μ μ * minkowskiMetric δ δ| ≤ 8 * (BP * BQ) := by
    intro γ δ σ
    have hterm : ∀ μ : Fin 4,
        |minkowskiMetric γ γ *
          (partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ μ) σ x * Q x μ δ +
            P x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => Q y μ δ) σ x) *
          minkowskiMetric μ μ * minkowskiMetric δ δ| ≤ 2 * (BP * BQ) := by
      intro μ
      have q1 := abs_mul_le' ((hP x hx γ μ).2.1 σ) (hQ x hx μ δ).1 hBP0
      have q2 := abs_mul_le' (hP x hx γ μ).1 ((hQ x hx μ δ).2.1 σ) hBP0
      have qsum := abs_add_le' q1 q2
      have p1 := abs_mul_le' (abs_minkowskiMetric_le_one γ γ) qsum (by norm_num)
      have p2 := abs_mul_le' p1 (abs_minkowskiMetric_le_one μ μ) (by linarith)
      have p3 := abs_mul_le' p2 (abs_minkowskiMetric_le_one δ δ) (by linarith)
      linarith
    linarith [abs_fin4_sum_le hterm]
  have hg2QS : ∀ ρ a b : Fin 4,
      |-∑ δ : Fin 4, minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ *
        preChristoffelWithin SelfSimilarDoubleCone S x δ a b| ≤ 8 * (BQ * BS) := by
    intro ρ a b; rw [abs_neg]
    have hterm : ∀ δ : Fin 4,
        |minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ *
          preChristoffelWithin SelfSimilarDoubleCone S x δ a b| ≤ 2 * (BQ * BS) := by
      intro δ
      have p1 := abs_mul_le' (abs_minkowskiMetric_le_one ρ ρ) (hQ x hx ρ δ).1 (by norm_num)
      have p2 := abs_mul_le' p1 (abs_minkowskiMetric_le_one δ δ) (by linarith)
      have p3 := abs_mul_le' p2 (abs_preChristoffelWithin_le hS hx δ a b) (by linarith)
      linarith
    linarith [abs_fin4_sum_le hterm]
  have hg2PQ : ∀ γ a b : Fin 4,
      |-∑ δ : Fin 4, minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ *
        preChristoffelWithin SelfSimilarDoubleCone Q x δ a b| ≤ 8 * (BP * BQ) := by
    intro γ a b; rw [abs_neg]
    have hterm : ∀ δ : Fin 4,
        |minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ *
          preChristoffelWithin SelfSimilarDoubleCone Q x δ a b| ≤ 2 * (BP * BQ) := by
      intro δ
      have p1 := abs_mul_le' (abs_minkowskiMetric_le_one γ γ) (hP x hx γ δ).1 (by norm_num)
      have p2 := abs_mul_le' p1 (abs_minkowskiMetric_le_one δ δ) (by linarith)
      have p3 := abs_mul_le' p2 (abs_preChristoffelWithin_le hQ hx δ a b) (by linarith)
      linarith
    linarith [abs_fin4_sum_le hterm]
  simp only [cubicRicciTrilinWithin, Matrix.of_apply]
  have hgamma : ∀ γ : Fin 4,
      |(∑ δ : Fin 4,
          ((∑ μ : Fin 4, minkowskiMetric γ γ * P x γ μ * minkowskiMetric μ μ * Q x μ δ *
              minkowskiMetric δ δ) *
              (dPreChristoffelWithin SelfSimilarDoubleCone S x δ α β γ -
                dPreChristoffelWithin SelfSimilarDoubleCone S x δ α γ β) +
            (∑ μ : Fin 4, minkowskiMetric γ γ *
              (partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ μ) γ x * Q x μ δ +
                P x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => Q y μ δ) γ x) *
              minkowskiMetric μ μ * minkowskiMetric δ δ) *
              preChristoffelWithin SelfSimilarDoubleCone S x δ α β -
            (∑ μ : Fin 4, minkowskiMetric γ γ *
              (partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ μ) β x * Q x μ δ +
                P x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => Q y μ δ) β x) *
              minkowskiMetric μ μ * minkowskiMetric δ δ) *
              preChristoffelWithin SelfSimilarDoubleCone S x δ α γ)) +
        ∑ ρ : Fin 4,
          ((minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ γ ρ) *
              (-∑ δ : Fin 4, minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ *
                preChristoffelWithin SelfSimilarDoubleCone S x δ α β) -
            (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ β ρ) *
              (-∑ δ : Fin 4, minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ *
                preChristoffelWithin SelfSimilarDoubleCone S x δ α γ) +
            (-∑ δ : Fin 4, minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ *
                preChristoffelWithin SelfSimilarDoubleCone Q x δ γ ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone S x ρ α β) -
            (-∑ δ : Fin 4, minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ *
                preChristoffelWithin SelfSimilarDoubleCone Q x δ β ρ) *
              (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone S x ρ α γ))| ≤
        448 * BP * BQ * BS := by
    intro γ
    have hdelta : ∀ δ : Fin 4,
        |(∑ μ : Fin 4, minkowskiMetric γ γ * P x γ μ * minkowskiMetric μ μ * Q x μ δ *
            minkowskiMetric δ δ) *
            (dPreChristoffelWithin SelfSimilarDoubleCone S x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone S x δ α γ β) +
          (∑ μ : Fin 4, minkowskiMetric γ γ *
            (partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ μ) γ x * Q x μ δ +
              P x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => Q y μ δ) γ x) *
            minkowskiMetric μ μ * minkowskiMetric δ δ) *
            preChristoffelWithin SelfSimilarDoubleCone S x δ α β -
          (∑ μ : Fin 4, minkowskiMetric γ γ *
            (partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ μ) β x * Q x μ δ +
              P x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => Q y μ δ) β x) *
            minkowskiMetric μ μ * minkowskiMetric δ δ) *
            preChristoffelWithin SelfSimilarDoubleCone S x δ α γ| ≤ 48 * BP * BQ * BS := by
      intro δ
      have hsd : |dPreChristoffelWithin SelfSimilarDoubleCone S x δ α β γ -
          dPreChristoffelWithin SelfSimilarDoubleCone S x δ α γ β| ≤ 4 * BS := by
        linarith [abs_sub_le'
          (abs_dPreChristoffelWithin_le hS hx δ α β γ)
          (abs_dPreChristoffelWithin_le hS hx δ α γ β)]
      have t1 := abs_mul_le' (hePQ γ δ) hsd (by positivity)
      have t2 := abs_mul_le' (hdePQ γ δ γ)
        (abs_preChristoffelWithin_le hS hx δ α β) (by positivity)
      have t3 := abs_mul_le' (hdePQ γ δ β)
        (abs_preChristoffelWithin_le hS hx δ α γ) (by positivity)
      linarith [abs_sub_le' (abs_add_le' t1 t2) t3]
    have hrho : ∀ ρ : Fin 4,
        |(minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ γ ρ) *
            (-∑ δ : Fin 4, minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone S x δ α β) -
          (minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ β ρ) *
            (-∑ δ : Fin 4, minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone S x δ α γ) +
          (-∑ δ : Fin 4, minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone Q x δ γ ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone S x ρ α β) -
          (-∑ δ : Fin 4, minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ *
              preChristoffelWithin SelfSimilarDoubleCone Q x δ β ρ) *
            (minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone S x ρ α γ)| ≤
          64 * BP * BQ * BS := by
      intro ρ
      have p_ggr : |minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ γ ρ| ≤
          2 * BP := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one γ γ)
          (abs_preChristoffelWithin_le hP hx γ γ ρ) (by norm_num)]
      have p_gbr : |minkowskiMetric γ γ * preChristoffelWithin SelfSimilarDoubleCone P x γ β ρ| ≤
          2 * BP := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one γ γ)
          (abs_preChristoffelWithin_le hP hx γ β ρ) (by norm_num)]
      have s_rab : |minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone S x ρ α β| ≤
          2 * BS := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one ρ ρ)
          (abs_preChristoffelWithin_le hS hx ρ α β) (by norm_num)]
      have s_rag : |minkowskiMetric ρ ρ * preChristoffelWithin SelfSimilarDoubleCone S x ρ α γ| ≤
          2 * BS := by
        linarith [abs_mul_le' (abs_minkowskiMetric_le_one ρ ρ)
          (abs_preChristoffelWithin_le hS hx ρ α γ) (by norm_num)]
      have t1 := abs_mul_le' p_ggr (hg2QS ρ α β) (by positivity)
      have t2 := abs_mul_le' p_gbr (hg2QS ρ α γ) (by positivity)
      have t3 := abs_mul_le' (hg2PQ γ γ ρ) s_rab (by positivity)
      have t4 := abs_mul_le' (hg2PQ γ β ρ) s_rag (by positivity)
      linarith [abs_sub_le' (abs_add_le' (abs_sub_le' t1 t2) t3) t4]
    linarith [abs_add_le' (abs_fin4_sum_le hdelta) (abs_fin4_sum_le hrho)]
  linarith [abs_fin4_sum_le hgamma]

private lemma abs_mat4_mul_le {M N : MetricTensor4} {BM BN : ℝ}
    (hBM0 : 0 ≤ BM)
    (hM : ∀ i j : Fin 4, |M i j| ≤ BM) (hN : ∀ i j : Fin 4, |N i j| ≤ BN)
    (i j : Fin 4) : |(M * N) i j| ≤ 4 * BM * BN := by
  rw [Matrix.mul_apply]
  have h := abs_fin4_sum_le fun k => abs_mul_le' (hM i k) (hN k j) hBM0
  linarith

theorem abs_quarticRicciRemWithin_le
    {K : Spacetime4 → MetricTensor4} {BK : ℝ}
    (hK : BoundedC2WithinOnUnitSlice K BK) (hBK : BK ≤ (1 / 16 : ℝ))
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) (α β : Fin 4) :
    |quarticRicciRemWithin SelfSimilarDoubleCone K x α β| ≤ 3000000000 * BK ^ 4 := by
  have hBK0 : 0 ≤ BK := le_trans (abs_nonneg _) (hK x hx 0 0).1
  let A : MetricTensor4 := (minkowskiMetric + K x)⁻¹
  let H : MetricTensor4 := K x
  let E0 : MetricTensor4 := minkowskiMetric
  let E1 : MetricTensor4 := -(minkowskiMetric * H * minkowskiMetric)
  let Ege2 : MetricTensor4 := A * H * minkowskiMetric * H * minkowskiMetric
  let Ege3 : MetricTensor4 :=
    -(A * H * minkowskiMetric * H * minkowskiMetric * H * minkowskiMetric)
  let D1Mat (σ : Fin 4) : MetricTensor4 :=
    Matrix.of fun μ ν => partialDerivWithin SelfSimilarDoubleCone (fun y => K y μ ν) σ x
  have hA : ∀ i j : Fin 4, |A i j| ≤ 51 := by
    intro i j
    have hdiff : ∀ μ ν : Fin 4,
        |(minkowskiMetric + K x) μ ν - minkowskiMetric μ ν| ≤ (1 / 8 : ℝ) := by
      intro μ ν
      simp only [Matrix.add_apply, add_sub_cancel_left]
      linarith [(hK x hx μ ν).1]
    have hinv := inv_entry_abs_le_of_maxDiff_le_one_eighth (minkowskiMetric + K x) hdiff i j
    dsimp only [A]
    linarith
  have hE0 : ∀ i j : Fin 4, |E0 i j| ≤ 1 := abs_minkowskiMetric_le_one
  have hH : ∀ i j : Fin 4, |H i j| ≤ BK := fun i j => (hK x hx i j).1
  have hD1 : ∀ σ i j : Fin 4, |D1Mat σ i j| ≤ BK := fun σ i j => (hK x hx i j).2.1 σ
  have hE1 : ∀ i j : Fin 4, |E1 i j| ≤ 16 * BK := by
    have p1 : ∀ i j : Fin 4, |(E0 * H) i j| ≤ 4 * BK := fun i j => by
      linarith [abs_mat4_mul_le (by norm_num) hE0 hH i j]
    intro i j
    dsimp only [E1]
    rw [Matrix.neg_apply, abs_neg]
    linarith [abs_mat4_mul_le (by positivity) p1 hE0 i j]
  have hE01 : ∀ i j : Fin 4, |(E0 + E1) i j| ≤ 2 := by
    intro i j
    simp only [Matrix.add_apply]
    linarith [abs_add_le' (hE0 i j) (hE1 i j), hBK]
  have hEge2 : ∀ i j : Fin 4, |Ege2 i j| ≤ 13056 * BK ^ 2 := by
    have p1 : ∀ i j : Fin 4, |(A * H) i j| ≤ 204 * BK := fun i j => by
      linarith [abs_mat4_mul_le (by norm_num) hA hH i j]
    have p2 : ∀ i j : Fin 4, |(A * H * E0) i j| ≤ 816 * BK := fun i j => by
      linarith [abs_mat4_mul_le (by positivity) p1 hE0 i j]
    have p3 : ∀ i j : Fin 4, |(A * H * E0 * H) i j| ≤ 3264 * BK ^ 2 := fun i j => by
      have := abs_mat4_mul_le (by positivity) p2 hH i j
      nlinarith
    intro i j
    dsimp only [Ege2]
    linarith [abs_mat4_mul_le (by positivity) p3 hE0 i j]
  have hEge3 : ∀ i j : Fin 4, |Ege3 i j| ≤ 208896 * BK ^ 3 := by
    have q1 : ∀ i j : Fin 4, |(Ege2 * H) i j| ≤ 52224 * BK ^ 3 := fun i j => by
      have := abs_mat4_mul_le (by positivity) hEge2 hH i j
      nlinarith
    intro i j
    change |-(Ege2 * H * E0) i j| ≤ _
    rw [abs_neg]
    linarith [abs_mat4_mul_le (by positivity) q1 hE0 i j]
  have hRdA : ∀ σ i j : Fin 4,
      |(-(E1 * D1Mat σ * E1 + (E0 + E1) * D1Mat σ * Ege2 + Ege2 * D1Mat σ * A)) i j| ≤
        12000000 * BK ^ 3 := by
    intro σ i j
    have r1a : ∀ p q : Fin 4, |(E1 * D1Mat σ) p q| ≤ 64 * BK ^ 2 := fun p q => by
      have := abs_mat4_mul_le (by positivity) hE1 (hD1 σ) p q; nlinarith
    have r1 : |(E1 * D1Mat σ * E1) i j| ≤ 4096 * BK ^ 3 := by
      have := abs_mat4_mul_le (by positivity) r1a hE1 i j; nlinarith
    have r2a : ∀ p q : Fin 4, |((E0 + E1) * D1Mat σ) p q| ≤ 8 * BK := fun p q => by
      linarith [abs_mat4_mul_le (by norm_num) hE01 (hD1 σ) p q]
    have r2 : |((E0 + E1) * D1Mat σ * Ege2) i j| ≤ 417792 * BK ^ 3 := by
      have := abs_mat4_mul_le (by positivity) r2a hEge2 i j; nlinarith
    have r3a : ∀ p q : Fin 4, |(Ege2 * D1Mat σ) p q| ≤ 52224 * BK ^ 3 := fun p q => by
      have := abs_mat4_mul_le (by positivity) hEge2 (hD1 σ) p q; nlinarith
    have r3 : |(Ege2 * D1Mat σ * A) i j| ≤ 10653696 * BK ^ 3 := by
      linarith [abs_mat4_mul_le (by positivity) r3a hA i j]
    simp only [Matrix.neg_apply, Matrix.add_apply, abs_neg]
    have hpow3 : 0 ≤ BK ^ 3 := pow_nonneg hBK0 3
    linarith [abs_add_le' (abs_add_le' r1 r2) r3]
  have hpre : ∀ δ a b : Fin 4,
      |preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤ 2 * BK :=
    abs_preChristoffelWithin_le hK hx
  have hdpre_diff : ∀ δ a b σ : Fin 4,
      |dPreChristoffelWithin SelfSimilarDoubleCone K x δ a b σ -
        dPreChristoffelWithin SelfSimilarDoubleCone K x δ a σ b| ≤ 4 * BK := fun δ a b σ => by
    linarith [abs_sub_le'
      (abs_dPreChristoffelWithin_le hK hx δ a b σ)
      (abs_dPreChristoffelWithin_le hK hx δ a σ b)]
  have hG1 : ∀ γ a b : Fin 4,
      |∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤ 8 * BK := by
    intro γ a b
    have ht : ∀ δ : Fin 4,
        |E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤ 2 * BK := fun δ => by
      linarith [abs_mul_le' (hE0 γ δ) (hpre δ a b) (by norm_num)]
    linarith [abs_fin4_sum_le ht]
  have hg2 : ∀ γ a b : Fin 4,
      |∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤
        128 * BK ^ 2 := by
    intro γ a b
    have ht : ∀ δ : Fin 4,
        |E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤ 32 * BK ^ 2 := fun δ => by
      have := abs_mul_le' (hE1 γ δ) (hpre δ a b) (by positivity); nlinarith
    linarith [abs_fin4_sum_le ht]
  have hg2_lin : ∀ γ a b : Fin 4,
      |∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤ 8 * BK := by
    intro γ a b
    have := hg2 γ a b
    nlinarith
  have hGge2 : ∀ γ a b : Fin 4,
      |∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤
        104448 * BK ^ 3 := by
    intro γ a b
    have ht : ∀ δ : Fin 4,
        |Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤
          26112 * BK ^ 3 := fun δ => by
      have := abs_mul_le' (hEge2 γ δ) (hpre δ a b) (by positivity); nlinarith
    linarith [abs_fin4_sum_le ht]
  have hChr : ∀ γ a b : Fin 4,
      |∑ δ : Fin 4, A γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤
        408 * BK := by
    intro γ a b
    have ht : ∀ δ : Fin 4,
        |A γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a b| ≤ 102 * BK := fun δ => by
      linarith [abs_mul_le' (hA γ δ) (hpre δ a b) (by norm_num)]
    linarith [abs_fin4_sum_le ht]
  have hpow4 : 0 ≤ BK ^ 4 := pow_nonneg hBK0 4
  simp only [quarticRicciRemWithin, Matrix.of_apply]
  have hgamma : ∀ γ : Fin 4,
      |(∑ δ : Fin 4,
          (Ege3 γ δ *
              (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
                dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) +
            (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 + Ege2 * D1Mat γ * A)) γ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α β -
            (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 + Ege2 * D1Mat β * A)) γ δ *
              preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)) +
        ∑ ρ : Fin 4,
          (((∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
              (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
            ((∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) +
                ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
              (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β) +
            (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ γ ρ) *
              (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α β)) -
          ((∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
              (∑ δ : Fin 4, E1 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
            ((∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) +
                ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
              (∑ δ : Fin 4, Ege2 ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ) +
            (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ β ρ) *
              (∑ δ : Fin 4, A ρ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ α γ)))| ≤
        600000000 * BK ^ 4 := by
    intro γ
    have hdelta : ∀ δ : Fin 4,
        |Ege3 γ δ *
            (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
              dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β) +
          (-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 + Ege2 * D1Mat γ * A)) γ δ *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α β -
          (-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 + Ege2 * D1Mat β * A)) γ δ *
            preChristoffelWithin SelfSimilarDoubleCone K x δ α γ| ≤ 50000000 * BK ^ 4 := by
      intro δ
      have t1 : |Ege3 γ δ *
          (dPreChristoffelWithin SelfSimilarDoubleCone K x δ α β γ -
            dPreChristoffelWithin SelfSimilarDoubleCone K x δ α γ β)| ≤ 835584 * BK ^ 4 := by
        have := abs_mul_le' (hEge3 γ δ) (hdpre_diff δ α β γ) (by positivity); nlinarith
      have t2 : |(-(E1 * D1Mat γ * E1 + (E0 + E1) * D1Mat γ * Ege2 + Ege2 * D1Mat γ * A)) γ δ *
          preChristoffelWithin SelfSimilarDoubleCone K x δ α β| ≤ 24000000 * BK ^ 4 := by
        have := abs_mul_le' (hRdA γ γ δ) (hpre δ α β) (by positivity); nlinarith
      have t3 : |(-(E1 * D1Mat β * E1 + (E0 + E1) * D1Mat β * Ege2 + Ege2 * D1Mat β * A)) γ δ *
          preChristoffelWithin SelfSimilarDoubleCone K x δ α γ| ≤ 24000000 * BK ^ 4 := by
        have := abs_mul_le' (hRdA β γ δ) (hpre δ α γ) (by positivity); nlinarith
      linarith [abs_sub_le' (abs_add_le' t1 t2) t3]
    have hrho_half : ∀ a1 b1 a2 b2 : Fin 4,
        |(∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) *
            (∑ δ : Fin 4, E1 b1 δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a2 b2) +
          ((∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) +
              ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) *
            (∑ δ : Fin 4, Ege2 b1 δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a2 b2) +
          (∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) *
            (∑ δ : Fin 4, A b1 δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a2 b2)| ≤
          45000000 * BK ^ 4 := by
      intro a1 b1 a2 b2
      have u1 : |(∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) *
          (∑ δ : Fin 4, E1 b1 δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a2 b2)| ≤
          16384 * BK ^ 4 := by
        have := abs_mul_le' (hg2 γ a1 b1) (hg2 b1 a2 b2) (by positivity); nlinarith
      have u2a : |(∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) +
          ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1| ≤
          16 * BK := by
        linarith [abs_add_le' (hG1 γ a1 b1) (hg2_lin γ a1 b1)]
      have u2 : |((∑ δ : Fin 4, E0 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) +
            ∑ δ : Fin 4, E1 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) *
          (∑ δ : Fin 4, Ege2 b1 δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a2 b2)| ≤
          1671168 * BK ^ 4 := by
        have := abs_mul_le' u2a (hGge2 b1 a2 b2) (by positivity); nlinarith
      have u3 : |(∑ δ : Fin 4, Ege2 γ δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a1 b1) *
          (∑ δ : Fin 4, A b1 δ * preChristoffelWithin SelfSimilarDoubleCone K x δ a2 b2)| ≤
          42614784 * BK ^ 4 := by
        have := abs_mul_le' (hGge2 γ a1 b1) (hChr b1 a2 b2) (by positivity); nlinarith
      linarith [abs_add_le' (abs_add_le' u1 u2) u3]
    have hrho := fun ρ : Fin 4 =>
      le_trans (abs_sub_le' (hrho_half γ ρ α β) (hrho_half β ρ α γ))
        (by linarith : 45000000 * BK ^ 4 + 45000000 * BK ^ 4 ≤ 90000000 * BK ^ 4)
    linarith [abs_add_le' (abs_fin4_sum_le hdelta) (abs_fin4_sum_le hrho)]
  linarith [abs_fin4_sum_le hgamma]

/-! ## Part 4: Continuity of Curvature Operators, Linearity, and `C⁰(W₁)` Adjoint Functional Bounds -/

private theorem continuousOn_preChristoffelWithin
    {P : Spacetime4 → MetricTensor4}
    (hP : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => P x μ ν) SelfSimilarDoubleCone)
    (δ a b : Fin 4) :
    ContinuousOn (fun x => preChristoffelWithin SelfSimilarDoubleCone P x δ a b)
      SelfSimilarDoubleCone := by
  have h1 : ∀ μ ν σ : Fin 4,
      ContinuousOn (fun x => partialDerivWithin SelfSimilarDoubleCone (fun y => P y μ ν) σ x)
        SelfSimilarDoubleCone :=
    fun μ ν σ => continuousOn_partialDerivWithin_of_contDiffOn (hP μ ν) (by norm_num) σ
  unfold preChristoffelWithin
  exact continuousOn_const.mul (((h1 δ b a).add (h1 δ a b)).sub (h1 a b δ))

private theorem continuousOn_dPreChristoffelWithin
    {P : Spacetime4 → MetricTensor4}
    (hP : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => P x μ ν) SelfSimilarDoubleCone)
    (δ a b σ : Fin 4) :
    ContinuousOn (fun x => dPreChristoffelWithin SelfSimilarDoubleCone P x δ a b σ)
      SelfSimilarDoubleCone := by
  have h2 : ∀ μ ν α β : Fin 4,
      ContinuousOn
        (fun x => partialDerivWithin SelfSimilarDoubleCone
          (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => P y μ ν) α z) β x)
        SelfSimilarDoubleCone :=
    fun μ ν α β => continuousOn_partialDerivWithin_second_of_contDiffOn (hP μ ν) α β
  unfold dPreChristoffelWithin
  exact continuousOn_const.mul (((h2 δ b a σ).add (h2 δ a b σ)).sub (h2 a b δ σ))

theorem continuousOn_quadraticRicciBilinWithin
    {P Q : Spacetime4 → MetricTensor4}
    (hP : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => P x μ ν) SelfSimilarDoubleCone)
    (hQ : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => Q x μ ν) SelfSimilarDoubleCone)
    (α β : Fin 4) :
    ContinuousOn (fun x => quadraticRicciBilinWithin SelfSimilarDoubleCone P Q x α β)
      SelfSimilarDoubleCone := by
  have hP0 := fun μ ν => (hP μ ν).continuousOn
  have hP1 := fun μ ν σ =>
    continuousOn_partialDerivWithin_of_contDiffOn (hP μ ν) (by norm_num) σ
  have hPpre := continuousOn_preChristoffelWithin hP
  have hQpre := continuousOn_preChristoffelWithin hQ
  have hQdpre := continuousOn_dPreChristoffelWithin hQ
  simp only [quadraticRicciBilinWithin, Matrix.of_apply]
  refine continuousOn_finsetSum Finset.univ fun γ _ => ContinuousOn.add ?_ ?_
  · refine continuousOn_finsetSum Finset.univ fun δ _ =>
      ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
    · exact ((continuousOn_const.mul (hP0 γ δ)).mul continuousOn_const).neg.mul
        ((hQdpre δ α β γ).sub (hQdpre δ α γ β))
    · exact ((continuousOn_const.mul (hP1 γ δ γ)).mul continuousOn_const).mul (hQpre δ α β)
    · exact ((continuousOn_const.mul (hP1 γ δ β)).mul continuousOn_const).mul (hQpre δ α γ)
  · refine continuousOn_finsetSum Finset.univ fun ρ _ => ContinuousOn.sub ?_ ?_
    · exact (continuousOn_const.mul (hPpre γ γ ρ)).mul (continuousOn_const.mul (hQpre ρ α β))
    · exact (continuousOn_const.mul (hPpre γ β ρ)).mul (continuousOn_const.mul (hQpre ρ α γ))

theorem continuousOn_quadraticRicciSymWithin
    {P Q : Spacetime4 → MetricTensor4}
    (hP : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => P x μ ν) SelfSimilarDoubleCone)
    (hQ : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => Q x μ ν) SelfSimilarDoubleCone)
    (α β : Fin 4) :
    ContinuousOn (fun x => quadraticRicciSymWithin SelfSimilarDoubleCone P Q x α β)
      SelfSimilarDoubleCone := by
  unfold quadraticRicciSymWithin
  simp only [Matrix.add_apply]
  exact (continuousOn_quadraticRicciBilinWithin hP hQ α β).add
    (continuousOn_quadraticRicciBilinWithin hQ hP α β)

theorem continuousOn_cubicRicciTrilinWithin
    {P Q S : Spacetime4 → MetricTensor4}
    (hP : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => P x μ ν) SelfSimilarDoubleCone)
    (hQ : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => Q x μ ν) SelfSimilarDoubleCone)
    (hS : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => S x μ ν) SelfSimilarDoubleCone)
    (α β : Fin 4) :
    ContinuousOn (fun x => cubicRicciTrilinWithin SelfSimilarDoubleCone P Q S x α β)
      SelfSimilarDoubleCone := by
  have hP0 := fun μ ν => (hP μ ν).continuousOn
  have hQ0 := fun μ ν => (hQ μ ν).continuousOn
  have hP1 := fun μ ν σ =>
    continuousOn_partialDerivWithin_of_contDiffOn (hP μ ν) (by norm_num) σ
  have hQ1 := fun μ ν σ =>
    continuousOn_partialDerivWithin_of_contDiffOn (hQ μ ν) (by norm_num) σ
  have hPpre := continuousOn_preChristoffelWithin hP
  have hQpre := continuousOn_preChristoffelWithin hQ
  have hSpre := continuousOn_preChristoffelWithin hS
  have hSdpre := continuousOn_dPreChristoffelWithin hS
  have hePQ : ∀ γ δ : Fin 4,
      ContinuousOn (fun x => ∑ μ : Fin 4,
        minkowskiMetric γ γ * P x γ μ * minkowskiMetric μ μ * Q x μ δ *
          minkowskiMetric δ δ) SelfSimilarDoubleCone := fun γ δ =>
    continuousOn_finsetSum Finset.univ fun μ _ =>
      ((((continuousOn_const.mul (hP0 γ μ)).mul continuousOn_const).mul (hQ0 μ δ)).mul
        continuousOn_const)
  have hdePQ : ∀ γ δ σ : Fin 4,
      ContinuousOn (fun x => ∑ μ : Fin 4,
        minkowskiMetric γ γ *
          (partialDerivWithin SelfSimilarDoubleCone (fun y => P y γ μ) σ x * Q x μ δ +
            P x γ μ * partialDerivWithin SelfSimilarDoubleCone (fun y => Q y μ δ) σ x) *
          minkowskiMetric μ μ * minkowskiMetric δ δ) SelfSimilarDoubleCone := fun γ δ σ =>
    continuousOn_finsetSum Finset.univ fun μ _ =>
      (((continuousOn_const.mul
        (((hP1 γ μ σ).mul (hQ0 μ δ)).add ((hP0 γ μ).mul (hQ1 μ δ σ)))).mul
        continuousOn_const).mul continuousOn_const)
  have hg2QS : ∀ ρ a b : Fin 4,
      ContinuousOn (fun x => -∑ δ : Fin 4,
        minkowskiMetric ρ ρ * Q x ρ δ * minkowskiMetric δ δ *
          preChristoffelWithin SelfSimilarDoubleCone S x δ a b) SelfSimilarDoubleCone :=
    fun ρ a b => (continuousOn_finsetSum Finset.univ fun δ _ =>
      (((continuousOn_const.mul (hQ0 ρ δ)).mul continuousOn_const).mul (hSpre δ a b))).neg
  have hg2PQ : ∀ γ a b : Fin 4,
      ContinuousOn (fun x => -∑ δ : Fin 4,
        minkowskiMetric γ γ * P x γ δ * minkowskiMetric δ δ *
          preChristoffelWithin SelfSimilarDoubleCone Q x δ a b) SelfSimilarDoubleCone :=
    fun γ a b => (continuousOn_finsetSum Finset.univ fun δ _ =>
      (((continuousOn_const.mul (hP0 γ δ)).mul continuousOn_const).mul (hQpre δ a b))).neg
  simp only [cubicRicciTrilinWithin, Matrix.of_apply]
  refine continuousOn_finsetSum Finset.univ fun γ _ => ContinuousOn.add ?_ ?_
  · refine continuousOn_finsetSum Finset.univ fun δ _ =>
      ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · exact (hePQ γ δ).mul ((hSdpre δ α β γ).sub (hSdpre δ α γ β))
    · exact (hdePQ γ δ γ).mul (hSpre δ α β)
    · exact (hdePQ γ δ β).mul (hSpre δ α γ)
  · refine continuousOn_finsetSum Finset.univ fun ρ _ =>
      ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_) ?_
    · exact (continuousOn_const.mul (hPpre γ γ ρ)).mul (hg2QS ρ α β)
    · exact (continuousOn_const.mul (hPpre γ β ρ)).mul (hg2QS ρ α γ)
    · exact (hg2PQ γ γ ρ).mul (continuousOn_const.mul (hSpre ρ α β))
    · exact (hg2PQ γ β ρ).mul (continuousOn_const.mul (hSpre ρ α γ))

theorem continuousOn_cubicRicciWithin
    {P : Spacetime4 → MetricTensor4}
    (hP : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => P x μ ν) SelfSimilarDoubleCone)
    (α β : Fin 4) :
    ContinuousOn (fun x => cubicRicciWithin SelfSimilarDoubleCone P x α β)
      SelfSimilarDoubleCone :=
  continuousOn_cubicRicciTrilinWithin hP hP hP α β

private lemma bilinearEval_linear (c₁ c₂ : ℝ) (M₁ M₂ : MetricTensor4) (v w : Spacetime4) :
    bilinearEval (c₁ • M₁ + c₂ • M₂) v w =
      c₁ * bilinearEval M₁ v w + c₂ * bilinearEval M₂ v w := by
  unfold bilinearEval
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  ring

private lemma polarBulkDiffFn_linear (c₁ c₂ : ℝ)
    (A₁ A₂ B₁ B₂ : Spacetime4 → MetricTensor4) (s u φ : ℝ) :
    polarBulkDiffFn (fun x => c₁ • A₁ x + c₂ • A₂ x)
        (fun x => c₁ • B₁ x + c₂ • B₂ x) s u φ =
      c₁ * polarBulkDiffFn A₁ B₁ s u φ + c₂ * polarBulkDiffFn A₂ B₂ s u φ := by
  unfold polarBulkDiffFn
  dsimp only []
  simp only [bilinearEval_linear, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma polarBdTermFn_linear (c₁ c₂ : ℝ)
    (A₁ A₂ B₁ B₂ : Spacetime4 → MetricTensor4) (s u φ : ℝ) :
    polarBdTermFn (fun x => c₁ • A₁ x + c₂ • A₂ x)
        (fun x => c₁ • B₁ x + c₂ • B₂ x) s u φ =
      c₁ * polarBdTermFn A₁ B₁ s u φ + c₂ * polarBdTermFn A₂ B₂ s u φ := by
  unfold polarBdTermFn
  dsimp only []
  simp only [bilinearEval_linear, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma sphereAvg_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (s : ℝ) :
    sphereAvg (fun t u φ => c * F t u φ) s = c * sphereAvg F s :=
  sphereAvg_s_mul (fun _ => c) F s

private lemma integral_sphereAvg_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ) :
    (∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ => c * F t u φ) s) =
      c * ∫ s in (-1 : ℝ)..1, sphereAvg F s := by
  simp_rw [sphereAvg_const_mul]
  exact intervalIntegral.integral_const_mul c (sphereAvg F)

theorem polarAdjointMIBP_sub_axialLambdaIBP_linear
    (c₁ c₂ : ℝ) {A₁ A₂ B₁ B₂ : Spacetime4 → MetricTensor4}
    (hA₁ : ∀ α β : Fin 4, ContinuousOn (fun x => A₁ x α β) SelfSimilarDoubleCone)
    (hA₂ : ∀ α β : Fin 4, ContinuousOn (fun x => A₂ x α β) SelfSimilarDoubleCone)
    (hB₁ : ∀ α β : Fin 4, ContinuousOn (fun x => B₁ x α β) SelfSimilarDoubleCone)
    (hB₂ : ∀ α β : Fin 4, ContinuousOn (fun x => B₂ x α β) SelfSimilarDoubleCone) :
    polarAdjointMIBP (fun x => c₁ • A₁ x + c₂ • A₂ x) -
        axialLambdaIBP (fun x => c₁ • B₁ x + c₂ • B₂ x) =
      c₁ * (polarAdjointMIBP A₁ - axialLambdaIBP B₁) +
        c₂ * (polarAdjointMIBP A₂ - axialLambdaIBP B₂) := by
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hAC : ∀ α β : Fin 4,
      ContinuousOn (fun x => (c₁ • A₁ x + c₂ • A₂ x) α β) SelfSimilarDoubleCone := fun α β => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (continuousOn_const.mul (hA₁ α β)).add (continuousOn_const.mul (hA₂ α β))
  have hBC : ∀ α β : Fin 4,
      ContinuousOn (fun x => (c₁ • B₁ x + c₂ • B₂ x) α β) SelfSimilarDoubleCone := fun α β => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (continuousOn_const.mul (hB₁ α β)).add (continuousOn_const.mul (hB₂ α β))
  obtain ⟨hBulk1, hBd1, hEq1⟩ := polarAdjointMIBP_sub_axialLambdaIBP_eq hA₁ hB₁
  obtain ⟨hBulk2, hBd2, hEq2⟩ := polarAdjointMIBP_sub_axialLambdaIBP_eq hA₂ hB₂
  obtain ⟨_, _, hEqC⟩ := polarAdjointMIBP_sub_axialLambdaIBP_eq hAC hBC
  have hBulk_lin : polarBulkDiffFn (fun x => c₁ • A₁ x + c₂ • A₂ x)
      (fun x => c₁ • B₁ x + c₂ • B₂ x) =
      fun s u φ => c₁ * polarBulkDiffFn A₁ B₁ s u φ + c₂ * polarBulkDiffFn A₂ B₂ s u φ := by
    funext s u φ; exact polarBulkDiffFn_linear c₁ c₂ A₁ A₂ B₁ B₂ s u φ
  have hBd_lin : polarBdTermFn (fun x => c₁ • A₁ x + c₂ • A₂ x)
      (fun x => c₁ • B₁ x + c₂ • B₂ x) =
      fun s u φ => c₁ * polarBdTermFn A₁ B₁ s u φ + c₂ * polarBdTermFn A₂ B₂ s u φ := by
    funext s u φ; exact polarBdTermFn_linear c₁ c₂ A₁ A₂ B₁ B₂ s u φ
  rw [hEqC, hEq1, hEq2, hBulk_lin, hBd_lin]
  rw [← integral_sphereAvg_add ((ContOnCube.const c₁).mul hBulk1)
        ((ContOnCube.const c₂).mul hBulk2),
      integral_sphereAvg_const_mul, integral_sphereAvg_const_mul,
      ((ContOnCube.const c₁).mul hBd1).sphereAvg_add ((ContOnCube.const c₂).mul hBd2) h1_mem,
      ((ContOnCube.const c₁).mul hBd1).sphereAvg_add ((ContOnCube.const c₂).mul hBd2) hm1_mem,
      sphereAvg_const_mul, sphereAvg_const_mul, sphereAvg_const_mul, sphereAvg_const_mul]
  ring

theorem polarAdjointMIBP_linear
    (c₁ c₂ : ℝ) {A₁ A₂ : Spacetime4 → MetricTensor4}
    (hA₁ : ∀ α β : Fin 4, ContinuousOn (fun x => A₁ x α β) SelfSimilarDoubleCone)
    (hA₂ : ∀ α β : Fin 4, ContinuousOn (fun x => A₂ x α β) SelfSimilarDoubleCone) :
    polarAdjointMIBP (fun x => c₁ • A₁ x + c₂ • A₂ x) =
      c₁ * polarAdjointMIBP A₁ + c₂ * polarAdjointMIBP A₂ := by
  have h0 : ∀ α β : Fin 4, ContinuousOn (fun _ : Spacetime4 => (0 : MetricTensor4) α β)
      SelfSimilarDoubleCone := fun _ _ => continuousOn_const
  have h := polarAdjointMIBP_sub_axialLambdaIBP_linear c₁ c₂ hA₁ hA₂ h0 h0
  have hz : (fun _ : Spacetime4 => c₁ • (0 : MetricTensor4) + c₂ • 0) = fun _ => 0 := by
    funext _; simp
  rw [hz, axialLambdaIBP_zero] at h
  linarith

theorem axialLambdaIBP_linear
    (c₁ c₂ : ℝ) {B₁ B₂ : Spacetime4 → MetricTensor4}
    (hB₁ : ∀ α β : Fin 4, ContinuousOn (fun x => B₁ x α β) SelfSimilarDoubleCone)
    (hB₂ : ∀ α β : Fin 4, ContinuousOn (fun x => B₂ x α β) SelfSimilarDoubleCone) :
    axialLambdaIBP (fun x => c₁ • B₁ x + c₂ • B₂ x) =
      c₁ * axialLambdaIBP B₁ + c₂ * axialLambdaIBP B₂ := by
  have h0 : ∀ α β : Fin 4, ContinuousOn (fun _ : Spacetime4 => (0 : MetricTensor4) α β)
      SelfSimilarDoubleCone := fun _ _ => continuousOn_const
  have h := polarAdjointMIBP_sub_axialLambdaIBP_linear c₁ c₂ h0 h0 hB₁ hB₂
  have hz : (fun _ : Spacetime4 => c₁ • (0 : MetricTensor4) + c₂ • 0) = fun _ => 0 := by
    funext _; simp
  rw [hz, polarAdjointMIBP_zero] at h
  linarith

private theorem abs_intervalIntegral_le_of_continuousOn
    {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hB : ∀ t ∈ Set.Icc a b, |f t| ≤ B) :
    |∫ t in a..b, f t| ≤ (b - a) * B := by
  have hint : IntervalIntegrable f volume a b :=
    intervalIntegrable_of_continuousOn_Icc hab hf
  have hc1 : IntervalIntegrable (fun _ : ℝ => B) volume a b := intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun _ : ℝ => -B) volume a b := intervalIntegrable_const
  have hup : (∫ t in a..b, f t) ≤ ∫ _ in a..b, B :=
    intervalIntegral.integral_mono_on hab hint hc1 fun t ht => (abs_le.mp (hB t ht)).2
  have hlo : (∫ _ in a..b, -B) ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_mono_on hab hc2 hint fun t ht => (abs_le.mp (hB t ht)).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hup hlo
  rw [abs_le]
  constructor <;> linarith

private theorem abs_sphereAvg_le_of_contOnCube
    {F : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hF : ContOnCube F)
    (hB : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ∀ φ ∈ Set.Icc 0 (2 * Real.pi), |F s u φ| ≤ B)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    |sphereAvg F s| ≤ 2 * B := by
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have haz_cont : ContinuousOn (fun u : ℝ => azimuthalAvg (fun φ => F s u φ))
      (Set.Icc (-1 : ℝ) 1) := by
    have hm : Continuous (fun u : ℝ => ((s, u) : ℝ × ℝ)) :=
      continuous_const.prodMk continuous_id
    exact hF.continuousOn_azimuthalAvg.comp hm.continuousOn fun u hu => ⟨hs, hu⟩
  have haz_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |azimuthalAvg (fun φ => F s u φ)| ≤ B := by
    intro u hu
    have hphi := abs_intervalIntegral_le_of_continuousOn hle_phi
      (hF.continuousOn_phi hs hu) (fun φ hφ => hB s hs u hu φ hφ)
    unfold azimuthalAvg
    rw [abs_mul, abs_of_pos (by positivity)]
    have hpi : (2 : ℝ) * Real.pi > 0 := by positivity
    rw [one_div, inv_mul_le_iff₀ hpi]
    linarith
  have hu_int := abs_intervalIntegral_le_of_continuousOn hle_u haz_cont haz_le
  unfold sphereAvg
  linarith

private lemma unitRadiusEmbed_mem_unitSlice {s u : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    unitRadiusEmbed s u φ ∈ UnitRadiusDoubleConeSlice :=
  ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩

private lemma abs_bilinearEval_le_of_unit_vecs
    {M : MetricTensor4} {B : ℝ} (hB0 : 0 ≤ B)
    (hM : ∀ α β : Fin 4, |M α β| ≤ B)
    {v w : Spacetime4} (hv : ∀ α : Fin 4, |v α| ≤ 1) (hw : ∀ β : Fin 4, |w β| ≤ 1) :
    |bilinearEval M v w| ≤ 16 * B := by
  unfold bilinearEval
  have hrow : ∀ μ : Fin 4, |∑ ν : Fin 4, v μ * M μ ν * w ν| ≤ 4 * B := by
    intro μ
    have hcol : ∀ ν : Fin 4, |v μ * M μ ν * w ν| ≤ B := fun ν => by
      have p1 := abs_mul_le' (hv μ) (hM μ ν) (by norm_num)
      have p2 := abs_mul_le' p1 (hw ν) (by linarith)
      linarith
    exact abs_fin4_sum_le hcol
  linarith [abs_fin4_sum_le hrow]

theorem abs_polarAdjointMIBP_sub_axialLambdaIBP_le
    {R₁ R₂ : Spacetime4 → MetricTensor4} {M₁ M₂ : ℝ}
    (hR₁ : ∀ α β : Fin 4, ContinuousOn (fun x => R₁ x α β) SelfSimilarDoubleCone)
    (hR₂ : ∀ α β : Fin 4, ContinuousOn (fun x => R₂ x α β) SelfSimilarDoubleCone)
    (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hB₁ : ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ α β : Fin 4, |R₁ x α β| ≤ M₁)
    (hB₂ : ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ α β : Fin 4, |R₂ x α β| ≤ M₂) :
    |polarAdjointMIBP R₁ - axialLambdaIBP R₂| ≤ 12000 * M₁ + 220 * M₂ := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨hBulk, hBd, hEq⟩ := polarAdjointMIBP_sub_axialLambdaIBP_eq hR₁ hR₂
  have hPt : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      |polarBulkDiffFn R₁ R₂ s u φ| ≤ 2620 * M₁ + 50 * M₂ ∧
      |polarBdTermFn R₁ R₂ s u φ| ≤ 102 * M₁ + 5 * M₂ := by
    intro s hs u hu φ
    let x := unitRadiusEmbed s u φ
    have hx : x ∈ UnitRadiusDoubleConeSlice := unitRadiusEmbed_mem_unitSlice hs hu φ
    have hc : ∀ α : Fin 4, |x α| ≤ 1 := abs_coord_le_one_of_mem_unitSlice hx
    have hs_abs : |s| ≤ 1 := abs_le.mpr hs
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hs2 : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 := ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    have hs4 : 0 ≤ s ^ 4 ∧ s ^ 4 ≤ 1 := ⟨by positivity, by nlinarith [hs2.1, hs2.2]⟩
    have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩
    have hu4 : 0 ≤ u ^ 4 ∧ u ^ 4 ≤ 1 := ⟨by positivity, by nlinarith [hu2.1, hu2.2]⟩
    have hP2s : |legendreP2 s| ≤ 2 := by
      unfold legendreP2; rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2]
    have hP2u : |legendreP2 u| ≤ 2 := by
      unfold legendreP2; rw [abs_le]; constructor <;> linarith [hu2.1, hu2.2]
    have hP4u : |legendreP4 u| ≤ 9 := by
      unfold legendreP4; rw [abs_le]; constructor <;> linarith [hu2.1, hu2.2, hu4.1, hu4.2]
    have het : ∀ α : Fin 4, |(![1, 0, 0, 0] : Spacetime4) α| ≤ 1 := by
      intro α; fin_cases α <;> norm_num
    have her : ∀ α : Fin 4, |(![0, x 1, x 2, x 3] : Spacetime4) α| ≤ 1 := by
      intro α; fin_cases α <;> simp [hc]
    have hdu : ∀ α : Fin 4, |(![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] : Spacetime4) α| ≤ 1 := by
      intro α; fin_cases α
      · norm_num
      · dsimp; rw [abs_mul, abs_neg]
        calc |x 3| * |x 1| ≤ 1 * 1 := mul_le_mul (hc 3) (hc 1) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · dsimp; rw [abs_mul, abs_neg]
        calc |x 3| * |x 2| ≤ 1 * 1 := mul_le_mul (hc 3) (hc 2) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · dsimp
        have hx3 : x 3 = u := rfl
        rw [hx3, abs_le]; constructor <;> linarith [hu2.1, hu2.2]
    have heph : ∀ α : Fin 4, |azimuthalKillingVec x α| ≤ 1 := by
      intro α; fin_cases α <;> simp [azimuthalKillingVec, hc]
    have hb00 := abs_bilinearEval_le_of_unit_vecs hM₁0 (hB₁ x hx) het het
    have hb01 := abs_bilinearEval_le_of_unit_vecs hM₁0 (hB₁ x hx) het her
    have hb11 := abs_bilinearEval_le_of_unit_vecs hM₁0 (hB₁ x hx) her her
    have hbTr : |(R₁ x 1 1 + R₁ x 2 2 + R₁ x 3 3) -
        bilinearEval (R₁ x) ![0, x 1, x 2, x 3] ![0, x 1, x 2, x 3]| ≤ 19 * M₁ := by
      linarith [abs_sub_le'
        (abs_add_le' (abs_add_le' (hB₁ x hx 1 1) (hB₁ x hx 2 2)) (hB₁ x hx 3 3)) hb11]
    have hbTF : |bilinearEval (R₁ x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
          ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] -
        bilinearEval (R₁ x) (azimuthalKillingVec x) (azimuthalKillingVec x)| ≤ 32 * M₁ := by
      linarith [abs_sub_le'
        (abs_bilinearEval_le_of_unit_vecs hM₁0 (hB₁ x hx) hdu hdu)
        (abs_bilinearEval_le_of_unit_vecs hM₁0 (hB₁ x hx) heph heph)]
    have hg13 := abs_bilinearEval_le_of_unit_vecs hM₂0 (hB₂ x hx) her heph
    have hg23 := abs_bilinearEval_le_of_unit_vecs hM₂0 (hB₂ x hx) hdu heph
    have hw1 : |-(3 * s ^ 2 - 5) / 16 +
        (-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * legendreP2 u +
        ((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * legendreP4 u| ≤ 20 := by
      have c1 : |-(3 * s ^ 2 - 5) / 16| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2]
      have c2a : |-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith [hs2.1, hs2.2]
      have c3a : |(10 * s ^ 4 + 63 * s ^ 2 - 89) / 560| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      linarith [abs_add_le' (abs_add_le' c1 (abs_mul_le' c2a hP2u (by norm_num)))
        (abs_mul_le' c3a hP4u (by norm_num))]
    have hw2 : |s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8 +
        (-5 * s * (5 * s ^ 2 - 1) / 7) * legendreP2 u +
        (s * (5 * s ^ 2 + 6) / 70) * legendreP4 u| ≤ 20 := by
      have c1 : |s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8| ≤ 2 := by
        have d1 : |(3 * s ^ 4 - 8 * s ^ 2 + 11) / 8| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
        rw [mul_div_assoc]; linarith [abs_mul_le' hs_abs d1 (by norm_num)]
      have c2a : |-5 * s * (5 * s ^ 2 - 1) / 7| ≤ 4 := by
        have d1 : |(-5 : ℝ) * s| ≤ 5 := by rw [abs_mul]; norm_num; linarith
        have d2 : |(5 * s ^ 2 - 1) / 7| ≤ 4 / 7 := by
          rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2]
        rw [mul_div_assoc]; linarith [abs_mul_le' d1 d2 (by norm_num)]
      have c3a : |s * (5 * s ^ 2 + 6) / 70| ≤ 1 := by
        have d1 : |(5 * s ^ 2 + 6) / 70| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2]
        rw [mul_div_assoc]; linarith [abs_mul_le' hs_abs d1 (by norm_num)]
      linarith [abs_add_le' (abs_add_le' c1 (abs_mul_le' c2a hP2u (by norm_num)))
        (abs_mul_le' c3a hP4u (by norm_num))]
    have hw3 : |-(3 * s ^ 2 - 13) / 16 +
        (-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * legendreP2 u +
        (-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * legendreP4 u| ≤ 20 := by
      have c1 : |-(3 * s ^ 2 - 13) / 16| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2]
      have c2a : |-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      have c3a : |-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      linarith [abs_add_le' (abs_add_le' c1 (abs_mul_le' c2a hP2u (by norm_num)))
        (abs_mul_le' c3a hP4u (by norm_num))]
    have hw4 : |3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16 +
        (5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * legendreP2 u +
        (-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * legendreP4 u| ≤ 20 := by
      have c1 : |3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      have c2a : |5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      have c3a : |-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      linarith [abs_add_le' (abs_add_le' c1 (abs_mul_le' c2a hP2u (by norm_num)))
        (abs_mul_le' c3a hP4u (by norm_num))]
    have hw5 : |(5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (-3 / 2 : ℝ) +
        ((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)| ≤ 40 := by
      have c1 : |(5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (-3 / 2 : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      have c2a : |((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * (-15 / 4 : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2, hs4.1, hs4.2]
      have c2b : |7 * u ^ 2 - 1| ≤ 8 := by
        rw [abs_le]; constructor <;> linarith [hu2.1, hu2.2]
      linarith [abs_add_le' c1 (abs_mul_le' c2a c2b (by norm_num))]
    have hwl1 : |legendreP2 s * ((5 / 12 : ℝ) * (-3 * u) *
        bilinearEval (R₂ x) ![0, x 1, x 2, x 3] (azimuthalKillingVec x))| ≤ 40 * M₂ := by
      have c1 : |(5 / 12 : ℝ) * (-3 * u)| ≤ 5 / 4 := by
        have : (5 / 12 : ℝ) * (-3 * u) = (-5 / 4 : ℝ) * u := by ring
        rw [this, abs_mul]; norm_num; exact hu_abs
      have c2 := abs_mul_le' c1 hg13 (by norm_num)
      linarith [abs_mul_le' hP2s c2 (by norm_num)]
    have hwl2 : |((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * ((5 / 48 : ℝ) * 3 *
        bilinearEval (R₂ x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
          (azimuthalKillingVec x))| ≤ 10 * M₂ := by
      have c1 : |(9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s| ≤ 2 := by
        unfold legendreP2; rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2]
      have c2 : |(5 / 48 : ℝ) * 3 *
          bilinearEval (R₂ x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
            (azimuthalKillingVec x)| ≤ 5 * M₂ := by
        have h516 : |(5 / 48 : ℝ) * 3| = 5 / 16 := by norm_num
        rw [abs_mul, h516]; linarith only [hg23]
      linarith [abs_mul_le' c1 c2 (by norm_num)]
    have hwbd1 : |(5 / 21 : ℝ) * legendreP2 u - (33 / 560 : ℝ) * legendreP4 u| ≤ 2 := by
      have c1 : |(5 / 21 : ℝ) * legendreP2 u| ≤ 10 / 21 := by
        rw [abs_mul]; norm_num; linarith
      have c2 : |(33 / 560 : ℝ) * legendreP4 u| ≤ 297 / 560 := by
        rw [abs_mul]; norm_num; linarith
      linarith [abs_sub_le' c1 c2]
    have hwbd2 : |(-5 / 42 : ℝ) * (-3 / 2 : ℝ) +
        (11 / 1680 : ℝ) * (-15 / 4 : ℝ) * (7 * u ^ 2 - 1)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hu2.1, hu2.2]
    refine ⟨?_, ?_⟩
    · unfold polarBulkDiffFn; dsimp only [x]
      have m1 := abs_mul_le' hw1 hb00 (by norm_num)
      have m2 := abs_mul_le' hw2 hb01 (by norm_num)
      have m3 := abs_mul_le' hw3 hb11 (by norm_num)
      have m4 := abs_mul_le' hw4 hbTr (by norm_num)
      have m5 := abs_mul_le' hw5 hbTF (by norm_num)
      linarith [abs_sub_le'
        (abs_add_le' (abs_add_le' (abs_add_le' (abs_add_le' m1 m2) m3) m4) m5)
        (abs_add_le' hwl1 hwl2)]
    · unfold polarBdTermFn; dsimp only [x]
      have b1 := abs_mul_le' hwbd1 hbTr (by norm_num)
      have b2 := abs_mul_le' hwbd2 hbTF (by norm_num)
      have b3 : |(5 / 48 : ℝ) * 3 *
          bilinearEval (R₂ x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
            (azimuthalKillingVec x)| ≤ 5 * M₂ := by
        have h516 : |(5 / 48 : ℝ) * 3| = 5 / 16 := by norm_num
        rw [abs_mul, h516]; linarith only [hg23]
      linarith [abs_add_le' (abs_add_le' b1 b2) b3]
  have hSphBulk : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |sphereAvg (polarBulkDiffFn R₁ R₂) s| ≤ 2 * (2620 * M₁ + 50 * M₂) :=
    fun s hs => abs_sphereAvg_le_of_contOnCube hBulk (fun t ht u hu φ _ => (hPt t ht u hu φ).1) hs
  have hIntBulk := abs_intervalIntegral_le_of_continuousOn hle
    hBulk.continuousOn_sphereAvg hSphBulk
  have hSphBd1 := abs_sphereAvg_le_of_contOnCube hBd
    (fun t ht u hu φ _ => (hPt t ht u hu φ).2) h1_mem
  have hSphBdm1 := abs_sphereAvg_le_of_contOnCube hBd
    (fun t ht u hu φ _ => (hPt t ht u hu φ).2) hm1_mem
  rw [hEq]
  linarith [abs_add_le' (abs_add_le' hIntBulk hSphBd1) hSphBdm1]

/-! ## Part 5: Headline Quantitative Finite-`ε` Bi-Cone Non-Existence Theorems -/

private lemma boundedC2WithinOnUnitSlice_add_smul
    (ε : ℝ) {F Z : Spacetime4 → MetricTensor4} {BF BZ : ℝ}
    (hFC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => F y μ ν) SelfSimilarDoubleCone)
    (hZC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ ν) SelfSimilarDoubleCone)
    (hFB : BoundedC2WithinOnUnitSlice F BF)
    (hZB : BoundedC2WithinOnUnitSlice Z BZ) :
    BoundedC2WithinOnUnitSlice (fun y => ε • F y + Z y) (|ε| * BF + BZ) := by
  intro x hx μ ν
  have hx_cone : x ∈ SelfSimilarDoubleCone := unitSlice_subset_cone hx
  have hBF0 : 0 ≤ BF := le_trans (abs_nonneg _) (hFB x hx 0 0).1
  have hpd1 : ∀ y ∈ SelfSimilarDoubleCone, ∀ α : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun w => (ε • F w + Z w) μ ν) α y =
        ε * partialDerivWithin SelfSimilarDoubleCone (fun w => F w μ ν) α y +
          partialDerivWithin SelfSimilarDoubleCone (fun w => Z w μ ν) α y := by
    intro y hy α
    change partialDerivWithin SelfSimilarDoubleCone (fun w => ε * F w μ ν + Z w μ ν) α y = _
    have hdF := (hFC2 μ ν y hy).differentiableWithinAt (by norm_num)
    have hdZ := (hZC2 μ ν y hy).differentiableWithinAt (by norm_num)
    rw [partialDerivWithin_cone_add hy (hdF.const_mul ε) hdZ α,
      partialDerivWithin_cone_const_mul ε hy hdF α]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have t1 : |ε * F x μ ν| ≤ |ε| * BF := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hFB x hx μ ν).1 (abs_nonneg ε)
    exact abs_add_le' t1 (hZB x hx μ ν).1
  · intro α
    rw [hpd1 x hx_cone α]
    have t1 : |ε * partialDerivWithin SelfSimilarDoubleCone (fun w => F w μ ν) α x| ≤ |ε| * BF := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hFB x hx μ ν).2.1 α) (abs_nonneg ε)
    exact abs_add_le' t1 ((hZB x hx μ ν).2.1 α)
  · intro α β
    have heq : Set.EqOn
        (fun z => partialDerivWithin SelfSimilarDoubleCone (fun w => (ε • F w + Z w) μ ν) α z)
        (fun z => ε * partialDerivWithin SelfSimilarDoubleCone (fun w => F w μ ν) α z +
          partialDerivWithin SelfSimilarDoubleCone (fun w => Z w μ ν) α z)
        SelfSimilarDoubleCone := fun z hz => hpd1 z hz α
    have hdF1 := ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two (hFC2 μ ν) α) x hx_cone).differentiableWithinAt
      (by norm_num)
    have hdZ1 := ((contDiffOn_one_partialDerivWithin_of_contDiffOn_two (hZC2 μ ν) α) x hx_cone).differentiableWithinAt
      (by norm_num)
    rw [partialDerivWithin, fderivWithin_congr heq (heq hx_cone), ← partialDerivWithin,
      partialDerivWithin_cone_add hx_cone (hdF1.const_mul ε) hdZ1 β,
      partialDerivWithin_cone_const_mul ε hx_cone hdF1 β]
    have t1 : |ε * partialDerivWithin SelfSimilarDoubleCone
        (fun z => partialDerivWithin SelfSimilarDoubleCone (fun w => F w μ ν) α z) β x| ≤
        |ε| * BF := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hFB x hx μ ν).2.2 α β) (abs_nonneg ε)
    exact abs_add_le' t1 ((hZB x hx μ ν).2.2 α β)

/-- **Main Theorem 1 (`BiConeFeffermanGrahamFiniteEpsObstruction`)**:
Quantitative finite-`ε` bi-cone non-existence for 4D self-similar Einstein vacuum spacetimes.
With explicit rational constants `δ_star = 1 / 10000` and `ε_star = 1 / 10 ^ 60`, for every
`0 < |ε| < ε_star`, **no** `C²` `(1, 3)`-Lorentzian homothetic self-similar 4D Einstein vacuum
metric `g` on `SelfSimilarDoubleCone` can lie within domain-intrinsic `C²(UnitRadiusDoubleConeSlice)`
distance `δ_star * |ε| ^ (3 / 2)` of `minkowskiMetric + ε • fgAxialQuadrupoleWave`. -/
theorem biConeFeffermanGrahamFiniteEpsObstruction :
    BiConeFeffermanGrahamFiniteEpsObstruction := by
  refine ⟨(1 / 10000 : ℝ), (1 / 10 ^ 60 : ℝ), by norm_num, by norm_num, ?_⟩
  intro ε hε_pos hε_lt g hgC2 hgVac hZ_bound
  let F := fgAxialQuadrupoleWave
  let Z : Spacetime4 → MetricTensor4 :=
    fun x => g x - (minkowskiMetric + ε • F x)
  let K : Spacetime4 → MetricTensor4 := fun x => ε • F x + Z x
  have hg_eq : (fun x => minkowskiMetric + K x) = g := by
    funext x; ext μ ν
    simp only [K, Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hFC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => F x μ ν) SelfSimilarDoubleCone :=
    contDiffOn_fgAxialQuadrupoleWave
  have hZC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => Z x μ ν) SelfSimilarDoubleCone := by
    intro μ ν
    change ContDiffOn ℝ 2 (fun x => g x μ ν - (minkowskiMetric μ ν + ε * F x μ ν))
      SelfSimilarDoubleCone
    exact (hgC2 μ ν).sub (contDiffOn_const.add ((hFC2 μ ν).const_smul ε))
  have hKC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => K x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => ((hFC2 μ ν).const_smul ε).add (hZC2 μ ν)
  have hZsym : ∀ x ∈ SelfSimilarDoubleCone, (Z x).IsSymm := by
    intro x hx
    ext μ ν
    have hg_sym := congr_fun (congr_fun (hgVac x hx).1.1 μ) ν
    have hm_sym := congr_fun (congr_fun minkowskiMetric_isSymm μ) ν
    have hf_sym := congr_fun (congr_fun (fgAxialQuadrupoleWave_isSymm x) μ) ν
    simp only [Z, F, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at hg_sym hm_sym hf_sym ⊢
    rw [hg_sym, hm_sym, hf_sym]
  have hZhom : ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec Z x = (2 : ℝ) • Z x := by
    intro x hx
    have hud := uniqueDiffOn_selfSimilarDoubleCone x hx
    ext μ ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ hud]
    have hg_hom := congr_fun (congr_fun (hgVac x hx).2.1 μ) ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ hud] at hg_hom
    have hf_hom := congr_fun (congr_fun (lieDerivMetricWithin_fgAxialQuadrupoleWave hx) μ) ν
    rw [lieDerivMetricWithin_homotheticVec_apply _ hud] at hf_hom
    simp only [Matrix.smul_apply, smul_eq_mul] at hg_hom hf_hom ⊢
    have hpdZ : ∀ α : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (fun y => Z y μ ν) α x =
          partialDerivWithin SelfSimilarDoubleCone (fun y => g y μ ν) α x -
            ε * partialDerivWithin SelfSimilarDoubleCone (fun y => F y μ ν) α x := by
      intro α
      change partialDerivWithin SelfSimilarDoubleCone
        (fun y => g y μ ν - (minkowskiMetric μ ν + ε * F y μ ν)) α x = _
      have hdg := (hgC2 μ ν x hx).differentiableWithinAt (by norm_num)
      have hdf := (hFC2 μ ν x hx).differentiableWithinAt (by norm_num)
      rw [partialDerivWithin_cone_sub hx hdg
          ((differentiableWithinAt_const _).fun_add (hdf.const_mul ε)) α,
        partialDerivWithin_cone_add hx (differentiableWithinAt_const _) (hdf.const_mul ε) α,
        partialDerivWithin_const, zero_add,
        partialDerivWithin_cone_const_mul ε hx hdf α]
    simp only [hpdZ, Fin.sum_univ_four] at hg_hom hf_hom ⊢
    dsimp only [Z, F, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hg_hom - ε * hf_hom
  -- Rpow / algebraic scale bounds on a = |ε|
  let a : ℝ := |ε|
  have ha_pos : 0 < a := hε_pos
  have ha_le : a ≤ (1 / 10 ^ 60 : ℝ) := le_of_lt hε_lt
  let s_half : ℝ := a ^ ((1 : ℝ) / 2)
  have hs_nonneg : 0 ≤ s_half := Real.rpow_nonneg (le_of_lt ha_pos) _
  have hs_sq : s_half ^ 2 = a := by
    dsimp only [s_half]
    rw [← Real.rpow_natCast s_half 2]
    dsimp only [s_half]
    rw [← Real.rpow_mul (le_of_lt ha_pos)]
    norm_num
  have hs_le : s_half ≤ (1 / 10 ^ 30 : ℝ) := by
    have hsq_le : s_half ^ 2 ≤ (1 / 10 ^ 30 : ℝ) ^ 2 := by
      rw [hs_sq]; linarith only [ha_le]
    nlinarith only [hs_nonneg, hsq_le]
  have hrpow32 : a ^ ((3 : ℝ) / 2) = a * s_half := by
    have hsplit : ((3 : ℝ) / 2) = (1 : ℝ) + ((1 : ℝ) / 2) := by norm_num
    rw [hsplit, Real.rpow_add ha_pos, Real.rpow_one]
  let BZ : ℝ := (1 / 10000 : ℝ) * a ^ ((3 : ℝ) / 2)
  have hZB : BoundedC2WithinOnUnitSlice Z BZ := hZ_bound
  have hBZ_eq : BZ = (1 / 10000 : ℝ) * a * s_half := by
    dsimp only [BZ]; rw [hrpow32]; ring
  have hBZ0 : 0 ≤ BZ := by
    rw [hBZ_eq]; positivity
  have hBZ_sq : BZ ^ 2 = (1 / 100000000 : ℝ) * a ^ 3 := by
    rw [hBZ_eq]
    have : ((1 / 10000 : ℝ) * a * s_half) ^ 2 =
        (1 / 100000000 : ℝ) * a ^ 2 * (s_half ^ 2) := by ring
    rw [this, hs_sq]; ring
  have hBZ_le : BZ ≤ (1 / 10 ^ 34 : ℝ) * a := by
    calc BZ = (1 / 10000 : ℝ) * a * s_half := hBZ_eq
      _ ≤ (1 / 10000 : ℝ) * a * (1 / 10 ^ 30 : ℝ) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = (1 / 10 ^ 34 : ℝ) * a := by ring
  have hBZ_const : BZ ≤ (1 / 10 ^ 94 : ℝ) :=
    le_trans hBZ_le
      (le_trans (mul_le_mul_of_nonneg_left ha_le (by norm_num)) (by norm_num))
  let BK : ℝ := a * 1200 + BZ
  have hFB : BoundedC2WithinOnUnitSlice F 1200 :=
    boundedC2WithinOnUnitSlice_fgAxialQuadrupoleWave
  have hKB : BoundedC2WithinOnUnitSlice K BK :=
    boundedC2WithinOnUnitSlice_add_smul ε hFC2 hZC2 hFB hZB
  have hBK_le_a : BK ≤ 1201 * a := by
    dsimp only [BK]; linarith only [hBZ_le, ha_pos]
  have hBK_small : BK ≤ (1 / 16 : ℝ) := by
    linarith only [hBK_le_a, ha_le]
  -- Define continuous polynomial error tensors E_Lambda and E_M on Spacetime4
  let RlinZ := linearizedRicciWithin SelfSimilarDoubleCone Z
  let R2FF := quadraticRicciBilinWithin SelfSimilarDoubleCone F F
  let R2FZ := quadraticRicciSymWithin SelfSimilarDoubleCone F Z
  let R3F := cubicRicciWithin SelfSimilarDoubleCone F
  let E_Lambda : Spacetime4 → MetricTensor4 := fun x =>
    -(RlinZ x + (ε ^ 2) • R2FF x + ε • R2FZ x + (ε ^ 3) • R3F x)
  let E_M : Spacetime4 → MetricTensor4 := fun x =>
    -(RlinZ x + (ε ^ 2) • R2FF x)
  have hRlinZ_cont : ∀ α β : Fin 4, ContinuousOn (fun x => RlinZ x α β) SelfSimilarDoubleCone :=
    continuousOn_linearizedRicciWithin hZC2
  have hR2FF_cont : ∀ α β : Fin 4, ContinuousOn (fun x => R2FF x α β) SelfSimilarDoubleCone :=
    continuousOn_quadraticRicciBilinWithin hFC2 hFC2
  have hR2FZ_cont : ∀ α β : Fin 4, ContinuousOn (fun x => R2FZ x α β) SelfSimilarDoubleCone :=
    continuousOn_quadraticRicciSymWithin hFC2 hZC2
  have hR3F_cont : ∀ α β : Fin 4, ContinuousOn (fun x => R3F x α β) SelfSimilarDoubleCone :=
    continuousOn_cubicRicciWithin hFC2
  have hEL_cont : ∀ α β : Fin 4, ContinuousOn (fun x => E_Lambda x α β) SelfSimilarDoubleCone := by
    intro α β
    simp only [E_Lambda, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((((hRlinZ_cont α β).add (continuousOn_const.mul (hR2FF_cont α β))).add
      (continuousOn_const.mul (hR2FZ_cont α β))).add
      (continuousOn_const.mul (hR3F_cont α β))).neg
  have hEM_cont : ∀ α β : Fin 4, ContinuousOn (fun x => E_M x α β) SelfSimilarDoubleCone := by
    intro α β
    simp only [E_M, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hRlinZ_cont α β).add (continuousOn_const.mul (hR2FF_cont α β))).neg
  have hEpsEM_cont : ∀ α β : Fin 4,
      ContinuousOn (fun x => (ε • E_M x) α β) SelfSimilarDoubleCone := by
    intro α β
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact continuousOn_const.mul (hEM_cont α β)
  -- Exact algebraic cancellation of O_ε^IBP via both 4D multivariable IBP identities + 16/33
  have hEL_eval :
      axialLambdaIBP E_Lambda =
        -(axialLambdaIBP RlinZ + ε ^ 2 * axialLambdaIBP R2FF +
          ε * axialLambdaIBP R2FZ + ε ^ 3 * axialLambdaIBP R3F) := by
    have h12 : ∀ α β : Fin 4,
        ContinuousOn (fun x => ((1 : ℝ) • RlinZ x + (ε ^ 2) • R2FF x) α β)
          SelfSimilarDoubleCone := fun α β => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (continuousOn_const.mul (hRlinZ_cont α β)).add
        (continuousOn_const.mul (hR2FF_cont α β))
    have h123 : ∀ α β : Fin 4,
        ContinuousOn (fun x => (((1 : ℝ) • RlinZ x + (ε ^ 2) • R2FF x) + ε • R2FZ x) α β)
          SelfSimilarDoubleCone := fun α β => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h12 α β).add (continuousOn_const.mul (hR2FZ_cont α β))
    have hrew : E_Lambda = fun x =>
        (-1 : ℝ) • ((1 : ℝ) • (((1 : ℝ) • RlinZ x + (ε ^ 2) • R2FF x) + ε • R2FZ x) +
          (ε ^ 3) • R3F x) + (0 : ℝ) • RlinZ x := by
      funext x; ext α β
      simp only [E_Lambda, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hrew,
      axialLambdaIBP_linear (-1) 0
        (fun α β => by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          exact (continuousOn_const.mul (h123 α β)).add
            (continuousOn_const.mul (hR3F_cont α β)))
        hRlinZ_cont,
      axialLambdaIBP_linear 1 (ε ^ 3) h123 hR3F_cont,
      show (fun x => ((1 : ℝ) • RlinZ x + (ε ^ 2) • R2FF x) + ε • R2FZ x) =
        (fun x => (1 : ℝ) • ((1 : ℝ) • RlinZ x + (ε ^ 2) • R2FF x) + ε • R2FZ x) by
        funext x; simp,
      axialLambdaIBP_linear 1 ε h12 hR2FZ_cont,
      axialLambdaIBP_linear 1 (ε ^ 2) hRlinZ_cont hR2FF_cont]
    ring
  have hEM_eval :
      polarAdjointMIBP (fun x => ε • E_M x) =
        -ε * (polarAdjointMIBP RlinZ + ε ^ 2 * polarAdjointMIBP R2FF) := by
    have hrew : (fun x => ε • E_M x) =
        fun x => (-ε) • RlinZ x + (-ε ^ 3) • R2FF x := by
      funext x; ext α β
      simp only [E_M, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hrew, polarAdjointMIBP_linear (-ε) (-ε ^ 3) hRlinZ_cont hR2FF_cont]
    ring
  have hIBP1 : axialLambdaIBP RlinZ = 0 :=
    axialLambdaIBP_linearizedRicciWithin_eq_zero Z hZC2 hZsym hZhom
  have hIBP2 : polarAdjointMIBP RlinZ = axialLambdaIBP R2FZ :=
    polarAdjointMIBP_linearizedRicciWithin_eq Z hZC2 hZsym hZhom
  have hQ_zero : axialLambdaIBP R2FF = 0 := axialLambdaIBP_quadraticRicci_fg_eq_zero
  have hThird : axialLambdaIBP R3F - polarAdjointMIBP R2FF = (16 : ℝ) / 33 :=
    nonPerturbativeAdjointFunctional_thirdOrder_fg_eq
  have hExactId :
      polarAdjointMIBP (fun x => ε • E_M x) - axialLambdaIBP E_Lambda =
        (16 / 33 : ℝ) * ε ^ 3 := by
    rw [hEM_eval, hEL_eval, hIBP1, hIBP2, hQ_zero]
    linear_combination (ε ^ 3) * hThird
  -- Pointwise Taylor-Neumann error representations and sup-norm bounds on UnitRadiusDoubleConeSlice
  have hEL_bound : ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ α β : Fin 4,
      |E_Lambda x α β| ≤ (3 / 100000 : ℝ) * a ^ 3 := by
    intro x hx α β
    have hx_cone : x ∈ SelfSimilarDoubleCone := unitSlice_subset_cone hx
    have hKx_le : ∀ μ ν : Fin 4, |K x μ ν| ≤ (1 / 16 : ℝ) := fun μ ν =>
      le_trans (hKB x hx μ ν).1 hBK_small
    have hvac : ricciTensorWithin SelfSimilarDoubleCone (fun y => minkowskiMetric + K y) x = 0 := by
      rw [hg_eq]; exact (hgVac x hx_cone).2.2
    have htaylor := ricciTensorWithin_eq_taylor3_add_quarticRem hKC2 hx_cone hKx_le
    rw [hvac] at htaylor
    have hlinK : linearizedRicciWithin SelfSimilarDoubleCone K x = RlinZ x := by
      dsimp only [K, RlinZ]
      rw [linearizedRicciWithin_cone_add_smul ε hFC2 hZC2 hx_cone,
        linearizedRicciWithin_fgAxialQuadrupoleWave_eq_zero hx_cone, smul_zero, zero_add]
    have hquadK : quadraticRicciBilinWithin SelfSimilarDoubleCone K K x =
        (ε ^ 2) • R2FF x + ε • R2FZ x +
          quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x :=
      quadraticRicciBilinWithin_cone_add_smul ε hFC2 hZC2 hx_cone
    have hcubK := cubicRicciWithin_cone_add_smul ε hFC2 hZC2 hx_cone
    have hEL_pt : E_Lambda x α β =
        quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x α β +
        (cubicRicciWithin SelfSimilarDoubleCone K x - (ε ^ 3) • R3F x) α β +
        quarticRicciRemWithin SelfSimilarDoubleCone K x α β := by
      have ht_ab := congr_fun (congr_fun htaylor α) β
      rw [hlinK, hquadK] at ht_ab
      simp only [E_Lambda, R3F, Matrix.zero_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ht_ab ⊢
      linarith only [ht_ab]
    have b_zz : |quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x α β| ≤
        (256 / 100000000 : ℝ) * a ^ 3 := by
      calc |quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x α β|
          ≤ 256 * BZ * BZ := abs_quadraticRicciBilinWithin_le hZB hZB hx α β
        _ = 256 * BZ ^ 2 := by ring
        _ = (256 / 100000000 : ℝ) * a ^ 3 := by rw [hBZ_sq]; ring
    have b_cub : |(cubicRicciWithin SelfSimilarDoubleCone K x - (ε ^ 3) • R3F x) α β| ≤
        (1 / 1000000 : ℝ) * a ^ 3 := by
      dsimp only [K, R3F]
      rw [hcubK]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hε2 : |ε ^ 2| = a ^ 2 := by rw [abs_pow]
      have t_ffz : |ε ^ 2 * (cubicRicciTrilinWithin SelfSimilarDoubleCone F F Z x α β +
          cubicRicciTrilinWithin SelfSimilarDoubleCone F Z F x α β +
          cubicRicciTrilinWithin SelfSimilarDoubleCone Z F F x α β)| ≤
          7741440000 * a ^ 2 * BZ := by
        rw [abs_mul, hε2]
        have s1 := abs_cubicRicciTrilinWithin_le hFB hFB hZB hx α β
        have s2 := abs_cubicRicciTrilinWithin_le hFB hZB hFB hx α β
        have s3 := abs_cubicRicciTrilinWithin_le hZB hFB hFB hx α β
        have ssum : |cubicRicciTrilinWithin SelfSimilarDoubleCone F F Z x α β +
            cubicRicciTrilinWithin SelfSimilarDoubleCone F Z F x α β +
            cubicRicciTrilinWithin SelfSimilarDoubleCone Z F F x α β| ≤
            7741440000 * BZ := by
          have h123 := abs_add_le' (abs_add_le' s1 s2) s3
          linarith only [h123]
        calc a ^ 2 * |cubicRicciTrilinWithin SelfSimilarDoubleCone F F Z x α β +
              cubicRicciTrilinWithin SelfSimilarDoubleCone F Z F x α β +
              cubicRicciTrilinWithin SelfSimilarDoubleCone Z F F x α β|
            ≤ a ^ 2 * (7741440000 * BZ) := mul_le_mul_of_nonneg_left ssum (sq_nonneg a)
          _ = 7741440000 * a ^ 2 * BZ := by ring
      have t_fzz : |ε * (cubicRicciTrilinWithin SelfSimilarDoubleCone F Z Z x α β +
          cubicRicciTrilinWithin SelfSimilarDoubleCone Z F Z x α β +
          cubicRicciTrilinWithin SelfSimilarDoubleCone Z Z F x α β)| ≤
          6451200 * a * BZ ^ 2 := by
        rw [abs_mul]
        have s1 : |cubicRicciTrilinWithin SelfSimilarDoubleCone F Z Z x α β| ≤ 2150400 * BZ ^ 2 :=
          le_trans (abs_cubicRicciTrilinWithin_le hFB hZB hZB hx α β) (le_of_eq (by ring))
        have s2 : |cubicRicciTrilinWithin SelfSimilarDoubleCone Z F Z x α β| ≤ 2150400 * BZ ^ 2 :=
          le_trans (abs_cubicRicciTrilinWithin_le hZB hFB hZB hx α β) (le_of_eq (by ring))
        have s3 : |cubicRicciTrilinWithin SelfSimilarDoubleCone Z Z F x α β| ≤ 2150400 * BZ ^ 2 :=
          le_trans (abs_cubicRicciTrilinWithin_le hZB hZB hFB hx α β) (le_of_eq (by ring))
        have ssum : |cubicRicciTrilinWithin SelfSimilarDoubleCone F Z Z x α β +
            cubicRicciTrilinWithin SelfSimilarDoubleCone Z F Z x α β +
            cubicRicciTrilinWithin SelfSimilarDoubleCone Z Z F x α β| ≤
            6451200 * BZ ^ 2 := by
          have h123 := abs_add_le' (abs_add_le' s1 s2) s3
          linarith only [h123]
        calc a * |cubicRicciTrilinWithin SelfSimilarDoubleCone F Z Z x α β +
              cubicRicciTrilinWithin SelfSimilarDoubleCone Z F Z x α β +
              cubicRicciTrilinWithin SelfSimilarDoubleCone Z Z F x α β|
            ≤ a * (6451200 * BZ ^ 2) := mul_le_mul_of_nonneg_left ssum (le_of_lt ha_pos)
          _ = 6451200 * a * BZ ^ 2 := by ring
      have t_zzz : |cubicRicciTrilinWithin SelfSimilarDoubleCone Z Z Z x α β| ≤
          1792 * BZ ^ 3 :=
        le_trans (abs_cubicRicciTrilinWithin_le hZB hZB hZB hx α β) (le_of_eq (by ring))
      have p1 : 7741440000 * a ^ 2 * BZ ≤ (1 / 10 ^ 20 : ℝ) * a ^ 3 := by
        calc 7741440000 * a ^ 2 * BZ
            ≤ 7741440000 * a ^ 2 * ((1 / 10 ^ 34 : ℝ) * a) :=
              mul_le_mul_of_nonneg_left hBZ_le (by positivity)
          _ = (7741440000 / 10 ^ 34 : ℝ) * a ^ 3 := by ring
          _ ≤ (1 / 10 ^ 20 : ℝ) * a ^ 3 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have p2 : 6451200 * a * BZ ^ 2 ≤ (1 / 10 ^ 20 : ℝ) * a ^ 3 := by
        rw [hBZ_sq]
        calc 6451200 * a * ((1 / 100000000 : ℝ) * a ^ 3)
            = ((6451200 / 100000000 : ℝ) * a) * a ^ 3 := by ring
          _ ≤ ((6451200 / 100000000 : ℝ) * (1 / 10 ^ 60 : ℝ)) * a ^ 3 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_le (by norm_num)) (by positivity)
          _ ≤ (1 / 10 ^ 20 : ℝ) * a ^ 3 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have p3 : 1792 * BZ ^ 3 ≤ (1 / 10 ^ 20 : ℝ) * a ^ 3 := by
        calc 1792 * BZ ^ 3 = (1792 * BZ) * BZ ^ 2 := by ring
          _ ≤ (1792 * (1 / 10 ^ 94 : ℝ)) * ((1 / 100000000 : ℝ) * a ^ 3) := by
              rw [hBZ_sq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hBZ_const (by norm_num)) (by positivity)
          _ = (1792 / 10 ^ 102 : ℝ) * a ^ 3 := by ring
          _ ≤ (1 / 10 ^ 20 : ℝ) * a ^ 3 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have ha3_nn : 0 ≤ a ^ 3 := by positivity
      have hsum3 := abs_add_le' (abs_add_le' t_ffz t_fzz) t_zzz
      linarith only [hsum3, p1, p2, p3, ha3_nn]
    have b_rem : |quarticRicciRemWithin SelfSimilarDoubleCone K x α β| ≤
        (1 / 1000000 : ℝ) * a ^ 3 := by
      have h1 := abs_quarticRicciRemWithin_le hKB hBK_small hx α β
      have hpow : BK ^ 4 ≤ (1201 * a) ^ 4 :=
        pow_le_pow_left₀ (le_trans (abs_nonneg _) (hKB x hx 0 0).1) hBK_le_a 4
      calc |quarticRicciRemWithin SelfSimilarDoubleCone K x α β|
          ≤ 3000000000 * BK ^ 4 := h1
        _ ≤ 3000000000 * (1201 * a) ^ 4 := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = ((3000000000 * 1201 ^ 4 : ℝ) * a) * a ^ 3 := by ring
        _ ≤ ((3000000000 * 1201 ^ 4 : ℝ) * (1 / 10 ^ 60 : ℝ)) * a ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_le (by norm_num)) (by positivity)
        _ ≤ (1 / 1000000 : ℝ) * a ^ 3 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [hEL_pt]
    have ha3_nn : 0 ≤ a ^ 3 := by positivity
    have hsumEL := abs_add_le' (abs_add_le' b_zz b_cub) b_rem
    linarith only [hsumEL, ha3_nn]
  have hEpsEM_bound : ∀ x ∈ UnitRadiusDoubleConeSlice, ∀ α β : Fin 4,
      |(ε • E_M x) α β| ≤ (1 / 10000000 : ℝ) * a ^ 3 := by
    intro x hx α β
    have hx_cone : x ∈ SelfSimilarDoubleCone := unitSlice_subset_cone hx
    have hKx_le : ∀ μ ν : Fin 4, |K x μ ν| ≤ (1 / 16 : ℝ) := fun μ ν =>
      le_trans (hKB x hx μ ν).1 hBK_small
    have hvac : ricciTensorWithin SelfSimilarDoubleCone (fun y => minkowskiMetric + K y) x = 0 := by
      rw [hg_eq]; exact (hgVac x hx_cone).2.2
    have htaylor := ricciTensorWithin_eq_taylor3_add_quarticRem hKC2 hx_cone hKx_le
    rw [hvac] at htaylor
    have hlinK : linearizedRicciWithin SelfSimilarDoubleCone K x = RlinZ x := by
      dsimp only [K, RlinZ]
      rw [linearizedRicciWithin_cone_add_smul ε hFC2 hZC2 hx_cone,
        linearizedRicciWithin_fgAxialQuadrupoleWave_eq_zero hx_cone, smul_zero, zero_add]
    have hquadK : quadraticRicciBilinWithin SelfSimilarDoubleCone K K x =
        (ε ^ 2) • R2FF x + ε • R2FZ x +
          quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x :=
      quadraticRicciBilinWithin_cone_add_smul ε hFC2 hZC2 hx_cone
    have hEM_pt : E_M x α β =
        ε * R2FZ x α β +
        quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x α β +
        cubicRicciWithin SelfSimilarDoubleCone K x α β +
        quarticRicciRemWithin SelfSimilarDoubleCone K x α β := by
      have ht_ab := congr_fun (congr_fun htaylor α) β
      rw [hlinK, hquadK] at ht_ab
      simp only [E_M, Matrix.zero_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul] at ht_ab ⊢
      linarith only [ht_ab]
    have b_fz : |ε * R2FZ x α β| ≤ (1 / 10 ^ 25 : ℝ) * a ^ 2 := by
      rw [abs_mul]
      have s1 := abs_quadraticRicciBilinWithin_le hFB hZB hx α β
      have s2 := abs_quadraticRicciBilinWithin_le hZB hFB hx α β
      have s12 : |R2FZ x α β| ≤ 614400 * BZ := by
        dsimp only [R2FZ, quadraticRicciSymWithin]
        simp only [Matrix.add_apply]
        have h12 := abs_add_le' s1 s2
        linarith only [h12]
      calc a * |R2FZ x α β| ≤ a * (614400 * BZ) :=
            mul_le_mul_of_nonneg_left s12 (le_of_lt ha_pos)
        _ ≤ a * (614400 * ((1 / 10 ^ 34 : ℝ) * a)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hBZ_le (by norm_num)) (le_of_lt ha_pos)
        _ = (614400 / 10 ^ 34 : ℝ) * a ^ 2 := by ring
        _ ≤ (1 / 10 ^ 25 : ℝ) * a ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
    have b_zz : |quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x α β| ≤
        (1 / 10 ^ 25 : ℝ) * a ^ 2 := by
      calc |quadraticRicciBilinWithin SelfSimilarDoubleCone Z Z x α β|
          ≤ 256 * BZ * BZ := abs_quadraticRicciBilinWithin_le hZB hZB hx α β
        _ = 256 * BZ ^ 2 := by ring
        _ = ((256 / 100000000 : ℝ) * a) * a ^ 2 := by rw [hBZ_sq]; ring
        _ ≤ ((256 / 100000000 : ℝ) * (1 / 10 ^ 60 : ℝ)) * a ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_le (by norm_num)) (sq_nonneg a)
        _ ≤ (1 / 10 ^ 25 : ℝ) * a ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
    have b_cubK : |cubicRicciWithin SelfSimilarDoubleCone K x α β| ≤
        (1 / 10 ^ 25 : ℝ) * a ^ 2 := by
      have h1 : |cubicRicciWithin SelfSimilarDoubleCone K x α β| ≤ 1792 * BK ^ 3 :=
        le_trans (abs_cubicRicciTrilinWithin_le hKB hKB hKB hx α β) (le_of_eq (by ring))
      have hpow : BK ^ 3 ≤ (1201 * a) ^ 3 :=
        pow_le_pow_left₀ (le_trans (abs_nonneg _) (hKB x hx 0 0).1) hBK_le_a 3
      calc |cubicRicciWithin SelfSimilarDoubleCone K x α β|
          ≤ 1792 * BK ^ 3 := h1
        _ ≤ 1792 * (1201 * a) ^ 3 := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = ((1792 * 1201 ^ 3 : ℝ) * a) * a ^ 2 := by ring
        _ ≤ ((1792 * 1201 ^ 3 : ℝ) * (1 / 10 ^ 60 : ℝ)) * a ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_le (by norm_num)) (sq_nonneg a)
        _ ≤ (1 / 10 ^ 25 : ℝ) * a ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
    have b_rem : |quarticRicciRemWithin SelfSimilarDoubleCone K x α β| ≤
        (1 / 10 ^ 25 : ℝ) * a ^ 2 := by
      have h1 := abs_quarticRicciRemWithin_le hKB hBK_small hx α β
      have hpow : BK ^ 4 ≤ (1201 * a) ^ 4 :=
        pow_le_pow_left₀ (le_trans (abs_nonneg _) (hKB x hx 0 0).1) hBK_le_a 4
      have ha_sq_le : a ^ 2 ≤ (1 / 10 ^ 120 : ℝ) := by
        calc a ^ 2 = a * a := sq a
          _ ≤ (1 / 10 ^ 60 : ℝ) * (1 / 10 ^ 60 : ℝ) :=
              mul_le_mul ha_le ha_le (le_of_lt ha_pos) (by norm_num)
          _ = (1 / 10 ^ 120 : ℝ) := by norm_num
      calc |quarticRicciRemWithin SelfSimilarDoubleCone K x α β|
          ≤ 3000000000 * BK ^ 4 := h1
        _ ≤ 3000000000 * (1201 * a) ^ 4 := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = ((3000000000 * 1201 ^ 4 : ℝ) * a ^ 2) * a ^ 2 := by ring
        _ ≤ ((3000000000 * 1201 ^ 4 : ℝ) * (1 / 10 ^ 120 : ℝ)) * a ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha_sq_le (by norm_num)) (sq_nonneg a)
        _ ≤ (1 / 10 ^ 25 : ℝ) * a ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
    have hEM_le : |E_M x α β| ≤ (4 / 10 ^ 25 : ℝ) * a ^ 2 := by
      rw [hEM_pt]
      have hsumEM := abs_add_le' (abs_add_le' (abs_add_le' b_fz b_zz) b_cubK) b_rem
      linarith only [hsumEM]
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
    calc a * |E_M x α β| ≤ a * ((4 / 10 ^ 25 : ℝ) * a ^ 2) :=
          mul_le_mul_of_nonneg_left hEM_le (le_of_lt ha_pos)
      _ = (4 / 10 ^ 25 : ℝ) * a ^ 3 := by ring
      _ ≤ (1 / 10000000 : ℝ) * a ^ 3 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Combine exact third-order identity (16 / 33) * ε^3 with sup-norm upper bound
  have hComb := abs_polarAdjointMIBP_sub_axialLambdaIBP_le hEpsEM_cont hEL_cont
    (by positivity) (by positivity) hEpsEM_bound hEL_bound
  rw [hExactId, abs_mul, abs_pow, show |(16 / 33 : ℝ)| = 16 / 33 by norm_num] at hComb
  have ha3_pos : 0 < a ^ 3 := pow_pos ha_pos 3
  dsimp only [a] at ha3_pos hComb
  linarith only [ha3_pos, hComb]

/-- **Main Theorem 2 (One-Parameter `o(|ε|^(3/2))` Bi-Cone Rigidity Corollary)**:
No one-parameter family `(g ε)_{0 < ε < ε₀}` of `C²` `(1, 3)`-Lorentzian homothetic self-similar
4D Einstein vacuum metrics on `SelfSimilarDoubleCone` can expand around Minkowski spacetime as
`g ε = minkowskiMetric + ε • fgAxialQuadrupoleWave + o_{C²(W₁)}(|ε| ^ (3 / 2))` as `ε → 0⁺`
(in particular ruling out any `C²` self-similar vacuum bi-cone continuation with `O_{C²(W₁)}(ε²)`
second-order remainder in any `C²` coordinate gauge). -/
theorem no_oneParam_biCone_selfSimilarVacuum_family
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (g : ℝ → Spacetime4 → MetricTensor4)
    (hgC2 : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ μ ν : Fin 4,
      ContDiffOn ℝ 2 (fun x => g ε x μ ν) SelfSimilarDoubleCone)
    (hgVac : ∀ ε ∈ Set.Ioo 0 ε₀,
      IsSelfSimilarVacuumMetric (g ε) SelfSimilarDoubleCone)
    (hSmall : ∀ δ > 0, ∃ η_rad > 0, ∀ ε ∈ Set.Ioo 0 η_rad,
      BoundedC2WithinOnUnitSlice
        (fun x => g ε x - (minkowskiMetric + ε • fgAxialQuadrupoleWave x))
        (δ * |ε| ^ ((3 : ℝ) / 2))) :
    False := by
  obtain ⟨δ_star, ε_star, hδ_pos, hε_pos, hObs⟩ := biConeFeffermanGrahamFiniteEpsObstruction
  obtain ⟨η_rad, hη_pos, hRem⟩ := hSmall δ_star hδ_pos
  let m : ℝ := min ε₀ (min ε_star η_rad)
  have hm_pos : 0 < m := lt_min hε₀ (lt_min hε_pos hη_pos)
  let ε : ℝ := m / 2
  have hε_pos' : 0 < ε := by dsimp [ε]; linarith
  have hε_lt_m : ε < m := by dsimp [ε]; linarith
  have hm_le_ε₀ : m ≤ ε₀ := min_le_left _ _
  have hm_le_εs : m ≤ ε_star := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_le_η : m ≤ η_rad := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε_in₀ : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_pos', lt_of_lt_of_le hε_lt_m hm_le_ε₀⟩
  have hε_in_η : ε ∈ Set.Ioo 0 η_rad := ⟨hε_pos', lt_of_lt_of_le hε_lt_m hm_le_η⟩
  have hε_abs_pos : 0 < |ε| := abs_pos.mpr (ne_of_gt hε_pos')
  have hε_abs_lt : |ε| < ε_star := by
    rw [abs_of_pos hε_pos']
    exact lt_of_lt_of_le hε_lt_m hm_le_εs
  exact hObs ε hε_abs_pos hε_abs_lt (g ε) (hgC2 ε hε_in₀) (hgVac ε hε_in₀) (hRem ε hε_in_η)

end

end TruthMines.SelfSimilarVacuumTwist
