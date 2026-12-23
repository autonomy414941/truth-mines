import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.WaveComparison.Kirchhoff

/-!
# Differentiation of integrals along backward light cones

For a kernel `k σ (r, x)` that is `C¹` in `(r, x)`, jointly continuous with its derivative, the cone
integral `∫ σ in 0..t, k σ (t - σ, x)` is `C¹` in `(t, x)`. The file also contains differentiation
under integrals over a bounded interval and over the orthogonal group.
-/

open MeasureTheory Set Filter TruthMines.Core.OrthogonalHaar TruthMines.WaveComparison
open scoped Topology

namespace TruthMines.WaveCauchy

instance : SecondCountableTopology (Orth 3) := by
  have h : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  exact TopologicalSpace.Subtype.secondCountableTopology
    (Matrix.orthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]

/-- Differentiation under an interval integral with a jointly continuous derivative. -/
theorem hasFDerivAt_intervalIntegral {k : H → ℝ → F} {k' : H → ℝ → H →L[ℝ] F}
    (hk : Continuous (Function.uncurry k)) (hk' : Continuous (Function.uncurry k'))
    (h : ∀ z σ, HasFDerivAt (fun w => k w σ) (k' z σ) z) (a b : ℝ) (z : H) :
    HasFDerivAt (fun w => ∫ σ in a..b, k w σ) (∫ σ in a..b, k' z σ) z := by
  have hK : IsCompact (Metric.closedBall z 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall z 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hk'.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds z one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun w => (hk.uncurry_left w).aestronglyMeasurable
  · exact (hk.uncurry_left z).intervalIntegrable _ _
  · exact (hk'.uncurry_left z).aestronglyMeasurable
  · exact Eventually.of_forall fun σ hσ w hw => hC (w, σ) ⟨hw, uIoc_subset_uIcc hσ⟩
  · exact Eventually.of_forall fun σ _ w _ => h w σ

/-- Differentiation under an integral over the orthogonal group with a jointly continuous
derivative. -/
theorem hasFDerivAt_integral_orth {m : H → Orth 3 → F} {m' : H → Orth 3 → H →L[ℝ] F}
    (hm : Continuous (Function.uncurry m)) (hm' : Continuous (Function.uncurry m'))
    (h : ∀ z e, HasFDerivAt (fun w => m w e) (m' z e) z) (z : H) :
    HasFDerivAt (fun w => ∫ e, m w e ∂(orthHaar 3)) (∫ e, m' z e ∂(orthHaar 3)) z := by
  have hK : IsCompact (Metric.closedBall z 1 ×ˢ (univ : Set (Orth 3))) :=
    (isCompact_closedBall z 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hm'.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds z one_pos) ?_ ?_ ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun w => (hm.uncurry_left w).aestronglyMeasurable
  · exact (hm.uncurry_left z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (hm'.uncurry_left z).aestronglyMeasurable
  · exact Eventually.of_forall fun e w hw => hC (w, e) ⟨hw, mem_univ _⟩
  · exact Eventually.of_forall fun e w _ => h w e

/-- An integral over the orthogonal group of a jointly continuous function is continuous in the
parameter. -/
theorem continuous_integral_orth {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y] {m : Y → Orth 3 → F} (hm : Continuous (Function.uncurry m)) :
    Continuous (fun y => ∫ e, m y e ∂(orthHaar 3)) := by
  simpa using continuous_parametric_integral_of_continuous (μ := orthHaar 3) hm isCompact_univ

/-- The integral `∫ σ in 0..t, k σ (t - σ, x)` of a kernel along the backward light cone. -/
noncomputable def coneInt (k : ℝ → ℝ × E3 → F) (z : ℝ × E3) : F :=
  ∫ σ in (0 : ℝ)..z.1, k σ (z.1 - σ, z.2)

theorem coneInt_zero (k : ℝ → ℝ × E3 → F) (x : E3) : coneInt k (0, x) = 0 := by simp [coneInt]

theorem continuous_shift {G : Type*} [TopologicalSpace G] {k : ℝ → ℝ × E3 → G}
    (hk : Continuous (Function.uncurry k)) :
    Continuous (Function.uncurry fun (w : ℝ × E3) (σ : ℝ) => k σ (w.1 - σ, w.2)) :=
  hk.comp (f := fun q : (ℝ × E3) × ℝ => (q.2, (q.1.1 - q.2, q.1.2))) (by fun_prop)

theorem continuous_coneInt {k : ℝ → ℝ × E3 → F} (hk : Continuous (Function.uncurry k)) :
    Continuous (coneInt k) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (w : ℝ × E3) (σ : ℝ) => k σ (w.1 - σ, w.2)) (continuous_shift hk) continuous_fst

/-- **Leibniz rule along the backward light cone.** -/
theorem hasFDerivAt_coneInt [CompleteSpace F] {k : ℝ → ℝ × E3 → F}
    {k' : ℝ → ℝ × E3 → ℝ × E3 →L[ℝ] F}
    (hk : Continuous (Function.uncurry k)) (hk' : Continuous (Function.uncurry k'))
    (h : ∀ σ z, HasFDerivAt (k σ) (k' σ z) z) (z : ℝ × E3) :
    HasFDerivAt (coneInt k)
      ((ContinuousLinearMap.fst ℝ ℝ E3).smulRight (k z.1 (0, z.2)) + coneInt k' z) z := by
  let Ψ : ℝ → ℝ × E3 → F := fun a w => ∫ σ in (0 : ℝ)..a, k σ (w.1 - σ, w.2)
  let Ψ₁ : ℝ → ℝ × E3 → ℝ →L[ℝ] F := fun a w =>
    ContinuousLinearMap.toSpanSingleton ℝ (k a (w.1 - a, w.2))
  let Ψ₂ : ℝ → ℝ × E3 → ℝ × E3 →L[ℝ] F := fun a w => ∫ σ in (0 : ℝ)..a, k' σ (w.1 - σ, w.2)
  have hs := continuous_shift hk
  have hs' := continuous_shift hk'
  have hshift : ∀ (w : ℝ × E3) (σ : ℝ), HasFDerivAt (fun w : ℝ × E3 => k σ (w.1 - σ, w.2))
      (k' σ (w.1 - σ, w.2)) w := by
    intro w σ
    have h1 : HasFDerivAt (fun w : ℝ × E3 => (w.1 - σ, w.2))
        ((ContinuousLinearMap.fst ℝ ℝ E3).prod (ContinuousLinearMap.snd ℝ ℝ E3)) w :=
      (hasFDerivAt_fst.sub_const σ).prodMk hasFDerivAt_snd
    exact ((h σ (w.1 - σ, w.2)).comp w h1).congr_fderiv (by ext <;> simp)
  have h1 : ∀ v : ℝ × (ℝ × E3), HasFDerivAt (fun a => Ψ a v.2) (Ψ₁ v.1 v.2) v.1 := fun v =>
    ((hs.uncurry_left v.2).integral_hasStrictDerivAt 0 v.1).hasDerivAt.hasFDerivAt
  have h2 : ∀ v : ℝ × (ℝ × E3), HasFDerivAt (fun w => Ψ v.1 w) (Ψ₂ v.1 v.2) v.2 := fun v =>
    hasFDerivAt_intervalIntegral hs hs' hshift 0 v.1 v.2
  have c1 : Continuous (fun v : ℝ × (ℝ × E3) => Ψ₁ v.1 v.2) := by
    refine continuous_clm_apply.2 fun y => ?_
    simp only [Ψ₁, ContinuousLinearMap.toSpanSingleton_apply]
    exact (hk.comp (f := fun v : ℝ × (ℝ × E3) => (v.1, (v.2.1 - v.1, v.2.2)))
      (by fun_prop)).const_smul y
  have c2 : Continuous (fun v : ℝ × (ℝ × E3) => Ψ₂ v.1 v.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (v : ℝ × (ℝ × E3)) (σ : ℝ) => k' σ (v.2.1 - σ, v.2.2))
      (hk'.comp (f := fun q : (ℝ × (ℝ × E3)) × ℝ => (q.2, (q.1.2.1 - q.2, q.1.2.2)))
        (by fun_prop)) continuous_fst
  have hstr := hasStrictFDerivAt_uncurry_coprod (u := (z.1, z)) (f := Ψ) (f₁ := Ψ₁) (f₂ := Ψ₂)
    (Eventually.of_forall h1) (Eventually.of_forall h2) c1.continuousAt c2.continuousAt
  have hdiag : HasFDerivAt (fun w : ℝ × E3 => (w.1, w))
      ((ContinuousLinearMap.fst ℝ ℝ E3).prod (ContinuousLinearMap.id ℝ (ℝ × E3))) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_id z)
  have hcomp := HasFDerivAt.comp (g := fun v : ℝ × (ℝ × E3) => Ψ v.1 v.2)
    (f := fun w : ℝ × E3 => (w.1, w)) z hstr.hasFDerivAt hdiag
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun y => ?_
  change (y.1 • k z.1 (z.1 - z.1, z.2)) + Ψ₂ z.1 z y = y.1 • k z.1 (0, z.2) + coneInt k' z y
  rw [sub_self]
  rfl

end TruthMines.WaveCauchy
