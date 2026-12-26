module

public import TruthMines.Results.Quantization.Direction

/-!
# Two conditional moments of the positive top-score gap
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

theorem positive_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : X → ℝ → ℝ} {M k : X → ℝ}
    (hm : Measurable (fun z : X × ℝ => k z.1 * F z.1 z.2))
    (hf : ∀ x s, 0 < s → 0 ≤ F x s)
    (hi : ∀ x, IntegrableOn (F x) (Ioi 0))
    (he : ∀ x, (∫ s in Ioi (0 : ℝ), F x s) = M x)
    (hk : Integrable (fun x => k x * M x) μ) :
    IntegrableOn (fun s => ∫ x, k x * F x s ∂μ) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), ∫ x, k x * F x s ∂μ) = ∫ x, k x * M x ∂μ := by
  let G := fun x s => k x * F x s
  have H : Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hi x).const_mul (k x), hk.norm.congr (ae_of_all _ fun x => ?_)⟩
    change ‖k x * M x‖ = ∫ s in Ioi (0:ℝ), ‖k x * F x s‖
    simp_rw [norm_mul, integral_const_mul]
    rw [← he, Real.norm_eq_abs (∫ s in _, _),
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (hf x))]
    congr 1
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      (Real.norm_of_nonneg (hf x s hs)).symm)
  refine ⟨H.integral_prod_right, (integral_integral_swap H).symm.trans ?_⟩
  simp only [G, integral_const_mul, he]

theorem plain_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : X → ℝ → ℝ} {M : X → ℝ}
    (hm : Measurable (fun z : X × ℝ => F z.1 z.2))
    (hf : ∀ x s, 0 < s → 0 ≤ F x s)
    (hi : ∀ x, IntegrableOn (F x) (Ioi 0))
    (he : ∀ x, (∫ s in Ioi (0 : ℝ), F x s) = M x)
    (hk : Integrable M μ) :
    IntegrableOn (fun s => ∫ x, F x s ∂μ) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), ∫ x, F x s ∂μ) = ∫ x, M x ∂μ := by
  simpa only [one_mul] using positive_swap (k := fun _ => 1)
    (measurable_const.mul hm) hf hi he (hk.const_mul 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem joint_mass {i j : ι} (h : i ≠ j) (y : ι → ℝ) :
    IntegrableOn (joint y i j 0) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), joint y i j 0 s) = win y i := by
  apply plain_swap (F := fun u s => factor y i j 0 s u)
    (M := fun u => wall (others i) y (u+y i))
    (by apply Continuous.measurable; fun_prop)
    (fun _ _ _ => (factor_pos ..).le) _ _ (win_integrand y i).integ
  · intro u
    simp only [factor, add_zero, ← sub_sub]
    exact ((bell_int.comp_sub_left _).mul_const _).integrableOn
  · intro u
    simp only [factor, add_zero, ← sub_sub, integral_mul_const, gap_mass, wall_split h]

theorem joint_moment {i j : ι} (h : i ≠ j) (y : ι → ℝ) :
    IntegrableOn (fun s => s * joint y i j 0 s) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), s * joint y i j 0 s) =
      tie y i j + (∑ k ∈ others i, tie y i k) + (y i - y j) * win y i := by
  let A (u : ℝ) := factor y i j 0 0 u
  let B (u : ℝ) := wall (others i) y (u+y i)
  let M := fun u => A u + u*B u + (y i-y j)*B u
  have ha : Integrable A normal := (factor_weight ..).integ
  have hb : Integrable B normal := (win_integrand ..).integ
  have hu : Integrable (fun u => u*B u) normal :=
    IsGaussian.integrable_fun_id.mul_bdd (win_integrand ..).cont.aestronglyMeasurable
      (ae_of_all _ (win_integrand ..).norm_le)
  have hm : Integrable M normal := (ha.fun_add hu).add (hb.const_mul _)
  have H (u : ℝ) : (∫ s in Ioi (0 : ℝ), s * factor y i j 0 s u) = M u := by
    simp only [M, A, B, factor, add_zero, ← sub_sub, ← mul_assoc, integral_mul_const,
      gap_moment, wall_split h]
    ring
  have hi (u : ℝ) : IntegrableOn (fun s => s * factor y i j 0 s u) (Ioi 0) := by
    simp only [factor, add_zero, ← sub_sub, ← mul_assoc]
    exact ((gap_moment_int _).mul_const _).integrableOn
  have he : (∫ u, M u ∂normal) =
      tie y i j + (∑ k ∈ others i, tie y i k) + (y i-y j) * win y i := by
    unfold M
    rw [integral_add (ha.fun_add hu) (hb.const_mul _), integral_add ha hu,
      integral_const_mul, ← win_moment]
    rfl
  have hh := plain_swap (F := fun u s => s * factor y i j 0 s u)
    (by apply Continuous.measurable; fun_prop)
    (fun _ _ hs => (mul_pos hs (factor_pos ..)).le) hi H hm
  simp only [integral_const_mul, he] at hh
  exact hh

end TruthMines.Results.Quantization
