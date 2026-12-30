module

public import TruthMines.Results.MixedSlicing.Polar

/-!
# Identifying each polar integral with a projected test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def observed (μ : Measure (Space d)) (F G : 𝓢(Space d,ℂ)) (e : Space d) :=
  ∫ x, (beam F G e ⟪x,e⟫).re ∂μ

def spectrum (μ : Measure (Space d)) (F G : 𝓢(Space d,ℂ)) (ξ : Space d) :=
  (phase μ ξ * (F ξ * 𝓕 G ξ)).re

lemma phase_cont (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    Continuous (phase μ) := continuous_charFun.comp (by fun_prop)

lemma phase_ray (μ : Measure (Space d)) (e : Space d) (t : ℝ) :
    phase μ (t • e) = ∫ x, wave ⟪x,e⟫ t ∂μ := by
  rw [phase,charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [wave,real_inner_smul_right,real_inner_smul_right]
  congr 3
  ring

lemma observation (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (F G : 𝓢(Space d,ℂ)) (he : ‖e‖ = 1) :
    observed μ F G e =
      ∫ t in Set.Ioi (0 : ℝ), (phase μ (t • e) * density F G e t).re := by
  obtain ⟨B,hB,h⟩ := density_bound F G
  let k (x : Space d) (t : ℝ) := density F G e t * wave ⟪x,e⟫ t
  have hc : Continuous (Function.uncurry k) := by
    have := (h e he).cont
    unfold Function.uncurry k wave
    fun_prop
  have hi : Integrable (Function.uncurry k) (μ.prod (volume.restrict (Set.Ioi 0))) := by
    refine ((h e he).int.norm.integrableOn.comp_snd μ).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [k,Function.uncurry,norm_mul,wave_unit,mul_one,le_refl]
  change (∫ x, Complex.reCLM (∫ t in Set.Ioi (0 : ℝ), k x t) ∂μ) = _
  erw [Complex.reCLM.integral_comp_comm hi.integral_prod_left,integral_integral_swap hi,
    ← Complex.reCLM.integral_comp_comm hi.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [phase_ray,← integral_mul_const]
  exact congrArg Complex.re (integral_congr_ae (μ := μ) (f := fun x => k x t)
    (g := fun x => wave ⟪x,e⟫ t * density F G e t) (ae_of_all _ fun x => mul_comm _ _))

variable [NeZero d]

lemma polar_profile (μ : Measure (Space d)) (F G : 𝓢(Space d,ℂ)) (g : Orth d)
    (ht : 0 ≤ t) :
    polarDensity (spectrum μ F G) g t =
      (phase μ (t • axis g) * density F G (axis g) t).re := by
  rw [polarDensity,spectrum,abs_of_nonneg ht,← Complex.re_ofReal_mul,Complex.ofReal_pow]
  unfold density along weightedRay
  congr 1
  ring

lemma spectrum_bound (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (F G : 𝓢(Space d,ℂ)) (h : ∀ e, ‖e‖ = 1 → Damped (density F G e) B)
    (g : Orth d) (t : ℝ) :
    |polarDensity (spectrum μ F G) g t| ≤ B * shade t := by
  rw [polarDensity,spectrum,abs_mul,abs_pow,abs_abs]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _)) (by positivity)).trans ?_
  have hi := (h _ (axis_norm g)).bound t
  rw [density,norm_mul,weightedRay,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at hi
  rw [norm_mul,← mul_assoc]
  exact hi

lemma polar_observation (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (F G : 𝓢(Space d,ℂ)) :
    Integrable (fun g => observed μ F G (axis g)) (orthHaar d) ∧
    (∫ ξ, spectrum μ F G ξ) = surface d * ∫ g, observed μ F G (axis g) ∂orthHaar d := by
  have he (g : Orth d) : observed μ F G (axis g) = spoke (spectrum μ F G) g := by
    rw [observation μ F G (axis_norm g)]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
      (polar_profile μ F G g (le_of_lt ht)).symm)
  simp_rw [he]
  have hc := phase_cont μ
  have hi : Integrable (fun ξ => F ξ * 𝓕 G ξ) :=
    (F.memLp 2).integrable_mul ((𝓕 G).memLp 2)
  obtain ⟨B,_,h⟩ := density_bound F G
  exact polar (by unfold spectrum; fun_prop)
    (hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun _ => norm_charFun_le_one _)).re
    (spectrum_bound μ F G h)

end TruthMines.MixedSlicing
