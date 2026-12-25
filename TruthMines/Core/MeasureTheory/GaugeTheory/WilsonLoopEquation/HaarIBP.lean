module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.Derivative
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Exact integration by parts for the compact Wilson Gibbs law

Product Haar invariance under a single-link right translation and
differentiation under the compact integral give the ordinary Schwinger–
Dyson identity for the native Wilson action at every real coupling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open _root_.MeasureTheory Filter Set Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Right logarithmic variation of the Wilson action (all oriented plaquette occurrences). -/
def actionDerivative (β : ℝ) (U : GaugeConfig N L) (e : Link4D L) (T : Mat N) : ℝ :=
  -β * ∑ p : Plaquette4D L, (characterDerivative U e T (plaquetteWord p)).re

omit [∀ μ, NeZero (L μ)] in
private theorem real_wordCharacter_plaquette (U : GaugeConfig N L) (p : Plaquette4D L) :
    (wordCharacter U (plaquetteWord p)).re =
      (plaquetteHolonomy U p).val.trace.re / (N : ℝ) := by
  rw [wordCharacter, wordMatrix_plaquette, div_eq_mul_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

theorem hasDerivAt_wilsonAction (hN : 0 < N) (β : ℝ) (e : Link4D L) (a : Fin N × Fin N)
    (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun s => wilsonAction β (linkMotion hN e a s U))
      (actionDerivative β (linkMotion hN e a t U) e (generator a)) t := by
  have h (p : Plaquette4D L) : HasDerivAt
      (fun s => 1 - (wordCharacter (linkMotion hN e a s U) (plaquetteWord p)).re)
      (-(characterDerivative (linkMotion hN e a t U) e (generator a) (plaquetteWord p)).re) t := by
    have hd : HasDerivAt (fun s => (wordCharacter (linkMotion hN e a s U) (plaquetteWord p)).re)
        (characterDerivative (linkMotion hN e a t U) e (generator a) (plaquetteWord p)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_wordCharacter hN e a U (plaquetteWord p) t)
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub hd
  have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Plaquette4D L))) fun p _ => h p).const_mul β
  simpa only [wilsonAction, ← real_wordCharacter_plaquette, actionDerivative,
    Finset.sum_neg_distrib, mul_neg, neg_mul] using hsum

theorem continuous_actionDerivative (β : ℝ) (e : Link4D L) (T : Mat N) :
    Continuous (fun U : GaugeConfig N L => actionDerivative β U e T) :=
  continuous_const.mul (continuous_finsetSum _ fun p _ =>
    Complex.continuous_re.comp (continuous_characterDerivative e T (plaquetteWord p)))

/-- Native compact-Haar integration by parts for a continuous function with
continuous right-invariant derivative; no interchange of volume limits. -/
theorem wilson_integration_by_parts (hN : 0 < N) (β : ℝ) (e : Link4D L)
    (a : Fin N × Fin N) {g dg : GaugeConfig N L → ℂ} (hg : Continuous g)
    (hdg : Continuous dg)
    (hderiv : ∀ U t, HasDerivAt (fun s => g (linkMotion hN e a s U))
      (dg (linkMotion hN e a t U)) t) :
    wilsonExpectationC N L β dg =
      wilsonExpectationC N L β (fun U => g U * (actionDerivative β U e (generator a) : ℂ)) := by
  let S' (U : GaugeConfig N L) : ℝ := actionDerivative β U e (generator a)
  let F (t : ℝ) (U : GaugeConfig N L) : ℂ :=
    (boltzmannWeight β (linkMotion hN e a t U) : ℂ) * g (linkMotion hN e a t U)
  let D (U : GaugeConfig N L) : ℂ := (boltzmannWeight β U : ℂ) * (dg U - g U * (S' U : ℂ))
  let F' (t : ℝ) (U : GaugeConfig N L) : ℂ := D (linkMotion hN e a t U)
  have hW : Continuous (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)
  have hD : Continuous D := hW.mul (hdg.sub (hg.mul
    (Complex.continuous_ofReal.comp (continuous_actionDerivative β e (generator a)))))
  have hF (t : ℝ) : Continuous (F t) :=
    (hW.mul hg).comp ((continuous_linkMotion hN e a).comp (continuous_const.prodMk continuous_id))
  have hF' : Continuous (fun s : ℝ × GaugeConfig N L => F' s.1 s.2) :=
    hD.comp (continuous_linkMotion hN e a)
  have hDF (U : GaugeConfig N L) (t : ℝ) : HasDerivAt (fun s => F s U) (F' t U) t := by
    have hB := ((hasDerivAt_wilsonAction hN β e a U t).neg.exp).ofReal_comp
    have h := hB.fun_mul (hderiv U t)
    simp only [F, F', D, S', boltzmannWeight]
    convert h using 1
    simp only [Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hCpt := (isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (GaugeConfig N L)))
  obtain ⟨C,hC⟩ := hCpt.exists_bound_of_continuousOn hF'.continuousOn
  have hIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaar N L) (F := F) (F' := F') (s := Metric.ball 0 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun U t ht => hC (t,U) ⟨Metric.ball_subset_closedBall ht,mem_univ U⟩)
    (integrable_const C)
    (Eventually.of_forall fun U t _ => hDF U t)).2
  have hConst (t : ℝ) :
      (∫ U, F t U ∂configHaar N L) =
        ∫ U : GaugeConfig N L, (boltzmannWeight β U : ℂ) * g U ∂configHaar N L := by
    exact integral_mul_right_eq_self (μ := configHaar N L)
      (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ) * g U) _
  simp_rw [hConst] at hIntegral
  have hz := hIntegral.unique (hasDerivAt_const (0 : ℝ)
    (∫ U : GaugeConfig N L, (boltzmannWeight β U : ℂ) * g U ∂configHaar N L))
  have hz' : (∫ U, D U ∂configHaar N L) = 0 := by
    simpa only [F', linkMotion_zero] using hz
  have h1 : Integrable (fun U => (boltzmannWeight β U : ℂ) * dg U) (configHaar N L) :=
    (hW.mul hdg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := configHaar N L)
  have h2 : Integrable (fun U => (boltzmannWeight β U : ℂ) * (g U * (S' U : ℂ)))
      (configHaar N L) := (hW.mul (hg.mul (Complex.continuous_ofReal.comp
    (continuous_actionDerivative β e (generator a))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := configHaar N L)
  simp only [D, mul_sub] at hz'
  rw [integral_sub h1 h2, sub_eq_zero] at hz'
  exact congrArg (fun z : ℂ => z / (partitionFunction N L β : ℂ)) hz'

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
