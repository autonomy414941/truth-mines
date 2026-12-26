module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Testing a continuous differential by separating linear maps
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {I : Type*} {f : E → Y} {L : E → E →L[ℝ] Y}

private lemma segment_formula (e : I → Y →L[ℝ] Z)
    (sep : ∀ {u v : Y}, (∀ i, e i u = e i v) → u = v) (h : Continuous L)
    (hd : ∀ x i, HasFDerivAt (fun y => e i (f y)) ((e i).comp (L x)) x)
    (x y : E) :
    (∫ t : ℝ in 0..1, L (y + t • (x-y)) (x-y)) = f x - f y := by
  apply sep
  intro i
  have hc : Continuous (fun t : ℝ => L (y + t • (x-y)) (x-y)) := by fun_prop
  rw [← (e i).intervalIntegral_comp_comm (hc.intervalIntegrable 0 1), map_sub]
  have hline (t : ℝ) : HasDerivAt (fun u : ℝ => y + u • (x-y)) (x-y) t := by
    simpa using (((hasDerivAt_id' t).smul_const (x-y)).const_add y)
  have hd' (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v : ℝ => e i (f (y + v • (x-y))))
        (e i (L (y + t • (x-y)) (x-y))) t :=
    (hd _ i).comp_hasDerivAt t (hline t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
    (((e i).continuous.comp hc).intervalIntegrable 0 1)]
  simp

/-- The continuous linear maps are specified on the completed spaces.
A separating family of projections suffices to certify them. -/
lemma strict_of_eval (e : I → Y →L[ℝ] Z)
    (sep : ∀ {u v : Y}, (∀ i, e i u = e i v) → u = v) (h : Continuous L)
    (hd : ∀ x i, HasFDerivAt (fun y => e i (f y)) ((e i).comp (L x)) x)
    (a : E) : HasStrictFDerivAt f (L a) a := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := (Metric.continuousAt_iff (f := L) (a := a)).mp h.continuousAt ε hε
  have hb : Metric.ball a r ∈ 𝓝 a := Metric.ball_mem_nhds _ hr
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hb hb] with pair hpair
  obtain ⟨x,y⟩ := pair
  have hx : x ∈ Metric.ball a r := hpair.1
  have hy : y ∈ Metric.ball a r := hpair.2
  let d := x-y
  let u := fun t : ℝ => L (y + t • d) d
  have hu : Continuous u := by unfold u; fun_prop
  have he : f x - f y - L a d = ∫ t : ℝ in 0..1, u t - L a d := by
    rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    unfold u d
    rw [segment_formula e sep h hd]
    simp
  change ‖f x - f y - L a d‖ ≤ ε * ‖d‖
  rw [he]
  have hbound (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖u t - L a d‖ ≤ ε * ‖d‖ := by
    rw [uIoc_of_le zero_le_one] at ht
    have hm : y + t • d ∈ Metric.ball a r := by
      rw [show y + t • d = (1-t) • y + t • x by unfold d; module]
      exact (convex_ball a r) hy hx (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    have hdiff : ‖L (y + t • d) - L a‖ ≤ ε := by
      exact (dist_eq_norm (L (y + t • d)) (L a)).symm.le.trans (hr' hm).le
    exact ((L (y + t • d) - L a).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

end TruthMines.SubextremalKerrHorizonGluing.Parametric
