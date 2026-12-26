module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local differentiation of a parameter integral on a compact interval
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


open MeasureTheory Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} {x : X}

omit [NormedSpace ℝ X] in
/-- Joint control on the central compact interval yields a common
neighborhood in the first variable. -/
lemma tube {S : Set ℝ} (hs : IsCompact S) {p : X × ℝ → Prop}
    (h : ∀ t ∈ S, ∀ᶠ q in 𝓝 (x,t), p q) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ S, p (y,t) := by
  have hh : ({x} : Set X) ×ˢ S ⊆ interior {q | p q} := by
    rintro ⟨y,t⟩ ⟨rfl : y = x,ht⟩
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨U,V,hu,_,hx,hv,hsub⟩ := generalized_tube_lemma
    isCompact_singleton hs isOpen_interior hh
  filter_upwards [hu.mem_nhds (hx (mem_singleton _))] with y hy
  exact fun t ht => interior_subset (hsub (show (y,t) ∈ U ×ˢ V from ⟨hy,hv ht⟩))

def dx (F : X × ℝ → ℝ) (q : X × ℝ) :=
  (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ X ℝ)

variable {F : X × ℝ → ℝ}

lemma dx_spec {q : X × ℝ} (h : ContDiffAt ℝ 1 F q) :
    HasFDerivAt (fun y => F (y,q.2)) (dx F q) q.1 := by
  have he : HasFDerivAt (fun y => (y,q.2)) (ContinuousLinearMap.inl ℝ X ℝ) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  exact (h.differentiableAt one_ne_zero).hasFDerivAt.comp q.1 he

lemma dx_cont {q : X × ℝ} (h : ContDiffAt ℝ 1 F q) : ContinuousAt (dx F) q :=
  (h.fderiv_right (m := 0) (by simp)).continuousAt.clm_comp continuousAt_const

variable [ProperSpace X]

theorem integral_derivative (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 F (x,t)) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y,t)) (∫ t in a..b, dx F (x,t)) x ∧
    IntervalIntegrable (fun t => dx F (x,t)) volume a b := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 F (y,t) :=
    tube isCompact_uIcc (fun t ht => (h t ht).eventually (by simp))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let K := closedBall x r ×ˢ uIcc a b
  have hc : ContinuousOn (dx F) K := fun q hq =>
    (dx_cont (hr' hq.1 _ hq.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod isCompact_uIcc).exists_bound_of_continuousOn hc
  have hi (y : X) (hy : y ∈ closedBall x r) :
      IntervalIntegrable (fun t => F (y,t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((hr' hy t ht).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hd : IntervalIntegrable (fun t => dx F (x,t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((dx_cont (h t ht)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y t => F (y,t)) (F' := fun y t => dx F (y,t)) (bound := fun _ => C)
    (closedBall_mem_nhds x hr) ?_ (hi x (mem_closedBall_self hr.le)) (intervalIntegrable_iff.mp hd).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_,hd⟩
  · filter_upwards [closedBall_mem_nhds x hr] with y hy using (intervalIntegrable_iff.mp (hi y hy)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact fun y hy => hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact fun y hy => dx_spec (q := (y,t)) (hr' hy t (uIoc_subset_uIcc ht))

theorem integral_partial (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 F (x,t)) (v : X) :
    fderiv ℝ (fun y => ∫ t in a..b, F (y,t)) x v =
      ∫ t in a..b, fderiv ℝ (fun y => F (y,t)) x v := by
  obtain ⟨hd,hi⟩ := integral_derivative h
  rw [hd.fderiv]
  let e := ContinuousLinearMap.apply ℝ ℝ v
  refine (e.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t ht
  have he : fderiv ℝ (fun y => F (y,t)) x = dx F (x,t) :=
    (dx_spec (q := (x,t)) (h t ht)).fderiv
  exact congrArg (fun M : X →L[ℝ] ℝ => M v) he.symm

end TruthMines.SubextremalKerrHorizonGluing.Parametric
