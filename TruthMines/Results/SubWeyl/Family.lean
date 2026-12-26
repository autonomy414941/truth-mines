module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Smooth parameter integrals and divided differences

All changes of phase will take place in smooth finite-dimensional real
families. In particular the shift itself becomes a real parameter, with
the tangent phase at zero shift.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set MeasureTheory
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth jointly in the external variables and the argument. -/
def Joint (f : E → ℝ → F) := ContDiff ℝ ∞ (Function.uncurry f)

def part (f : E → ℝ → F) (x : E) (t : ℝ) := fderiv ℝ (fun y => f y t) x

namespace Joint

variable {f : E → ℝ → F}

theorem slice (h : Joint f) (x : E) : ContDiff ℝ ∞ (f x) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem eval (h : Joint f) (t : ℝ) : ContDiff ℝ ∞ (fun x => f x t) :=
  h.comp (contDiff_id.prodMk contDiff_const)

theorem diff (h : Joint f) (x : E) : Differentiable ℝ (f x) :=
  (h.slice x).differentiable (by simp)

theorem continuous (h : Joint f) : Continuous (Function.uncurry f) :=
  ContDiff.continuous h

theorem part_smooth (h : Joint f) : Joint (part f) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have hd : Differentiable ℝ (Function.uncurry f) := ContDiff.differentiable h (by simp)
  have he : Function.uncurry (part f) = fun p : E × ℝ =>
      (fderiv ℝ (Function.uncurry f) p).comp L := by
    ext1 p
    exact ((hd p).hasFDerivAt.comp (f := fun x => (x,p.2)) p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv
  rw [Joint,he]
  exact (contDiff_infty_iff_fderiv.mp h).2.clm_comp contDiff_const

theorem dx (h : Joint f) : Joint (fun x => _root_.deriv (f x)) := by
  have hd : Differentiable ℝ (Function.uncurry f) := ContDiff.differentiable h (by simp)
  have he : Function.uncurry (fun x => _root_.deriv (f x)) = fun p : E × ℝ =>
      fderiv ℝ (Function.uncurry f) p (0,1) := by
    ext1 p
    exact ((hd p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt.deriv
  rw [Joint,he]
  exact (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

theorem jet (h : Joint f) (j : ℕ) : Joint (fun x => iteratedDeriv j (f x)) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j ih => simp only [iteratedDeriv_succ]; exact ih.dx

variable [FiniteDimensional ℝ E]

theorem integral_deriv (h : Joint f) {S : Set ℝ} (hs : IsCompact S) (x : E) :
    HasFDerivAt (fun v => ∫ t in S, f v t) (∫ t in S, part f x t) x := by
  have hd := h.part_smooth
  obtain ⟨K,hk,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨C,hc⟩ := (hk.prod hs).exists_bound_of_continuousOn hd.continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => C) hx
    (Eventually.of_forall fun y => (h.slice y).continuous.aestronglyMeasurable)
    (ContinuousOn.integrableOn_compact hs (h.slice x).continuous.continuousOn)
    (hd.slice x).continuous.aestronglyMeasurable ?_
    (integrableOn_const hs.measure_ne_top) ?_
  · filter_upwards [ae_restrict_mem hs.measurableSet] with t ht
    exact fun y hy => hc (y,t) ⟨hy,ht⟩
  · exact Eventually.of_forall fun t y _ =>
      ((h.eval t).differentiable (by simp) y).hasFDerivAt

theorem integral_smooth {S : Set ℝ} (hs : IsCompact S) (h : Joint f) :
    ContDiff ℝ ∞ (fun v => ∫ t in S, f v t) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    simpa using continuous_parametric_integral_of_continuous h.continuous hs
      (μ := MeasureTheory.volume)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h.integral_deriv hs x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ t in S, f x t) = fun x => ∫ t in S, part f x t from
      funext fun x => (h.integral_deriv hs x).fderiv]
    exact ih h.part_smooth

end Joint

def secant (f : E → ℝ → ℝ) (p : E × ℝ) (x : ℝ) :=
  ∫ t in Icc (0:ℝ) 1, deriv (f p.1) (x+t*p.2)

variable {f : E → ℝ → ℝ}

theorem Joint.secant_smooth [FiniteDimensional ℝ E] (h : Joint f) : Joint (secant f) := by
  let g := fun (p : (E × ℝ) × ℝ) (t : ℝ) => deriv (f p.1.1) (p.2+t*p.1.2)
  have hg : Joint g := by
    let m := fun p : ((E × ℝ) × ℝ) × ℝ => (p.1.1.1,p.1.2+p.2*p.1.1.2)
    exact ContDiff.comp h.dx (show ContDiff ℝ ∞ m by unfold m; fun_prop)
  exact hg.integral_smooth isCompact_Icc

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem secant_zero (f : E → ℝ → ℝ) (a : E) : secant f (a,0) = deriv (f a) := by
  ext1 x
  simp [secant,Real.volume_real_Icc]

theorem Joint.secant_eq (h : Joint f) (a : E) (r x : ℝ) :
    r * secant f (a,r) x = f a (x+r) - f a x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u => f a (x+u*r)) (r*deriv (f a) (x+t*r)) t := by
    intro t
    have h₁ := ((hasDerivAt_id' t).mul_const r).const_add x
    simpa [mul_comm,Function.comp_def] using (h.diff a (x+t*r)).hasDerivAt.comp t h₁
  have hc : Continuous (fun t => r*deriv (f a) (x+t*r)) :=
    continuous_const.mul ((h.dx.slice a).continuous.comp (show Continuous (fun t => x+t*r) by fun_prop))
  simp only [secant,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 1)

end TruthMines.Results.SubWeyl
