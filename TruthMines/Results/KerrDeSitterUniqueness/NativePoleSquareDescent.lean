/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.SmoothDivision.WhitneyEven
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-! Local form of Whitney's smooth even-function theorem, and the
smooth inverse of a positive quadratic distance factor. The actual
one-sided profile in the area variable has a genuine smooth extension
if its pullback is smooth and even in a signed normal coordinate.
No parity of an arbitrary smooth meridian is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.SmoothDivision

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- Local even smooth data admit a global smooth representative in the
square variable, agreeing with the original signed data near zero. -/
theorem local_even_square_germ {r:ℝ}(hr:0<r)(f:ℝ→ℝ)
    (hf:ContDiffOn ℝ ∞ f (Ioo (-r) r))
    (he:∀y∈Ioo (-r) r,f (-y)=f y):
    ∃g:ℝ→ℝ,ContDiff ℝ ∞ g∧∀ᶠ y in 𝓝 (0:ℝ),f y=g (y^2) := by
  let b:ContDiffBump (0:ℝ):=⟨r/4,r/2,by positivity,by linarith⟩
  let F:=fun y:ℝ=>b y*f y
  have fs:ContDiff ℝ ∞ F:=by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h:y∈tsupport (b:ℝ→ℝ)
    · rw [b.tsupport_eq] at h
      have hdist:|y|≤r/2:=by simpa [Metric.mem_closedBall,Real.dist_eq] using h
      have hy:y∈Ioo (-r) r:=by
        rw [abs_le] at hdist
        exact ⟨by linarith [hdist.1],by linarith [hdist.2]⟩
      exact b.contDiffAt.mul (hf.contDiffAt (isOpen_Ioo.mem_nhds hy))
    · have E:(b:ℝ→ℝ)=ᶠ[𝓝 y] 0:=notMem_tsupport_iff_eventuallyEq.mp h
      have A:F=ᶠ[𝓝 y] (fun _:ℝ=>(0:ℝ)):=E.mono fun z hz=>by
        change b z=0 at hz
        simp [F,hz]
      exact contDiffAt_const.congr_of_eventuallyEq A
  let Q:=fun y:ℝ=>(F y+F (-y))/2
  have QS:ContDiff ℝ ∞ Q:=(fs.add (fs.comp contDiff_id.neg)).div_const 2
  have Qeven:Function.Even Q:=by intro y; simp only [Q,neg_neg];ring
  obtain ⟨g,gs,gval⟩:=exists_contDiff_comp_sq_of_even QS Qeven
  refine ⟨g,gs,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<r/4 by positivity)] with y hy
  have habs:|y|<r/4:=by simpa [Metric.mem_ball,Real.dist_eq] using hy
  have hwin:y∈Ioo (-r) r:=by
    rw [abs_lt] at habs
    exact ⟨by linarith [habs.1],by linarith [habs.2]⟩
  have b1:b y=1:=b.one_of_mem_closedBall (by
    change dist y (0:ℝ)≤r/4
    simpa [Real.dist_eq] using habs.le)
  have b2:b (-y)=1:=b.one_of_mem_closedBall (by
    change dist (-y) (0:ℝ)≤r/4
    simpa [Real.dist_eq] using habs.le)
  rw [←gval y]
  simp only [Q,F,b1,b2,one_mul,he y hwin]
  ring

/-- A genuine positive quadratic distance factor carries signed smooth
even data to a smooth germ in the (one-sided) distance variable. The
input profile is matched on a whole positive germ, not merely along a
sequence. Its value at the collapsed endpoint is retained. -/
theorem local_even_weighted_square_descent {r:ℝ}(hr:0<r)
    (f A P:ℝ→ℝ)
    (hf:ContDiffOn ℝ ∞ f (Ioo (-r) r))
    (he:∀y∈Ioo (-r) r,f (-y)=f y)
    (hA:ContDiff ℝ ∞ A)(hAe:Function.Even A)(hA0:0<A 0)
    (hP0:P 0=f 0)
    (hP:∀ᶠ y in 𝓝[>] (0:ℝ),P (y^2*A y)=f y):
    ∃G:ℝ→ℝ,ContDiffAt ℝ ∞ G 0∧G 0=P 0∧G=ᶠ[𝓝[>] (0:ℝ)] P := by
  obtain ⟨g,gs,gval⟩:=local_even_square_germ hr f hf he
  obtain ⟨a,aSmooth,aval⟩:=exists_contDiff_comp_sq_of_even hA hAe
  have a0:a 0=A 0:=by simpa using (aval 0).symm
  have ap:0<a 0:=a0.symm ▸ hA0
  let h:=fun w:ℝ=>w*a w
  have hs:ContDiffAt ℝ ∞ h 0:=contDiffAt_id.mul aSmooth.contDiffAt
  have hz:h 0=0:=by simp [h]
  have dh:HasDerivAt h (a 0) 0:=by
    simpa [h] using ((hasDerivAt_id (0:ℝ)).fun_mul
      ((aSmooth.differentiable (by simp) 0).hasDerivAt))
  let d:=dh.hasFDerivAt_equiv ap.ne'
  let w:=hs.localInverse d (by simp)
  have ws:ContDiffAt ℝ ∞ w 0:=by
    rw [←hz]
    exact hs.to_localInverse d (by simp)
  have L:∀ᶠ s in 𝓝 (0:ℝ),w (h s)=s:=
    (hs.hasStrictFDerivAt' d (by simp)).eventually_left_inverse
  have R:∀ᶠ s in 𝓝 (0:ℝ),h (w s)=s:=by
    rw [←hz]
    exact (hs.hasStrictFDerivAt' d (by simp)).eventually_right_inverse
  have w0:w 0=0:=by simpa only [hz] using L.self_of_nhds
  have wt:Tendsto w (𝓝 (0:ℝ)) (𝓝 0):=by
    simpa only [w0] using ws.continuousAt.tendsto
  have Apos:∀ᶠ s in 𝓝 (0:ℝ),0<a (w s):=
    wt.eventually (aSmooth.continuous.continuousAt.tendsto.eventually (eventually_gt_nhds ap))
  have wp:∀ᶠ s in 𝓝[>] (0:ℝ),0<w s:=by
    filter_upwards [self_mem_nhdsWithin,R.filter_mono nhdsWithin_le_nhds,
      Apos.filter_mono nhdsWithin_le_nhds] with s sp hs ha
    have hh:0<w s*a (w s):=by
      change 0<h (w s)
      rw [hs]
      exact sp
    exact pos_of_mul_pos_left hh ha.le
  have wr:Tendsto (fun s=>Real.sqrt (w s)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,wp.mono fun s hs=>Real.sqrt_pos.2 hs⟩
    have J:Tendsto Real.sqrt (𝓝 (0:ℝ)) (𝓝 0):=by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x:=0)).tendsto
    change Tendsto (Real.sqrt ∘ w) _ _
    exact J.comp (wt.mono_left nhdsWithin_le_nhds)
  let G:=fun s:ℝ=>g (w s)
  refine ⟨G,gs.contDiffAt.comp 0 ws,?_,?_⟩
  · rw [show G 0=g 0 by simp [G,w0],hP0]
    simpa using gval.self_of_nhds.symm
  · filter_upwards [wp,R.filter_mono nhdsWithin_le_nhds,wr.eventually hP,
      wr.eventually (gval.filter_mono nhdsWithin_le_nhds)] with s sp hs hp hg
    have hsq:Real.sqrt (w s)^2=w s:=Real.sq_sqrt sp.le
    have heq:Real.sqrt (w s)^2*A (Real.sqrt (w s))=s:=by
      rw [aval,hsq]
      exact hs
    calc
      G s=g (Real.sqrt (w s)^2):=by rw [hsq]
      _=f (Real.sqrt (w s)):=hg.symm
      _=P (Real.sqrt (w s)^2*A (Real.sqrt (w s))):=hp.symm
      _=P s:=congrArg P heq

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
