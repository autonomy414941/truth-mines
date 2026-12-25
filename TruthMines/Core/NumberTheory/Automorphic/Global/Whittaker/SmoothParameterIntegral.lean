/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Smooth parameter integration with actual dominated jets

In smooth compact Whittaker synthesis, differentiation of a vector
orbit is bounded by polynomially weighted Schwartz seminorms.
The all-orders parameter integration statement packages the genuine
Bochner differentiation criterion in a finite-dimensional matrix chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {Z A E : Type*} [MeasurableSpace Z] {μ : Measure Z}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 900000 in
/-- Smoothness under the integral with locally dominated actual jets.
We apply the Bochner differentiation criterion to evaluations of the
multilinear jets; the finite-dimensional source makes smoothness of
all continuous-linear evaluations equivalent to smoothness of the
operator-valued derivative. -/
theorem contDiffOn_integral_dominatedJets
    {s : Set A} (hs : IsOpen s)
    (f : A→Z→E) (J : A→Z→FormalMultilinearSeries ℝ A E)
    (hzero : ∀ x∈s,∀ z,(J x z 0).curry0=f x z)
    (hderiv : ∀ m : ℕ,∀ x∈s,∀ z,
      HasFDerivAt (fun y=>J y z m) (J x z (m+1)).curryLeft x)
    (hI : ∀ m : ℕ,∀ x∈s,Integrable (fun z=>J x z m) μ)
    (hdom : ∀ m : ℕ,∀ x∈s,∃ t∈𝓝 x,t⊆s∧∃ b : Z→ℝ,Integrable b μ ∧
      ∀ᵐ z ∂μ,∀ y∈t,‖J y z (m+1)‖≤b z) :
    ContDiffOn ℝ ∞ (fun x=>∫ z,f x z ∂μ) s ∧
      ∀ m (x : A),x∈s→∀ w : Fin m→A,
        iteratedFDeriv ℝ m (fun x=>∫ z,f x z ∂μ) x w=∫ z,J x z m w ∂μ := by
  let F (m : ℕ) (w : Fin m→A) (x : A) := ∫ z,J x z m w ∂μ
  have hcalc (m : ℕ) (w : Fin m→A) (x : A) (hx : x∈s) :
      ∃ D : A→L[ℝ] E,HasFDerivAt (F m w) D x ∧
        ∀ v,D v=F (m+1) (Fin.cons v w) x := by
    let eval : (A [×m]→L[ℝ] E)→L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ E w
    let D (x : A) (z : Z) := eval.comp (J x z (m+1)).curryLeft
    have hd (y : A) (hy : y∈s) (z : Z) :
        HasFDerivAt (fun a=>J a z m w) (D y z) y :=
      eval.hasFDerivAt.comp y (hderiv m y hy z)
    have hmeas (y : A) (hy : y∈s) :
        AEStronglyMeasurable (fun z=>J y z m w) μ :=
      eval.continuous.comp_aestronglyMeasurable (hI m y hy).aestronglyMeasurable
    have hi : Integrable (fun z=>J x z m w) μ := eval.integrable_comp (hI m x hx)
    have hm : AEStronglyMeasurable (D x) μ := by
      have hc : Continuous (fun q : A [×(m+1)]→L[ℝ] E=>eval.comp q.curryLeft) :=
        (ContinuousLinearMap.compL ℝ A (A [×m]→L[ℝ] E) E eval).continuous.comp
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1)=>A) E).continuous
      exact hc.comp_aestronglyMeasurable (hI (m+1) x hx).aestronglyMeasurable
    obtain ⟨t,ht,hts,b,hb,hbd⟩ := hdom m x hx
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ht
    have hlip : ∀ᵐ z ∂μ,LipschitzOnWith (Real.nnabs (‖eval‖*b z))
        (fun a=>J a z m w) (Metric.ball x r) := by
      filter_upwards [hbd] with z hz
      apply (convex_ball x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (fun y hy=>(hd y (hts (hball hy)) z).hasFDerivWithinAt)
      intro y hy
      rw [←NNReal.coe_le_coe,coe_nnnorm,Real.coe_nnabs]
      calc
        ‖D y z‖≤‖eval‖*‖(J y z (m+1)).curryLeft‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖eval‖*‖J y z (m+1)‖ := by rw [ContinuousMultilinearMap.curryLeft_norm]
        _ ≤ ‖eval‖*b z := mul_le_mul_of_nonneg_left (hz y (hball hy)) (ContinuousLinearMap.opNorm_nonneg eval)
        _ ≤ |‖eval‖*b z| := le_abs_self _
    obtain ⟨hiD,hdI⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
      (Metric.ball_mem_nhds x hr)
      (Filter.Eventually.mono (hs.mem_nhds hx) fun y hy=>hmeas y hy)
      hi hm hlip (hb.const_mul ‖eval‖) (Eventually.of_forall fun z=>hd x hx z)
    refine ⟨∫ z,D x z ∂μ,hdI,fun v=>?_⟩
    rw [ContinuousLinearMap.integral_apply hiD]
    rfl
  have hdiff (m : ℕ) (w : Fin m→A) : DifferentiableOn ℝ (F m w) s :=
    fun x hx=>(hcalc m w x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  have hderivF (m : ℕ) (w : Fin m→A) (v : A) (x : A) (hx : x∈s) :
      fderiv ℝ (F m w) x v = F (m+1) (Fin.cons v w) x := by
    obtain ⟨D,hD,hE⟩ := hcalc m w x hx
    rw [hD.fderiv,hE]
  have hsm (k : ℕ) : ∀ (m : ℕ) (w : Fin m→A), ContDiffOn ℝ k (F m w) s := by
    induction k with
    | zero =>
      intro m w
      exact (contDiffOn_zero).mpr (hdiff m w).continuousOn
    | succ k ih =>
      intro m w
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨hdiff m w,by simp,?_⟩
      apply contDiffOn_clm_apply.mpr
      intro v
      exact (ih (m+1) (Fin.cons v w)).congr (fun x hx=>hderivF m w v x hx)
  let f₀ (x : A) := ∫ z,f x z ∂μ
  have hf₀ : ContDiffOn ℝ ∞ f₀ s := by
    refine (contDiffOn_infty.mpr fun k=>hsm k 0 0).congr ?_
    intro x hx
    exact integral_congr_ae (Eventually.of_forall fun z=>(hzero x hx z).symm)
  refine ⟨hf₀,?_⟩
  intro m
  induction m with
  | zero =>
    intro x hx w
    rw [iteratedFDeriv_zero_apply]
    have hw : w=0 := Subsingleton.elim _ _
    rw [hw]
    exact integral_congr_ae (Eventually.of_forall fun z=>(hzero x hx z).symm)
  | succ m ih =>
    intro x hx w
    let v := w 0
    let t := Fin.tail w
    let ev : (A [×m]→L[ℝ]E)→L[ℝ]E := ContinuousMultilinearMap.apply ℝ _ E t
    let T := iteratedFDeriv ℝ m f₀
    have hT : DifferentiableAt ℝ T x :=
      (((hf₀.contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right
        (m:=1) (i:=m) (by simp)).differentiableAt (by simp))
    have he := ev.hasFDerivAt.comp x hT.hasFDerivAt
    have heq : (fun y=>T y t)=ᶠ[𝓝 x] F m t := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact ih y hy t
    have hE : fderiv ℝ (F m t) x=ev.comp (fderiv ℝ T x) := by
      rw [←heq.fderiv_eq]
      exact he.fderiv
    change iteratedFDeriv ℝ (m+1) f₀ x w=F (m+1) w x
    rw [iteratedFDeriv_succ_apply_left]
    calc
      _ = fderiv ℝ (F m t) x v := by rw [hE]; rfl
      _ = F (m+1) (Fin.cons v t) x := hderivF m t v x hx
      _ = _ := by rw [show Fin.cons v t=w from Fin.cons_self_tail w]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
