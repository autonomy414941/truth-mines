/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.PolynomialSolves
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.EuclideanResolvent
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.PeriodicEhrling
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Continuity of the angular equation and weighted mean under uniform jets -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ContDiff NNReal Topology BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ

variable {m : ℕ} {α : ℝ≥0}

theorem angularMean_uniform_le (i j : ℕ) (u : EvenPeriodic2 m α) :
    ‖angularMeanCLM i j u‖≤u.uniformNorm := by
  change ‖angularIntegral i j u/angularMass i j‖≤u.uniformNorm
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (angularMass_pos i j)]
  apply (div_le_iff₀ (angularMass_pos i j)).2
  rw [← Real.norm_eq_abs,angularIntegral,angularMass,angularIntegral,← integral_const_mul]
  have h : Integrable (fun z=>u.uniformNorm*(angularWeight i j z*1)) (volume.restrict polarRectangle) :=
    ((angularWeight_continuous i j).mul continuous_const).continuousOn.integrableOn_compact
      polarRectangle_compact |>.const_mul _
  exact norm_integral_le_of_norm_le h (by
    filter_upwards [ae_restrict_mem polarRectangle_compact.isClosed.measurableSet] with z hz
    rw [norm_mul,Real.norm_of_nonneg (angularWeight_nonneg i j hz),mul_one,mul_comm u.uniformNorm]
    exact mul_le_mul_of_nonneg_left (u.norm_apply_le_uniformNorm z) (angularWeight_nonneg i j hz))

theorem uniformNorm_sub (u v : EvenPeriodic2 m α) :
    (u-v).uniformNorm=‖u.val.val.1 0-v.val.val.1 0‖ := by
  unfold EvenPeriodic2.uniformNorm
  congr 1

theorem angularMean_tendsto_jet0 (i j : ℕ) {u : ℕ→EvenPeriodic2 m α} {v : EvenPeriodic2 m α}
    (h : Tendsto (fun n=>(u n).val.val.1 0) atTop (𝓝 (v.val.val.1 0))) :
    Tendsto (fun n=>angularMeanCLM i j (u n)) atTop (𝓝 (angularMeanCLM i j v)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h ε hε
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_eq_norm,← map_sub]
  exact (angularMean_uniform_le i j (u n-v)).trans_lt (by
    rw [uniformNorm_sub,BoundedContinuousFunction.norm_def,BoundedContinuousFunction.dist_eq_iSup]
    have he := hN n hn
    rw [BoundedContinuousFunction.dist_eq_iSup] at he
    simpa only [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.coe_zero,Pi.zero_apply,sub_zero,dist_zero_right,dist_eq_norm] using he)

theorem angularUniformNorm_tendsto_zero {u : ℕ→EvenPeriodic2 m α}
    (h : Tendsto (fun n=>(u n).val.val.1 0) atTop (𝓝 ((0:EvenPeriodic2 m α).val.val.1 0))) :
    Tendsto (fun n=>(u n).uniformNorm) atTop (𝓝 0) := by
  have h0 : (0:EvenPeriodic2 m α).val.val.1 0=0 := by
    ext z : 1
    rw [← (0:EvenPeriodic2 m α).val.iteratedFDeriv_eq_jet]
    change iteratedFDeriv ℝ 0 (0:Plane→ℝ) z=0
    simp
  rw [h0] at h
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h ε hε
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_zero_right,Real.norm_of_nonneg (EvenPeriodic2.uniformNorm_nonneg _) ,EvenPeriodic2.uniformNorm,BoundedContinuousFunction.norm_def]
  exact hN n hn

private theorem partial_twice_eq_hessian (u : EvenPeriodic2 (m+2) α) (z v : Plane) :
    fderiv ℝ (fun x=>fderiv ℝ (u : Plane→ℝ) x v) z v=
      iteratedFDeriv ℝ 2 (u : Plane→ℝ) z ![v,v] := by
  have he : (fun x=>fderiv ℝ (u : Plane→ℝ) x v) =
    (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ (u : Plane→ℝ) := rfl
  have hD : ContDiff ℝ 1 (fderiv ℝ (u : Plane→ℝ)) := u.contDiff.fderiv_right
    (by exact_mod_cast (show 2≤m+2 by omega))
  rw [he,((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    ((hD.differentiable (by simp) z).hasFDerivAt)).fderiv,iteratedFDeriv_two_apply]
  rfl

private theorem partialXX_eq_hessian (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    partialX (partialX u) z=iteratedFDeriv ℝ 2 (u : Plane→ℝ) z ![(1,0),(1,0)] :=
  partial_twice_eq_hessian u z (1,0)

private theorem partialYY_eq_hessian (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    partialY (partialY u) z=iteratedFDeriv ℝ 2 (u : Plane→ℝ) z ![(0,1),(0,1)] :=
  partial_twice_eq_hessian u z (0,1)

def AngularJetsConverge (u : ℕ→EvenPeriodic2 m α) (v : EvenPeriodic2 m α) : Prop :=
  ∀ n : Fin (m+1),Tendsto (fun r=>(u r).val.val.1 n) atTop (𝓝 (v.val.val.1 n))

private theorem angularJets_eval {u : ℕ→EvenPeriodic2 m α} {v : EvenPeriodic2 m α}
    (h : AngularJetsConverge u v) (n : Fin (m+1)) (z : Plane) (e : Fin n.val→Plane) :
    Tendsto (fun r=>iteratedFDeriv ℝ n.val (u r : Plane→ℝ) z e) atTop
      (𝓝 (iteratedFDeriv ℝ n.val (v : Plane→ℝ) z e)) := by
  have hh := (continuous_eval_const z).continuousAt.tendsto.comp (h n)
  have hhh := (continuous_eval_const e).continuousAt.tendsto.comp hh
  change Tendsto (fun r=>(u r).val.val.1 n z e) atTop (𝓝 (v.val.val.1 n z e)) at hhh
  simpa only [← BoundedHolder.iteratedFDeriv_eq_jet,EvenPeriodic2.coe_val] using hhh

/-- The actual angular operator is continuous pointwise on the open
polar rectangle under uniform convergence of the first two jets.
No division at a pole is needed in this limiting argument. -/
theorem angularOperator_tendsto_nonpolar (hα : 0<α) (hα₁ : α≤1) (i j : ℕ) (k ν : ℝ)
    {u : ℕ→EvenPeriodic2 (m+2) α} {v : EvenPeriodic2 (m+2) α} (h : AngularJetsConverge u v)
    (x y : ℝ) (hx : Real.sin x≠0) (hy : Real.sin y≠0) :
    Tendsto (fun r=>weightedAngularOperator hα hα₁ i j k ν (u r) (x,y)) atTop
      (𝓝 (weightedAngularOperator hα hα₁ i j k ν v (x,y))) := by
  let z : Plane := (x,y)
  have h0 := tendsto_eval_of_tendsto_jet0 (h 0) z
  have hx1 := angularJets_eval h ⟨1,by omega⟩ z (fun _=>(1,0))
  have hy1 := angularJets_eval h ⟨1,by omega⟩ z (fun _=>(0,1))
  have hx2 := angularJets_eval h ⟨2,by omega⟩ z ![(1,0),(1,0)]
  have hy2 := angularJets_eval h ⟨2,by omega⟩ z ![(0,1),(0,1)]
  have hX : Tendsto (fun r=>partialX (u r) z) atTop (𝓝 (partialX v z)) := by
    simpa only [iteratedFDeriv_one_apply,partialX] using hx1
  have hY : Tendsto (fun r=>partialY (u r) z) atTop (𝓝 (partialY v z)) := by
    simpa only [iteratedFDeriv_one_apply,partialY] using hy1
  have hXX : Tendsto (fun r=>partialX (partialX (u r)) z) atTop (𝓝 (partialX (partialX v) z)) := by
    simpa only [partialXX_eq_hessian] using hx2
  have hYY : Tendsto (fun r=>partialY (partialY (u r)) z) atTop (𝓝 (partialY (partialY v) z)) := by
    simpa only [partialYY_eq_hessian] using hy2
  simp_rw [weightedAngularOperator_apply_of_nonpolar hα hα₁ i j k ν _ x y hx hy]
  exact ((((hXX.add (hX.const_mul ((i:ℝ)*(Real.cos x/Real.sin x)))).const_mul (k^2)).add hYY).add
    (hY.const_mul ((j:ℝ)*(Real.cos y/Real.sin y)))).sub (h0.const_mul ν)

/-- Limits of native solutions whose right sides converge uniformly
satisfy the actual operator equation everywhere, including the poles,
by continuity and the real period and reflection symmetries. -/
theorem angularOperator_eq_of_jetLimit (hα : 0<α) (hα₁ : α≤1) (i j : ℕ) (k ν : ℝ)
    {u : ℕ→EvenPeriodic2 (m+2) α} {v : EvenPeriodic2 (m+2) α}
    {f : EvenPeriodic2 m α} (hu : AngularJetsConverge u v)
    (hf : ∀ z : Plane,Tendsto (fun n=>weightedAngularOperator hα hα₁ i j k ν (u n) z) atTop (𝓝 (f z))) :
    weightedAngularOperator hα hα₁ i j k ν v=f := by
  let L := weightedAngularOperator (m:=m) hα hα₁ i j k ν
  have he : EqOn (L v) f polarInterior := by
    intro z hz
    obtain ⟨x,y⟩ := z
    exact tendsto_nhds_unique (angularOperator_tendsto_nonpolar hα hα₁ i j k ν hu x y
      (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne' (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne') (hf (x,y))
  have hc := he.closure (L v).contDiff.continuous f.contDiff.continuous
  rw [polarInterior,closure_prod_eq,closure_Ioo Real.pi_pos.ne,← polarRectangle] at hc
  change L v=f
  ext z
  obtain ⟨w,hw,hr⟩ := exists_polarRepresentative (m:=m) (α:=α) z
  exact (hr (L v)).trans ((hc hw).trans (hr f).symm)

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
