/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingHessianContraction
public import TruthMines.Results.BlackRingRigidity.ReferenceWitness
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Native scalar covariant Hessian and its transformation under the
actual local chart. No independent Hessian data are postulated. -/

@[expose] public noncomputable section
open Set Matrix Filter Topology TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel

def scalarHessian (g : MetricField) (f : E → ℝ) (x : E) : Matrix I I ℝ :=
  fun i j => D i (D j f) x-
    ∑ k, Coordinate.christoffel D g x k i j*D k f x

private def projCLM (i : I) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem coordFrame (u : E) : u=∑ i:I,projCLM i u • e i := by
  ext j
  simp [projCLM,e,Finset.sum_apply,Pi.single_apply]

theorem chartJac_eta (ν : ℝ) (x : E) (i : I) :
    chartJac ν x 2 i=D i ringEta x := by
  change fderiv ℝ (fun y=>chart ν y 2) x (e i)=fderiv ℝ ringEta x (e i)
  rfl

theorem etaHessian_pullback_matrix {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈slit ν) :
    scalarHessian (reference ν) ringEta x =
      (chartJac ν x).transpose*(Matrix.of fun i j=> -Coordinate.christoffel D (metric ν) (chart ν x) 2 i j)*
        chartJac ν x := by
  have hf := chart_smooth ν
  have hpb (z : E) (hz : z∈slit ν) :
      reference ν z=(chartJac ν z).transpose*metric ν (chart ν z)*chartJac ν z :=
    (chart_pullback hν hν1 hz).symm
  have hn : (reference ν x).det≠0 := (reference_det_neg hν hν1 hx.1).ne
  have hN : (metric ν (chart ν x)).det≠0 := metric_det_ne hν hν1 (chart_mapsTo hν hν1 hx)
  ext i j
  have h := Coordinate.christoffel_pullback e projCLM coordFrame (slit_open ν) (belt_open ν)
    hf (fun z hz=>chart_mapsTo hν hν1 hz) (metric_smooth ν)
    (fun z _=>metric_symmetric ν z) hpb hx hn hN 2 i j
  change D i (fun z=>chartJac ν z 2 j) x =
    (∑ k,chartJac ν x 2 k*Coordinate.christoffel D (reference ν) x k i j)-
    ∑ a,∑ b,Coordinate.christoffel D (metric ν) (chart ν x) 2 a b*
      chartJac ν x a i*chartJac ν x b j at h
  simp only [chartJac_eta] at h
  rw [scalarHessian,Coordinate.pullback_entry]
  simp only [Matrix.of_apply,Fin.sum_univ_five] at h ⊢
  linear_combination h

theorem form_pullback (J G : Matrix I I ℝ) (u v : E) :
    form (Jᵀ*G*J) u v=form G (J*ᵥu) (J*ᵥv) := by
  rw [form_dot,form_dot,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec u,vecMul_transpose]

theorem etaHessian_pullback {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x u : E}
    (hx : x∈slit ν) :
    form (scalarHessian (reference ν) ringEta x) u u =
      etaHessian ν (chart ν x) (chartJac ν x *ᵥ u) := by
  rw [etaHessian_pullback_matrix hν hν1 hx,form_pullback]
  rfl

/-- The nonlinear reparametrization contributes only a normal-normal
term to the Hessian, which vanishes on the tangent plane. -/
theorem rhoHessian_tangent {ν : ℝ} (hν : 0<ν) {g : MetricField} {x u : E}
    (hx : x∈ringRegular) (hu : ∑ i,D i ringEta x*u i=0) :
    form (scalarHessian g (rho ν) x) u u =
      (1/(ν*(ringEta x)^2))*form (scalarHessian g ringEta x) u u := by
  let c := fun y : E => 1/(ν*(ringEta y)^2)
  have hη : ∀ z∈ringRegular, ringEta z≠0 := fun z hz=>by linarith [ringEta_le_neg_one hz]
  have hc : ContDiffOn ℝ ∞ c ringRegular :=
    contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_ringEta.pow 2))
      (fun z hz=>mul_ne_zero hν.ne' (pow_ne_zero _ (hη z hz)))
  have hD (i : I) : ContDiffOn ℝ ∞ (D i ringEta) ringRegular :=
    ((contDiffOn_ringEta.fderiv_of_isOpen ringRegular_open (by simp)).clm_apply contDiffOn_const)
  have hfirst (i : I) : D i (rho ν) =ᶠ[𝓝 x] (fun y=>c y*D i ringEta y) := by
    filter_upwards [ringRegular_open.mem_nhds hx] with y hy
    rw [D_rho_eta hν hy]
    unfold c
    ring
  have hsec (i j : I) :
      D i (D j (rho ν)) x = D i c x*D j ringEta x+c x*D i (D j ringEta) x := by
    change Coordinate.partialAlong e i (D j (rho ν)) x = _
    rw [Coordinate.partialAlong_congr_nhds e (hfirst j) i,
      Coordinate.partialAlong_mul e
        ((hc.contDiffAt (ringRegular_open.mem_nhds hx)).differentiableAt (by simp))
        (((hD j).contDiffAt (ringRegular_open.mem_nhds hx)).differentiableAt (by simp)) i]
    rfl
  have hh (i j : I) :
      scalarHessian g (rho ν) x i j =
        c x*scalarHessian g ringEta x i j+D i c x*D j ringEta x := by
    have hDρ (k : I) : D k (rho ν) x=c x*D k ringEta x := (hfirst k).eq_of_nhds
    simp only [scalarHessian,hsec,hDρ,mul_sub,Finset.mul_sum,Fin.sum_univ_five]
    ring
  simp only [form,hh,add_mul,Finset.sum_add_distrib]
  have hz : (∑ i,D i c x*u i)*(∑ j,D j ringEta x*u j)=0 := by rw [hu,mul_zero]
  unfold c at *
  simp only [Fin.sum_univ_five] at *
  linear_combination hz

end TruthMines.Results.BlackRingRigidity.RingModel
