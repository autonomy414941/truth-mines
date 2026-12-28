/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHessianLinear5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Pullback of a bilinear form by a continuous linear map, with both
physical vector arguments transformed. -/
def pullHess (L : Vec4→L[ℝ] Vec4) (H : Hess4) : Hess4 :=
  ((ContinuousLinearMap.compL ℝ Vec4 Vec4 ℝ).flip L).comp (H.comp L)

@[simp] lemma pullHess_apply (L : Vec4→L[ℝ] Vec4) (H : Hess4) (u v : Vec4) :
    pullHess L H u v=H (L u) (L v) := rfl

lemma pullHess_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {L : E→Vec4→L[ℝ] Vec4} {H : E→Hess4}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pullHess (L x) (H x)) U := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  simp only [pullHess_apply]
  exact (hH.clm_apply (hL.clm_apply contDiffOn_const)).clm_apply (hL.clm_apply contDiffOn_const)

lemma radialGradient_dot (S : CompactT2HorizonShell3) (q v : Vec4) :
    fderiv ℝ S.r_fn q v=@inner ℝ Vec4 _ (S.gradR4 q) v := by
  rw [chart4_frame v,map_sum]
  unfold CompactT2HorizonShell3.gradR4 pderiv4 Coordinate.partialAlong
  simp only [map_smul,smul_eq_mul,inner_sum,inner_smul_right,smul_eq_mul]
  exact sum_congr rfl fun i _ => by
    have h (k : Fin 4) : @inner ℝ Vec4 _ ((WithLp.equiv 2 (Fin 4→ℝ)).symm fun j =>
        fderiv ℝ S.r_fn q (basisVec4 j)) (basisVec4 k)=fderiv ℝ S.r_fn q (basisVec4 k) := by
      fin_cases k <;> simp [PiLp.inner_apply,basisVec4,EuclideanSpace.single]
    rw [h]

lemma retractSection_deriv_tangent (S : CompactT2HorizonShell3) {x : Vec4}
    (hx : x∈S.U_shell) (v : Vec4) :
    tangentProj4CLM S (retractSection S x) (fderiv ℝ (retractSection S) x v)=
      fderiv ℝ (retractSection S) x v := by
  apply tangentProj4CLM_fixed
  have hq := retractSection_mem S hx
  have hd := ((S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp))
  have hr := ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp x hr.hasFDerivAt
  have he : (fun z => S.r_fn (retractSection S z))=ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [S.isOpen_shell.mem_nhds hx] with z hz
    exact (retractSection_mem S hz).2
  have hz := (hasFDerivAt_const (𝕜:=ℝ) (x:=x) (c:=(0:ℝ))).congr_of_eventuallyEq he
  have heq := congr_arg (fun L : Grad4 => L v) (hh.unique hz)
  simpa [ContinuousLinearMap.comp_apply,radialGradient_dot] using heq

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
