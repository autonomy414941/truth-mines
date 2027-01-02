/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
import Mathlib.Tactic

/-! # The common gradient on compact subsets of the expanded strip

The compact subsets split into two actual reflected patches. The
measurable gradient limit is locally integrable there and the
true gradients of the reference-centered scalar fields converge
to it in ordinary L¹. Subtracting the scalar reference does not
change the derivative.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerCenteredSigma_gradient (sigma:E₂→ℝ)(z:E₂):
    planarGradient (cornerCenteredSigma sigma) z=planarGradient sigma z:=by
  unfold planarGradient
  congr 1
  funext i
  unfold partialDeriv cornerCenteredSigma
  rw [fderiv_sub_const]

private theorem diskCover_vector_integrableOn {l u:ℝ}(D:NativeCornerStripDiskCover l u)
    (g:E₂→E₂)(hg:∀j,IntegrableOn g (ball (D.center j) (D.radius j)))
    {K:Set E₂}(hK:IsCompact K)(hKD:K⊆nativeCornerStrip l u):IntegrableOn g K:=by
  obtain ⟨s,hs⟩:=D.finite_subcover hK hKD
  exact (integrableOn_finset_iUnion.mpr (fun j _=>hg j)).mono_set hs

theorem cornerCommonGradient_centered_compact
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (q w sigma:ℕ→E₂→ℝ)(ψ:ℕ→ℕ)(g:E₂→E₂)
    (hA:∀j,CommonGradientDiskLimit q sigma ψ g (A.center j) (A.radius j))
    (hH:∀j,CommonGradientDiskLimit w sigma ψ g (H.center j) (H.radius j))
    {K:Set E₂}(hK:IsCompact K)(hKU:K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)):
    IntegrableOn g K ∧
      Tendsto (fun n=>∫z in K,‖planarGradient (cornerCenteredSigma (sigma (ψ n))) z-g z‖) atTop (𝓝 0):=by
  let K0:=K∩{z:E₂|z 1≤Real.pi/4}
  let K1:=K∩{z:E₂|Real.pi/4≤z 1}
  have hC:=PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) 1
  have hK0:IsCompact K0:=hK.inter_right (isClosed_le hC continuous_const)
  have hK1:IsCompact K1:=hK.inter_right (isClosed_le continuous_const hC)
  have hU0:K0⊆nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12):=by
    intro z hz
    have h:=hKU hz.1
    have h0:cornerExpandedLower<z 1:=h.1
    unfold cornerExpandedLower at h0
    have hz0:z 1≤Real.pi/4:=hz.2
    exact ⟨by linarith [Real.pi_pos],by linarith [hz0,Real.pi_pos]⟩
  have hU1:K1⊆nativeCornerStrip (Real.pi/12) (11*Real.pi/12):=by
    intro z hz
    have h:=hKU hz.1
    have hz1:Real.pi/4≤z 1:=hz.2
    have h1:z 1<2*Real.pi/3:=h.2
    exact ⟨by linarith [hz1,Real.pi_pos],by linarith [h1,Real.pi_pos]⟩
  have hu:K0∪K1=K:=by
    ext z
    change (z∈K∧z 1≤Real.pi/4)∨(z∈K∧Real.pi/4≤z 1)↔z∈K
    constructor
    · rintro (h|h)<;>exact h.1
    · intro h
      rcases le_total (z 1) (Real.pi/4) with g|g
      · exact Or.inl ⟨h,g⟩
      · exact Or.inr ⟨h,g⟩
  have hI0:=diskCover_vector_integrableOn A g (fun j=>(hA j).integrable) hK0 hU0
  have hI1:=diskCover_vector_integrableOn H g (fun j=>(hH j).integrable) hK1 hU1
  refine ⟨by rw [←hu];exact hI0.union hI1,?_⟩
  simp_rw [cornerCenteredSigma_gradient]
  obtain ⟨hE0,hL0⟩:=cornerCommonGradient_compact A q sigma ψ g hA hK0 hU0
  obtain ⟨hE1,hL1⟩:=cornerCommonGradient_compact H w sigma ψ g hH hK1 hU1
  let F:=fun n z=>‖planarGradient (sigma (ψ n)) z-g z‖
  have hL:Tendsto (fun n=>(∫z in K0,F n z)+(∫z in K1,F n z)) atTop (𝓝 0):=by
    simpa only [add_zero] using hL0.add hL1
  apply squeeze_zero' (Eventually.of_forall fun n=>integral_nonneg (fun _=>norm_nonneg _)) _ hL
  filter_upwards [hE0,hE1] with n hn hm
  rw [←hu]
  exact (nonneg_integral_union_bound hK0.measurableSet hK1.measurableSet hn hm
    (fun _=>norm_nonneg _)).2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
