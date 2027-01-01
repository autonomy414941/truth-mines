/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularEdgeWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualTracelessLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerActualTracelessLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import Mathlib.Tactic

/-! # Conditional static edge Neumann algebra

The interior scalar equations give the same energy equation for both
regular choices, provided the density is positive. The actual polynomial
diagonal traceless source is invariant under the interchange of the two
logarithmic fields. At a signed edge, *assuming* C² density and C¹
regular fields, reflection forces the relevant edge jets to vanish;
continuity of the polynomial traceless identity then gives the claimed
normal derivative. No edge regularity is deduced here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem static_planar_norm_sq (f:E₂→ℝ)(z:E₂):
    ‖planarGradient f z‖^2=∑i:Fin 2,(partialDeriv i f z)^2:=by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [planarGradient,Real.norm_eq_abs,sq_abs]

/-- The two actual regular-field choices satisfy the same static
energy identity, and the polynomial diagonal traceless source is
unchanged by interchanging them. -/
theorem cornerStatic_regularFields_energy_traceless {U:Set E₂}(hU:IsOpen U)
    {q p σ Q:E₂→ℝ}(hq:ContDiffOn ℝ ∞ q U)(hp:ContDiffOn ℝ ∞ p U)
    (hσ:ContDiffOn ℝ ∞ σ U)(hpos:∀z∈U,0<q z)
    (hQ:∀z∈U,Δ q z= -Q z*q z)
    (hP:∀z∈U,Δ p z=cornerStaticDrift q p z-Q z/2)
    (hS:∀z∈U,Δ σ z= -cornerStaticDrift q p z-‖planarGradient p z‖^2):
    let a:=fun z=>Real.log (q z)-p z
    ∀z∈U,
      -(Δ (fun w=>σ w+a w) z)=‖planarGradient a z‖^2+Q z/2 ∧
      -(Δ (fun w=>σ w+p w) z)=‖planarGradient p z‖^2+Q z/2 ∧
      cornerStaticTracelessSource q a σ z=cornerStaticTracelessSource q p σ z:=by
  intro a
  obtain ⟨ha,hEq⟩:=cornerStatic_regularFields_divergence hU hq hp hpos hQ hP
  intro z hz
  have qs:=hq.contDiffAt (hU.mem_nhds hz)
  have ps:=hp.contDiffAt (hU.mem_nhds hz)
  have ss:=hσ.contDiffAt (hU.mem_nhds hz)
  have as:=ha.contDiffAt (hU.mem_nhds hz)
  have hqn: q z≠0:=(hpos z hz).ne'
  have hA(i:Fin 2):partialDeriv i a z=partialDeriv i q z/q z-partialDeriv i p z:=by
    change partialDeriv i (fun w=>Real.log (q w)-p w) z=_
    rw [partialDeriv_sub ((qs.log hqn).differentiableAt (by simp))
      (ps.differentiableAt (by simp)),partial_log_at (qs.differentiableAt (by simp)) hqn i]
  have hLa:Δ (fun w=>σ w+a w) z=Δ σ z+Δ a z:=
    (ss.of_le (by simp)).laplacian_add (as.of_le (by simp))
  have hLp:Δ (fun w=>σ w+p w) z=Δ σ z+Δ p z:=
    (ss.of_le (by simp)).laplacian_add (ps.of_le (by simp))
  have hAeq:Δ a z=cornerStaticDrift q a z-Q z/2:=(hEq z hz).1
  refine ⟨?_,?_,?_⟩
  · rw [hLa,hS z hz,hAeq,static_planar_norm_sq,static_planar_norm_sq]
    unfold cornerStaticDrift
    simp only [Fin.sum_univ_two]
    rw [hA 0,hA 1]
    ring
  · rw [hLp,hS z hz,hP z hz]
    ring
  · unfold cornerStaticTracelessSource cornerTracelessFirstPair
    rw [hA 0,hA 1]
    field_simp [hqn]
    ring

private theorem edgeReflection_fixed {z:E₂}{e:ℝ}(hz:z 1=e):
    polarAffine 0 (2*e) true z=z:=by
  have H:=polarAffine_coords 0 (2*e) true z
  ext i
  fin_cases i
  · simpa using H.1
  · change (polarAffine 0 (2*e) true z) 1=z 1
    rw [H.2]
    simp only [ite_true]
    linarith

private theorem edge_partial_reflection_germ {f:E₂→ℝ}{z:E₂}{e k:ℝ}
    (hz:z 1=e)(hf:ContDiffAt ℝ 1 f z)
    (hpar:f∘polarAffine 0 (2*e) true=ᶠ[𝓝 z]fun w=>k*f w)(i:Fin 2):
    (fun w=>polarSign true i*partialDeriv i f (polarAffine 0 (2*e) true w))=ᶠ[𝓝 z]
      fun w=>k*partialDeriv i f w:=by
  let R:=polarAffine 0 (2*e) true
  have hfix:R z=z:=edgeReflection_fixed hz
  have ht:Tendsto R (𝓝 z) (𝓝 z):=by
    have J:Tendsto R (𝓝 z) (𝓝 (R z)):=
      (polarAffine_smooth 0 (2*e) true).continuous.continuousAt
    rwa [hfix] at J
  have hv:∀ᶠ w in 𝓝 z,ContDiffAt ℝ 1 f w:=hf.eventually (by simp)
  have hvR:∀ᶠ w in 𝓝 z,ContDiffAt ℝ 1 f (R w):=ht.eventually hv
  filter_upwards [hv,hvR,hpar.eventuallyEq_nhds] with w hw hwR he
  have H:partialDeriv i (f∘R) w=partialDeriv i (fun x=>k*f x) w:=by
    unfold partialDeriv
    rw [he.fderiv_eq]
  have hmul:partialDeriv i (fun x=>k*f x) w=k*partialDeriv i f w:=by
    unfold partialDeriv
    rw [((hw.differentiableAt (by simp)).hasFDerivAt.const_mul k).fderiv]
    rfl
  rw [polarAffine_partial 0 (2*e) true (hwR.differentiableAt (by simp)) i,hmul] at H
  exact H

/-- The diagonal second jets and tangential first jet of the signed
odd density vanish at the fixed edge. These conclusions use the
stipulated C² regularity of the density across the edge. -/
theorem cornerStatic_odd_density_edge_jets {q:E₂→ℝ}{z:E₂}{e:ℝ}
    (hz:z 1=e)(hq:ContDiffAt ℝ 2 q z)
    (hodd:q∘polarAffine 0 (2*e) true=ᶠ[𝓝 z]fun w=> -q w):
    q z=0∧partialDeriv 0 q z=0∧
      partialDeriv 0 (partialDeriv 0 q) z=0∧
      partialDeriv 1 (partialDeriv 1 q) z=0:=by
  have hfix:=edgeReflection_fixed hz
  have h0:=hodd.eq_of_nhds
  change q (polarAffine 0 (2*e) true z)= -q z at h0
  rw [hfix] at h0
  have hpar:q∘polarAffine 0 (2*e) true=ᶠ[𝓝 z]fun w=>(-1:ℝ)*q w:=by
    simpa only [neg_one_mul] using hodd
  have H(i:Fin 2):=(edge_partial_reflection_germ hz (hq.of_le (by norm_num)) hpar i)
  have H0:=(H 0).eq_of_nhds
  rw [hfix] at H0
  norm_num [polarSign] at H0
  have H2(i:Fin 2):partialDeriv i (partialDeriv i q) z=0:=by
    have hreg:ContDiffAt ℝ 1 (partialDeriv i q) z:=
      (hq.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
    have hP:(partialDeriv i q)∘polarAffine 0 (2*e) true=ᶠ[𝓝 z]
        fun w=>((-1:ℝ)*polarSign true i)*partialDeriv i q w:=by
      filter_upwards [H i] with w hw
      change partialDeriv i q (polarAffine 0 (2*e) true w)=_
      fin_cases i <;> norm_num [polarSign] at hw ⊢ <;> linarith
    have E:=(edge_partial_reflection_germ hz hreg hP i).eq_of_nhds
    rw [hfix] at E
    fin_cases i <;> norm_num [polarSign] at E ⊢ <;> linarith
  exact ⟨by linarith,by linarith,H2 0,H2 1⟩

/-- At a fixed reflection edge a stipulated C¹ even field has zero
normal derivative. -/
theorem cornerStatic_even_field_edge_normal {h:E₂→ℝ}{z:E₂}{e:ℝ}
    (hz:z 1=e)(hh:ContDiffAt ℝ 1 h z)
    (heven:h∘polarAffine 0 (2*e) true=ᶠ[𝓝 z]h):
    partialDeriv 1 h z=0:=by
  have hp:h∘polarAffine 0 (2*e) true=ᶠ[𝓝 z]fun w=>(1:ℝ)*h w:=by
    simpa only [one_mul] using heven
  have H:=(edge_partial_reflection_germ hz hh hp 1).eq_of_nhds
  rw [edgeReflection_fixed hz] at H
  norm_num [polarSign] at H
  linarith

/-- Conditional normal derivative at either static edge. The
diagonal polynomial identity on the inward interval has a genuine
continuous edge limit, without ever dividing by the vanishing density
there. The signed C²/C¹ assumptions and the nonzero density normal
derivative are explicit; this is not an edge regularity theorem. -/
theorem cornerStatic_sigma_edge_normal_of_normal_zero {q h σ:E₂→ℝ}{t e r:ℝ}(hr:0<r)(upper:Bool)
    (hq:ContDiffAt ℝ 2 q (microscopicEuclidean (t,e)))
    (hh:ContDiffAt ℝ 1 h (microscopicEuclidean (t,e)))
    (hσ:ContDiffAt ℝ 1 σ (microscopicEuclidean (t,e)))
    (hodd:q∘polarAffine 0 (2*e) true=ᶠ[𝓝 (microscopicEuclidean (t,e))]fun w=> -q w)
    (hhD:partialDeriv 1 h (microscopicEuclidean (t,e))=0)
    (hNormal:partialDeriv 1 q (microscopicEuclidean (t,e))≠0)
    (hTF:∀d∈Ioo (0:ℝ) r,
      let w:=microscopicEuclidean (t,e+(if upper then -d else d))
      tracelessSecond q w=cornerStaticTracelessSource q h σ w):
    partialDeriv 1 σ (microscopicEuclidean (t,e))=0:=by
  let z:=microscopicEuclidean (t,e)
  have hz:z 1=e:=rfl
  obtain ⟨hq0,hqT,hqTT,hqDD⟩:=cornerStatic_odd_density_edge_jets hz hq hodd
  have q1(i:Fin 2):ContDiffAt ℝ 1 (partialDeriv i q) z:=
    (hq.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have cq(i:Fin 2):ContinuousAt (partialDeriv i q) z:=(q1 i).continuousAt
  have ch(i:Fin 2):ContinuousAt (partialDeriv i h) z:=
    ((hh.fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have cs(i:Fin 2):ContinuousAt (partialDeriv i σ) z:=
    ((hσ.fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have cq2(i:Fin 2):ContinuousAt (partialDeriv i (partialDeriv i q)) z:=
    (((q1 i).fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have hcF:ContinuousAt (tracelessSecond q) z:=(cq2 0).sub (cq2 1)
  have hcG:ContinuousAt (cornerStaticTracelessSource q h σ) z:=by
    have J:ContinuousAt (cornerTracelessFirstPair σ q) z:=
      ((cs 0).mul (cq 0)).sub ((cs 1).mul (cq 1))
    have K:ContinuousAt (cornerTracelessFirstPair q h) z:=
      ((cq 0).mul (ch 0)).sub ((cq 1).mul (ch 1))
    have L:ContinuousAt (cornerTracelessFirstPair h h) z:=
      ((ch 0).mul (ch 0)).sub ((ch 1).mul (ch 1))
    unfold cornerStaticTracelessSource
    exact ((continuousAt_const.mul J).add (continuousAt_const.mul K)).sub
      ((continuousAt_const.mul hq.continuousAt).mul L)
  let w:ℝ→E₂:=fun d=>microscopicEuclidean (t,e+(if upper then -d else d))
  have hw:Continuous w:=by
    cases upper
    · exact microscopicEuclidean_smooth.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))
    · exact microscopicEuclidean_smooth.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id.neg))
  have hw0:w 0=z:=by cases upper <;> simp [w,z]
  have hcl:(0:ℝ)∈closure (Ioo 0 r):=by
    rw [closure_Ioo (ne_of_lt hr)]
    exact ⟨le_rfl,hr.le⟩
  let :NeBot (𝓝[Ioo 0 r] (0:ℝ)):=mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hwt:Tendsto w (𝓝[Ioo 0 r] 0) (𝓝 z):=by
    rw [←hw0]
    exact hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF:=hcF.tendsto.comp hwt
  have hG:=hcG.tendsto.comp hwt
  have he:(fun d=>tracelessSecond q (w d))=ᶠ[𝓝[Ioo 0 r] (0:ℝ)]
      fun d=>cornerStaticTracelessSource q h σ (w d):=
    eventually_mem_nhdsWithin.mono hTF
  have H:tracelessSecond q z=cornerStaticTracelessSource q h σ z:=
    tendsto_nhds_unique hF (hG.congr' he.symm)
  unfold tracelessSecond cornerStaticTracelessSource cornerTracelessFirstPair at H
  rw [hq0,hqT,hqTT,hqDD,hhD] at H
  have E:partialDeriv 1 σ z*partialDeriv 1 q z=0:=by linarith
  exact (mul_eq_zero.mp E).resolve_right hNormal

/-- Original conditional even-field formulation, with its exact interface. -/
theorem cornerStatic_sigma_edge_normal {q h σ:E₂→ℝ}{t e r:ℝ}(hr:0<r)(upper:Bool)
    (hq:ContDiffAt ℝ 2 q (microscopicEuclidean (t,e)))
    (hh:ContDiffAt ℝ 1 h (microscopicEuclidean (t,e)))
    (hσ:ContDiffAt ℝ 1 σ (microscopicEuclidean (t,e)))
    (hodd:q∘polarAffine 0 (2*e) true=ᶠ[𝓝 (microscopicEuclidean (t,e))]fun w=> -q w)
    (heven:h∘polarAffine 0 (2*e) true=ᶠ[𝓝 (microscopicEuclidean (t,e))]h)
    (hNormal:partialDeriv 1 q (microscopicEuclidean (t,e))≠0)
    (hTF:∀d∈Ioo (0:ℝ) r,
      let w:=microscopicEuclidean (t,e+(if upper then -d else d))
      tracelessSecond q w=cornerStaticTracelessSource q h σ w):
    partialDeriv 1 σ (microscopicEuclidean (t,e))=0:=by
  exact cornerStatic_sigma_edge_normal_of_normal_zero hr upper hq hh hσ hodd
    (cornerStatic_even_field_edge_normal (by rfl) hh heven) hNormal hTF

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
