/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCylinderWindow
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLiouville

/-! # Weak superharmonic Liouville on the entire reflected cylinder

The actual angular period and all unit-window L¹ bounds give a bounded
smooth regularization. Its pointwise weak-sign consequence and the
already-proved nonnegative entire superharmonic Liouville theorem
force each regularization to be constant. The genuine a.e. bump
approximation theorem then gives a.e. constancy of the original
locally integrable function.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem cylinderMollifier_constant {v:Plane→ℝ}(hv:LocallyIntegrable v volume)
    {P M:ℝ}(hP:0<P)(hw:CylinderWindowBound v P M)
    (hper:∀ᵐ z ∂volume,v (z+P • stdBasis 1)=v z)
    (hweak:WeaklySuperharmonic v)(n:ℕ):
    ∀x y:Plane,diskConvolution v ((cylinderMollifier P hP n).normed volume) x=
      diskConvolution v ((cylinderMollifier P hP n).normed volume) y:=by
  let b:=cylinderMollifier P hP n
  let g:=b.normed (volume:Measure Plane)
  let w:=diskConvolution v g
  have hg:ContDiff ℝ ∞ g:=b.contDiff_normed
  have hs:tsupport g⊆closedBall (0:Plane) b.rOut:=by change tsupport (b.normed volume)⊆_; rw [b.tsupport_normed_eq (μ:=volume)]
  have hnon:∀z,0≤g z:=fun z=>b.nonneg_normed (μ:=volume) z
  have hc:HasCompactSupport g:=b.hasCompactSupport_normed (μ:=volume)
  have hws:ContDiff ℝ ∞ w:=diskConvolution_smooth_locallyIntegrable hv hg hc
  have hwl:∀z,Laplacian.laplacian w z≤0:=
    fun z=>diskConvolution_weakSuperharmonic hv hweak hg hnon hs z
  obtain ⟨B,hB,hbound⟩:=cylinderMollifier_global_bound hv hP hw hper n
  have hnn (z:Plane):0≤w z+B:=by
    have h:=abs_le.mp (hbound z)
    change -B≤w z ∧ w z≤B at h
    linarith
  have hU:ContDiff ℝ ∞ (fun z=>w z+B):=hws.add contDiff_const
  have hL (z:Plane):Laplacian.laplacian (fun z=>w z+B) z≤0:=by
    have he:(fun z=>w z+B)=w+fun _=>B:=rfl
    rw [he,(hws.contDiffAt.of_le (by simp)).laplacian_add
      (contDiffAt_const : ContDiffAt ℝ 2 (fun _:Plane=>B) z)]
    simp [hwl]
  intro x y
  have hx:=nonnegative_superharmonic_constant hU hnn hL x
  have hy:=nonnegative_superharmonic_constant hU hnn hL y
  change w x+B=w 0+B at hx
  change w y+B=w 0+B at hy
  change w x=w y
  linarith

/-- Entire weakly superharmonic cylinder Liouville (the closure from
the explicit periodicity and true window assumptions in §3.4).
This does not supply or assert those assumptions for a limiting
sequence. -/
theorem weak_superharmonic_cylinder_constant {v:Plane→ℝ}
    (hv:LocallyIntegrable v volume){P M:ℝ}(hP:0<P)
    (hper:∀ᵐ z ∂volume,v (z+P • stdBasis 1)=v z)
    (hweak:WeaklySuperharmonic v)(hw:CylinderWindowBound v P M):
    ∃ C:ℝ,v=ᵐ[volume] fun _=>C:=by
  have ha:=cylinderMollifier_ae_tendsto P hP hv
  obtain ⟨x₀,hx₀⟩:=ha.exists
  refine ⟨v x₀,?_⟩
  filter_upwards [ha] with x hx
  have he:∀ n:ℕ,diskConvolution v ((cylinderMollifier P hP n).normed volume) x=
      diskConvolution v ((cylinderMollifier P hP n).normed volume) x₀:=
    fun n=>cylinderMollifier_constant hv hP hw hper hweak n x x₀
  exact tendsto_nhds_unique hx (hx₀.congr' (Filter.Eventually.of_forall fun n=>(he n).symm))

/-- A continuous representative is pointwise constant. -/
theorem weak_superharmonic_cylinder_constant_of_continuous {v:Plane→ℝ}
    (hv:Continuous v){P M:ℝ}(hP:0<P)
    (hper:∀ᵐ z ∂volume,v (z+P • stdBasis 1)=v z)
    (hweak:WeaklySuperharmonic v)(hw:CylinderWindowBound v P M):
    ∃ C:ℝ,∀z,v z=C:=by
  obtain ⟨C,hC⟩:=weak_superharmonic_cylinder_constant hv.locallyIntegrable hP hper hweak hw
  exact ⟨C,congrFun (Measure.eq_of_ae_eq hC hv continuous_const)⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
