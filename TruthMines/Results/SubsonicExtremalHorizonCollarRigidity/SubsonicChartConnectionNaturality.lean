/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedHelicalTransport
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarWavePullback

/-!
# The actual moving-connection transformation on chart overlaps

The native Christoffel pullback law for every index, not only the
radial one, is combined with the actual frame identity. This
gives the inhomogeneous connection transformation. It is the
identity needed before differentiating in the stationary
generator coordinate when comparing the localized transport
unknowns across two normal angular charts.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma matrixDirection_comp {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    {F:E→E} (hF:ContDiffOn ℝ ∞ F U) (hm:MapsTo F U V)
    {B:MetricField} (hB:∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) V)
    (X:E→E) {z:E} (hz:z∈U):
    matrixDirection X (B∘F) z=
      matrixDirection (fun _=>fderiv ℝ F z (X z)) B (F z):=by
  ext a b
  change cylDirection X ((fun y=>B y a b)∘F) z=
    cylDirection (fun _=>fderiv ℝ F z (X z)) (fun y=>B y a b) (F z)
  rw [cylDirection_eq_fderiv,cylDirection_eq_fderiv,
    fderiv_comp z (((hB a b).contDiffAt (hV.mem_nhds (hm hz))).differentiableAt (by simp))
      ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]

namespace NormalChart4
variable {S:HorizonShell4} (c d:NormalChart4 S)

theorem helical_connection_full {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (s:ℝ)
    {z:E} (hz:z∈c.helicalOverlap d Ω s) (X:E→E):
    let F:=c.helicalChartMap d Ω s
    let J:=c.helicalJacobian d Ω s
    let C:=connectionAlong (coordinateLCMatrix (c.metric g)) X z
    let C':=connectionAlong (coordinateLCMatrix (d.metric g))
      (fun _=>J z *ᵥ X z) (F z)
    matrixDirection X J z=J z*C-C'*J z :=by
  intro F J C C'
  let π:I→E→L[ℝ]ℝ:=fun i=>ContinuousLinearMap.proj i
  have hf:∀ u:E,u=∑ i:I,π i u • e i:=fun u=>(sum_e u).symm
  have h(a i b:I):D i (fun y=>J y a b) z=
      (∑ t:I,J z a t*c.Γc g z t i b)-
        ∑ l:I,∑ m:I,d.Γc g (F z) a l m*J z l i*J z m b :=
    Coordinate.christoffel_pullback_c2 e π hf (c.helicalOverlap_open d Ω s) d.spacetimeDomain_open
      ((c.helicalChartMap_smooth d Ω s).of_le (by simp))
      (c.helicalChartMap_mapsTo d Ω s)
      (fun i j=>(d.metric_smooth hg i j).differentiableOn (by simp))
      (fun _ hy=>d.metric_symmetric hg hy)
      (fun _ hy=>c.helical_metric_pullback d hg s hy) hz
      (c.metric_det_ne_zero hg hz.1)
      (d.metric_det_ne_zero hg (c.helicalChartMap_mapsTo d Ω s hz)) a i b
  ext a b
  unfold matrixDirection cylDirection C C' connectionAlong coordinateLCMatrix
  simp only [Matrix.sub_apply,Matrix.mulVec,dotProduct,h,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_sub_distrib,mul_sub]
  have h1:
      (∑ i:I,∑ t:I,X z i*(J z a t*c.Γc g z t i b))=
      ∑ t:I,∑ i:I,J z a t*(X z i*c.Γc g z t i b):=by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _=>Finset.sum_congr rfl fun i _=>by ring
  have h2:
      (∑ i:I,∑ l:I,∑ m:I,X z i*(d.Γc g (F z) a l m*J z l i*J z m b))=
      ∑ m:I,∑ l:I,∑ i:I,(J z l i*X z i)*d.Γc g (F z) a l m*J z m b:=by
    rw [Finset.sum_comm]
    calc
      _=∑ l:I,∑ m:I,∑ i:I,X z i*(d.Γc g (F z) a l m*J z l i*J z m b):=by
        exact Finset.sum_congr rfl fun l _=>Finset.sum_comm
      _=_:=by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _=>Finset.sum_congr rfl fun l _=>
          Finset.sum_congr rfl fun i _=>by ring
  rw [h1,h2]
  congr 1
  · change (∑ t:I,∑ i:I,J z a t*(X z i*c.Γc g z t i b))=
      ∑ t:I,J z a t*(∑ i:I,X z i*c.Γc g z t i b)
    simp_rw [Finset.mul_sum]
  · change (∑ m:I,∑ l:I,∑ i:I,(J z l i*X z i)*d.Γc g (F z) a l m*J z m b)=
      ∑ m:I,(∑ l:I,∑ i:I,J z l i*X z i*d.Γc g (F z) a l m)*J z m b
    simp_rw [Finset.sum_mul]

/-- For a genuine chart change and any actual frames satisfying the
matrix intertwiner on an open overlap, their moving connections
differ by exactly the derivative of the frame-change matrix. -/
theorem helical_moving_connection {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (s:ℝ)
    {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    (hov:U⊆c.helicalOverlap d Ω s)
    (hm:MapsTo (c.helicalChartMap d Ω s) U V)
    {B C Q:MetricField}
    (hB:∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) U)
    (hC:∀ a b,ContDiffOn ℝ ∞ (fun y=>C y a b) V)
    (hQ:∀ a b,ContDiffOn ℝ ∞ (fun y=>Q y a b) U)
    (hdB:∀ z∈U,(B z).det≠0) (hdC:∀ w∈V,(C w).det≠0)
    (hrel:∀ z∈U,c.helicalJacobian d Ω s z*B z=C (c.helicalChartMap d Ω s z)*Q z)
    (X:E→E) {z:E} (hz:z∈U):
    let F:=c.helicalChartMap d Ω s
    let J:=c.helicalJacobian d Ω s
    let A:=connectionAlong (coordinateMovingConnection (coordinateLCMatrix (c.metric g)) B) X z
    let A':=connectionAlong (coordinateMovingConnection (coordinateLCMatrix (d.metric g)) C)
      (fun _=>J z *ᵥ X z) (F z)
    Q z*A=matrixDirection X Q z+A'*Q z :=by
  intro F J A A'
  have hF:ContDiffOn ℝ ∞ F U:=(c.helicalChartMap_smooth d Ω s).mono hov
  have hJ(a b:I):ContDiffOn ℝ ∞ (fun y=>J y a b) U:=by
    have hh:=((c.helicalChartMap_smooth d Ω s).fderiv_of_isOpen
      (c.helicalOverlap_open d Ω s) (m:=∞) (by simp)).clm_apply (contDiffOn_const (c:=e b))
    exact ((ContinuousLinearMap.proj a:E→L[ℝ]ℝ).contDiff.comp_contDiffOn hh |>.mono hov).congr
      (fun _ hy=>c.helicalJacobian_entry d Ω s (hov hy) a b)
  have hCf(a b:I):ContDiffOn ℝ ∞ (fun y=>C (F y) a b) U:=(hC a b).comp hF hm
  have hJX:fderiv ℝ F z (X z)=J z *ᵥ X z:=by
    rw [←sum_e (X z),map_sum,Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _=>by
      rw [map_smul,Matrix.mulVec_smul]
      congr 1
      funext b
      rw [←c.helicalJacobian_entry d Ω s (hov hz) b a]
      simp [Matrix.mulVec,dotProduct,e,Pi.single_apply]
      rfl
  have hD:=matrixDirection_congr hU (X:=X) hrel hz
  rw [matrixDirection_mul hU hJ hB hz,matrixDirection_mul hU hCf hQ hz] at hD
  change matrixDirection X J z*B z+J z*matrixDirection X B z=
    matrixDirection X (C∘F) z*Q z+C (F z)*matrixDirection X Q z at hD
  rw [matrixDirection_comp hU hV hF hm hC X hz,hJX] at hD
  let K:=connectionAlong (coordinateLCMatrix (c.metric g)) X z
  let K':=connectionAlong (coordinateLCMatrix (d.metric g)) (fun _=>J z *ᵥ X z) (F z)
  let Y:=fun _ :E=>J z *ᵥ X z
  have hΓ:matrixDirection X J z=J z*K-K'*J z:=c.helical_connection_full d hg s (hov hz) X
  have hA:B z*A=matrixDirection X B z+K*B z:=connectionAlong_gauge (hdB z hz)
  have hA':C (F z)*A'=matrixDirection Y C (F z)+K'*C (F z):=
    connectionAlong_gauge (hdC _ (hm hz))
  change matrixDirection X J z*B z+J z*matrixDirection X B z=
    matrixDirection Y C (F z)*Q z+C (F z)*matrixDirection X Q z at hD
  have hh:C (F z)*(Q z*A)=C (F z)*(matrixDirection X Q z+A'*Q z):=by
    calc
      _=(J z*B z)*A:=by rw [hrel z hz];noncomm_ring
      _=J z*(matrixDirection X B z+K*B z):=by rw [←hA];noncomm_ring
      _=matrixDirection X J z*B z+J z*matrixDirection X B z+K'*(J z*B z):=by
        rw [hΓ];noncomm_ring
      _=matrixDirection Y C (F z)*Q z+C (F z)*matrixDirection X Q z+K'*(C (F z)*Q z):=by
        rw [hD,hrel z hz]
      _=C (F z)*matrixDirection X Q z+(matrixDirection Y C (F z)+K'*C (F z))*Q z:=by noncomm_ring
      _=_:=by rw [←hA'];noncomm_ring
  have h:=congrArg (fun A:Matrix I I ℝ=>(C (F z))⁻¹*A) hh
  change (C (F z))⁻¹*(C (F z)*(Q z*A))=
    (C (F z))⁻¹*(C (F z)*(matrixDirection X Q z+A'*Q z)) at h
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdC _ (hm hz))),Matrix.one_mul,
    ←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdC _ (hm hz))),Matrix.one_mul] at h
  exact h

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
