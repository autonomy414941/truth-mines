/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapGeometry
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarWaveCutoff

/-!
# Generator variations under the actual overlap transformation

Both the overlap Jacobian and its derivative in every scaled
direction are independent of generator time. The latter follows
from the true generator commutation and zero generator
derivative of the actual Jacobian. Differentiating the genuine
inverse-basis and connection overlap equalities therefore
removes the inhomogeneous term and supplies linear
transformations of the actual transported variations.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

namespace NormalChart4
variable {S:HorizonShell4} (c d:NormalChart4 S)

lemma helicalJacobian_smooth (Ω s:ℝ) (a b:I):
    ContDiffOn ℝ ∞ (fun y=>c.helicalJacobian d Ω s y a b) (c.helicalOverlap d Ω s) :=by
  have hh:=((c.helicalChartMap_smooth d Ω s).fderiv_of_isOpen
    (c.helicalOverlap_open d Ω s) (m:=∞) (by simp)).clm_apply (contDiffOn_const (c:=e b))
  exact ((ContinuousLinearMap.proj a:E→L[ℝ]ℝ).contDiff.comp_contDiffOn hh).congr
    (fun _ hy=>c.helicalJacobian_entry d Ω s hy a b)

lemma helicalJacobian_D0_zero {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (s:ℝ)
    {U:Set E} (hU:IsOpen U) (hov:U⊆c.helicalOverlap d Ω s)
    (hstrip:∀ z∈U,c.helicalStripPoint z) {z:E} (hz:z∈U) (a b:I):
    D 0 (fun y=>c.helicalJacobian d Ω s y a b) z=0 :=by
  let f:=fun y=>c.helicalJacobian d Ω s y a b
  have hf:=((c.helicalJacobian_smooth d Ω s a b).contDiffAt
    ((c.helicalOverlap_open d Ω s).mem_nhds (hov hz))).differentiableAt (by simp)
  have hd:HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • e 0):=by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have h:=hd.comp_hasDerivAt 0 (affineLine_hasDerivAt z (e 0) 0)
  have hnear:∀ᶠ t:ℝ in 𝓝 0,z+t • e 0∈U:=by
    have hc:Continuous (fun t:ℝ=>z+t • e 0):=continuous_const.add (continuous_id.smul continuous_const)
    have hn:U∈𝓝 (z+(0:ℝ) • e 0):=by
      simpa only [zero_smul,add_zero] using hU.mem_nhds hz
    exact hc.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (z+(0:ℝ) • e 0),y∈U from hn)
  have he:(fun t:ℝ=>f (z+t • e 0))=ᶠ[𝓝 0](fun _=>f z):=by
    filter_upwards [hnear] with t ht
    have ha:angularProjectionCLM (e 0)=0:=by
      funext i;fin_cases i <;> simp [angularIndex,e]
    exact congrFun (congrFun (c.helicalJacobian_angular_invariant d hg s hU hov hstrip ht hz
      (by simp [ha])) a) b
  exact h.unique ((hasDerivAt_const (0:ℝ) (f z)).congr_of_eventuallyEq he)

lemma matrixPartial_helical_time {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (s:ℝ)
    {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    (hov:U⊆c.helicalOverlap d Ω s) (hstrip:∀ z∈U,c.helicalStripPoint z)
    (hm:MapsTo (c.helicalChartMap d Ω s) U V)
    {B:MetricField} (hB:∀ a b,ContDiffOn ℝ ∞ (fun y=>B y a b) V)
    {z:E} (hz:z∈U):
    matrixPartial 0 (B∘c.helicalChartMap d Ω s) z=
      matrixPartial 0 B (c.helicalChartMap d Ω s z) :=by
  ext a b
  change D 0 ((fun y=>B y a b)∘c.helicalChartMap d Ω s) z=_
  have hF:=((c.helicalChartMap_smooth d Ω s).contDiffAt
    ((c.helicalOverlap_open d Ω s).mem_nhds (hov hz))).differentiableAt (by simp)
  have hD:=((hB a b).contDiffAt (hV.mem_nhds (hm hz))).differentiableAt (by simp)
  unfold D Coordinate.partialAlong
  rw [fderiv_comp z hD hF,ContinuousLinearMap.comp_apply,
    c.helicalChartMap_fderiv d hg s hU hstrip hz,c.helicalBlockDerivative_time d Ω s]
  rfl

end NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

theorem generatorOverlap_inverse_connection {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:ℝ)
    {U:Set E} (hU:IsOpen U) (hUP:U⊆P.V)
    (hm:MapsTo (c.helicalChartMap d Ω s) U Q.V)
    (hov:U⊆c.helicalOverlap d Ω s)
    (hframe:∀ z∈U,c.helicalJacobian d Ω s z*P.boost Γ z=
      Q.boost Γ (c.helicalChartMap d Ω s z)*c.helicalJacobian d Ω s z)
    {z:E} (hz:z∈U):
    let F:=c.helicalChartMap d Ω s
    let J:=c.helicalJacobian d Ω s
    J z*matrixPartial 0 (P.invBasis Γ) z=matrixPartial 0 (Q.invBasis Γ) (F z)*J z ∧
      (∀ i:I,J z*matrixPartial 0 (P.conn Γ i) z=
        (∑ l:I,J z l i • matrixPartial 0 (Q.conn Γ l) (F z))*J z) :=by
  intro F J
  have hstrip:∀ y∈U,c.helicalStripPoint y:=fun _ hy=>
    c.radialCylinder_is_helicalStrip P.pos_R P.W_sub (hUP hy).1
  have hF:ContDiffOn ℝ ∞ F U:=(c.helicalChartMap_smooth d Ω s).mono hov
  have hJ(a b:I):ContDiffOn ℝ ∞ (fun y=>J y a b) U:=
    (c.helicalJacobian_smooth d Ω s a b).mono hov
  have hJ0(y:E)(hy:y∈U):matrixPartial 0 J y=0:=by
    ext a b
    exact c.helicalJacobian_D0_zero d hg.toGaussianNullVacuumData4 s hU hov hstrip hy a b
  have hrel(y:E)(hy:y∈U):J y*P.invBasis Γ y=Q.invBasis Γ (F y)*J y ∧
      ∀ i:I,J y*P.conn Γ i y=matrixDirection (fun x=>c.chartScaledFrame Γ x i) J y+
        (∑ l:I,J y l i • Q.conn Γ l (F y))*J y:=
    P.prepared_overlap_inverse_connection Q hg hΩ s hU hUP hm hov hframe hy
  have hL(a b:I):ContDiffOn ℝ ∞ (fun y=>P.invBasis Γ y a b) U:=
    ((allGeneratorFlat_iff P.W_open).mp (P.invBasis_flat hg hΩ a b)).1.mono (fun _ hy=>(hUP hy).1)
  have hL'(a b:I):ContDiffOn ℝ ∞ (fun y=>Q.invBasis Γ y a b) Q.V:=
    ((allGeneratorFlat_iff Q.W_open).mp (Q.invBasis_flat hg hΩ a b)).1.mono inter_subset_left
  constructor
  · have hd:=matrixPartial_congr hU (fun y hy=>(hrel y hy).1) hz 0
    rw [matrixPartial_mul hU hJ hL hz] at hd
    change _=matrixPartial 0 (fun y=>(Q.invBasis Γ∘F) y*J y) z at hd
    have hLf(a b:I):ContDiffOn ℝ ∞ (fun y=>(Q.invBasis Γ∘F) y a b) U:=
      (hL' a b).comp hF hm
    rw [matrixPartial_mul hU hLf hJ hz,
      c.matrixPartial_helical_time d hg.toGaussianNullVacuumData4 s hU Q.V_open hov hstrip hm hL' hz,
      hJ0 z hz,zero_mul,mul_zero,zero_add,add_zero] at hd
    exact hd
  · intro i
    let X:=fun y=>c.chartScaledFrame Γ y i
    let K:=fun y=>∑ l:I,J y l i • Q.conn Γ l (F y)
    have hA(a b:I):ContDiffOn ℝ ∞ (fun y=>P.conn Γ i y a b) U:=
      ((allGeneratorFlat_iff P.W_open).mp (P.conn_flat hg hΩ i a b)).1.mono (fun _ hy=>(hUP hy).1)
    have hA'(l a b:I):ContDiffOn ℝ ∞ (fun y=>Q.conn Γ l y a b) Q.V:=
      ((allGeneratorFlat_iff Q.W_open).mp (Q.conn_flat hg hΩ l a b)).1.mono inter_subset_left
    have hX(a:I):ContDiffOn ℝ ∞ (fun y=>X y a) U:=
      (c.scaledFrameMatrix_smooth hg P.W_sub P.open_U a i).mono hUP
    have hDX(a b:I):ContDiffOn ℝ ∞ (fun y=>matrixDirection X J y a b) U:=
      cylDirection_smooth hU (hX) (hJ a b)
    have hK(a b:I):ContDiffOn ℝ ∞ (fun y=>K y a b) U:=by
      unfold K
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact ContDiffOn.sum fun l _=>(hJ l i).mul ((hA' l a b).comp hF hm)
    have hKJ(a b:I):ContDiffOn ℝ ∞ (fun y=>(K y*J y) a b) U:=by
      change ContDiffOn ℝ ∞ (fun y=>∑ l:I,K y a l*J y l b) U
      exact ContDiffOn.sum fun l _=>(hK a l).mul (hJ l b)
    have hDX0:matrixPartial 0 (matrixDirection X J) z=0:=by
      ext a b
      change D 0 (cylDirection X (fun y=>J y a b)) z=0
      rw [cylGenerator_commute hU hX
        (fun y hy b=>c.chartScaledFrame_D0_zero hg P.open_U P.W_sub (hUP hy).1 (hUP hy).2 i b)
        (hJ a b) hz]
      unfold cylDirection
      have he(b':I):D b' (D 0 (fun y=>J y a b)) z=0:=
        D_const_on_open hU (fun y hy=>c.helicalJacobian_D0_zero d hg.toGaussianNullVacuumData4
          s hU hov hstrip hy a b) hz b'
      simp [he]
    have hDK:matrixPartial 0 K z=
        ∑ l:I,J z l i • matrixPartial 0 (Q.conn Γ l) (F z):=by
      ext a b
      unfold K matrixPartial
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      rw [show D 0 (fun y=>∑ l:I,J y l i*Q.conn Γ l (F y) a b) z=
        ∑ l:I,D 0 (fun y=>J y l i*Q.conn Γ l (F y) a b) z from
          Coordinate.partialAlong_sum e univ (fun l _=>(((hJ l i).mul
            ((hA' l a b).comp hF hm)).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) 0]
      apply Finset.sum_congr rfl
      intro l _
      have hs:ContDiffOn ℝ ∞ ((fun y=>Q.conn Γ l y a b)∘F) U:=(hA' l a b).comp hF hm
      change D 0 (fun y=>J y l i*((fun y=>Q.conn Γ l y a b)∘F) y) z=_
      rw [D_product hU (hJ l i) hs hz,
        c.helicalJacobian_D0_zero d hg.toGaussianNullVacuumData4 s hU hov hstrip hz l i,zero_mul,zero_add]
      have hd:=congrFun (congrFun (c.matrixPartial_helical_time d hg.toGaussianNullVacuumData4
        s hU Q.V_open hov hstrip hm (hA' l) hz) a) b
      exact congrArg (fun q:ℝ=>J z l i*q) hd
    have hd:=matrixPartial_congr hU (fun y hy=>(hrel y hy).2 i) hz 0
    rw [matrixPartial_mul hU hJ hA hz,matrixPartial_add hU hDX hKJ hz,
      matrixPartial_mul hU hK hJ hz,hJ0 z hz,hDX0,hDK,zero_mul,zero_add,mul_zero,add_zero] at hd
    simpa only [zero_add] using hd

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
