/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonAngularKillingChart
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLeadingCommutator

/-!
# Real leading-cylinder Killing and density identities

The lifted angular drift is the actual pushed-forward horizon
vector. Its metric and calibration Killing equations have
already been derived on the horizon chart. Here the two constant
null directions are appended, preserving the exact section
density; the corresponding inverse principal and divergence
identities are consequences of the true covariant equations.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Genuine directional derivative along a coordinate line with
constant values. -/
lemma D_zero_of_line_const {f:E→ℝ} {z:E}
    (hf:DifferentiableAt ℝ f z) (i:I)
    (h:∀ s:ℝ,f (z+s • e i)=f z) :
    D i f z=0 := by
  have hd : HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • e i) := by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have hline := hd.comp_hasDerivAt (0:ℝ) (affineLine_hasDerivAt z (e i) 0)
  have h' : HasDerivAt (fun s:ℝ=>f (z+s • e i)) (D i f z) 0 := hline
  have hconst : HasDerivAt (fun s:ℝ=>f (z+s • e i)) 0 0 := by
    rw [show (fun s:ℝ=>f (z+s • e i))=(fun _ :ℝ=>f z) from funext h]
    exact hasDerivAt_const (0:ℝ) (f z)
  exact h'.unique hconst

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def chartLeadingDrift (k:E4→E4) (z:E) : E :=
  angularLift (c.chartHorizonAngularVector k z)

def chartLeadingAuxMetric (g:MetricField) (z:E) : Matrix I I ℝ :=
  gncBlockMat5 0 0 (c.chartHorizonAngularMetric g z)

lemma horizonProject_radial (s:ℝ) (z:E) :
    horizonProjectCLM (z+s • e 1)=horizonProjectCLM z := by
  rw [map_add,map_smul,show horizonProjectCLM (e 1)=0 by
    rw [horizonProjectCLM_apply];simp [e],smul_zero,add_zero]

lemma horizonProject_time (s:ℝ) (z:E) :
    horizonProjectCLM (z+s • e 0)=horizonProjectCLM z+s • e 0 := by
  rw [map_add,map_smul,show horizonProjectCLM (e 0)=e 0 by
    rw [horizonProjectCLM_apply];simp [e]]

lemma chartHorizonPoint_shift (s:ℝ) (z:E) (i:I) (hi:i=0∨i=1) :
    c.chartHorizonPoint (z+s • e i)=c.chartHorizonPoint z := by
  rcases hi with rfl|rfl
  · unfold chartHorizonPoint
    rw [←horizonProjectCLM_apply,←horizonProjectCLM_apply,horizonProject_time]
    congr 1
    funext a
    change (horizonProjectCLM z+s • e 0) a.succ=horizonProjectCLM z a.succ
    simp [e]
  · unfold chartHorizonPoint
    rw [←horizonProjectCLM_apply,←horizonProjectCLM_apply,horizonProject_radial]

lemma chartLeadingDrift_shift (k:E4→E4) (s:ℝ) (z:E) (i:I) (hi:i=0∨i=1) :
    c.chartLeadingDrift k (z+s • e i)=c.chartLeadingDrift k z := by
  unfold chartLeadingDrift chartHorizonAngularVector
  rw [c.chartHorizonPoint_shift s z i hi]

lemma chartLeadingDrift_smooth {k:E4→E4} (hk:ContDiffOn ℝ ∞ k S.U_shell) (i:I) :
    ContDiffOn ℝ ∞ (fun z=>c.chartLeadingDrift k z i) c.chartHorizonDomain := by
  have hF : ContDiffOn ℝ ∞ (c.chartLeadingDrift k) c.chartHorizonDomain := by
    have h:=horizonAngularCLM.contDiff.comp_contDiffOn (c.chartHorizonAngularVector_smooth hk)
    exact h.congr (fun z _=>(horizonAngularCLM_apply _).symm)
  exact contDiffOn_pi.mp hF i

lemma chartHorizonAngularMetric_shift {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) (s:ℝ) (i:I) (hi:i=0∨i=1)
    (a b:Fin 3) :
    c.chartHorizonAngularMetric g (z+s • e i) a b=c.chartHorizonAngularMetric g z a b := by
  unfold chartHorizonAngularMetric
  rw [←horizonProjectCLM_apply,←horizonProjectCLM_apply]
  rcases hi with rfl|rfl
  · rw [horizonProject_time,←congrFun (HorizonShell4.vTranslationFlow_eq_add s) (horizonProjectCLM z)]
    exact c.horizon_angularMetric_invariant hg hΩ a b s (horizonProjectCLM z) hz
      (by rw [horizonProjectCLM_apply];exact chartHorizon_project_zero z)
  · rw [horizonProject_radial]

lemma chartLeadingAuxMetric_smooth {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>c.chartLeadingAuxMetric g z i j) c.chartHorizonDomain := by
  fin_cases i <;> fin_cases j <;>
    simp [chartLeadingAuxMetric,gncBlockMat5] <;>
    first | exact contDiffOn_const | exact c.chartHorizonAngularMetric_smooth hg _ _

lemma chartLeadingAuxMetric_det_ne_zero {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    {z:E} (hz:z∈c.chartHorizonDomain) :
    (c.chartLeadingAuxMetric g z).det≠0 := by
  rw [chartLeadingAuxMetric,gncBlockMat5_det,neg_ne_zero]
  exact (c.angularMetric_posDef hg (c.chartHorizonDomain_mem hz)).det_pos.ne'

lemma chartLeadingAuxMetric_shift {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) (s:ℝ) (i:I) (hi:i=0∨i=1) :
    c.chartLeadingAuxMetric g (z+s • e i)=c.chartLeadingAuxMetric g z := by
  have hQ:c.chartHorizonAngularMetric g (z+s • e i)=c.chartHorizonAngularMetric g z := by
    ext a b
    exact c.chartHorizonAngularMetric_shift hg hΩ hz s i hi a b
  unfold chartLeadingAuxMetric
  rw [hQ]

lemma chartLeadingDrift_D_zero {k:E4→E4} (hk:ContDiffOn ℝ ∞ k S.U_shell)
    {z:E} (hz:z∈c.chartHorizonDomain) (i j:I) (hi:i=0∨i=1) :
    D i (fun y=>c.chartLeadingDrift k y j) z=0 :=
  D_zero_of_line_const
    (((c.chartLeadingDrift_smooth hk j).contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp))
    i (fun s=>congrFun (c.chartLeadingDrift_shift k s z i hi) j)

lemma chartLeadingAuxMetric_D_zero {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    (hΩ:Ω≠0) {z:E} (hz:z∈c.chartHorizonDomain) (i a b:I) (hi:i=0∨i=1) :
    D i (fun y=>c.chartLeadingAuxMetric g y a b) z=0 :=
  D_zero_of_line_const
    (((c.chartLeadingAuxMetric_smooth hg a b).contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp))
    i (fun s=>congrFun (congrFun (c.chartLeadingAuxMetric_shift hg hΩ hz s i hi) a) b)

/-- The actual angular Killing equation lifted to the auxiliary
nondegenerate full matrix. The new coordinates are constant null
directions, and the drift has no components in those directions. -/
theorem chartLeadingAuxMetric_killing {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈c.chartHorizonDomain) :
    cylCovariantLie (c.chartLeadingDrift k) (c.chartLeadingAuxMetric g) z=0 := by
  let K:=c.chartLeadingDrift k
  let Q:=c.chartHorizonAngularMetric g
  let G:=c.chartLeadingAuxMetric g
  have h0:(fun z=>K z 0)=(fun _ :E=>(0:ℝ)):=rfl
  have h1:(fun z=>K z 1)=(fun _ :E=>(0:ℝ)):=rfl
  have D0 (i:I):D i (fun y=>K y 0) z=0 := by rw [h0];exact Coordinate.partialAlong_const e _ _ _
  have D1 (i:I):D i (fun y=>K y 1) z=0 := by rw [h1];exact Coordinate.partialAlong_const e _ _ _
  have hk:ContDiffOn ℝ ∞ k S.U_shell:=contDiffOn_pi.mpr hg.smooth_k
  have hK0 (i:I):D 0 (fun y=>K y i) z=0:=c.chartLeadingDrift_D_zero hk hz 0 i (Or.inl rfl)
  have hK1 (i:I):D 1 (fun y=>K y i) z=0:=c.chartLeadingDrift_D_zero hk hz 1 i (Or.inr rfl)
  have h (a b:Fin 3) := c.horizonAngularKilling_projected hg hΩ hz a b
  have hg0 (j:I) (y:E):G y 0 j=if j=1 then 1 else 0 := by
    fin_cases j <;> rfl
  have hg1 (j:I) (y:E):G y 1 j=if j=0 then 1 else 0 := by
    fin_cases j <;> rfl
  have hg0' (j:I) (y:E):G y j 0=if j=1 then 1 else 0 := by
    fin_cases j <;> rfl
  have hg1' (j:I) (y:E):G y j 1=if j=0 then 1 else 0 := by
    fin_cases j <;> rfl
  have hd0 (i j:I):D i (fun y=>G y 0 j) z=0 := by
    rw [show (fun y=>G y 0 j)=(fun _ :E=>if j=1 then 1 else 0) from funext (hg0 j)]
    exact Coordinate.partialAlong_const e _ _ _
  have hd1 (i j:I):D i (fun y=>G y 1 j) z=0 := by
    rw [show (fun y=>G y 1 j)=(fun _ :E=>if j=0 then 1 else 0) from funext (hg1 j)]
    exact Coordinate.partialAlong_const e _ _ _
  have hd0' (i j:I):D i (fun y=>G y j 0) z=0 := by
    rw [show (fun y=>G y j 0)=(fun _ :E=>if j=1 then 1 else 0) from funext (hg0' j)]
    exact Coordinate.partialAlong_const e _ _ _
  have hd1' (i j:I):D i (fun y=>G y j 1) z=0 := by
    rw [show (fun y=>G y j 1)=(fun _ :E=>if j=0 then 1 else 0) from funext (hg1' j)]
    exact Coordinate.partialAlong_const e _ _ _
  have hKa (a:Fin 3): (fun y=>K y (angularIndex a))=(fun y=>c.chartHorizonAngularVector k y a) := rfl
  have hGa (a b:Fin 3): (fun y=>G y (angularIndex a) (angularIndex b))=(fun y=>Q y a b) := by
    fin_cases a <;> fin_cases b <;> rfl
  have hEval (i j:I):cylCovariantLie K G z i j=
      (∑ l:I,K z l*D l (fun y=>G y i j) z)+
      (∑ l:I,D i (fun y=>K y l) z*G z l j)+
      ∑ l:I,G z i l*D j (fun y=>K y l) z := by rfl
  have h0j (j:I):cylCovariantLie K G z 0 j=0 := by
    rw [hEval]
    simp only [hd0,hK0,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,hg0,ite_mul,one_mul]
    simp [D1,D,Coordinate.partialAlong_const]
    exact D1 j
  have h1j (j:I):cylCovariantLie K G z 1 j=0 := by
    rw [hEval]
    simp only [hd1,hK1,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,hg1,ite_mul,one_mul]
    simp [D0,D,Coordinate.partialAlong_const]
    exact D0 j
  have hi0 (i:I):cylCovariantLie K G z i 0=0 := by
    rw [hEval]
    simp only [hd0',hK0,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero,hg0',mul_ite,mul_one]
    simp [D1,D,Coordinate.partialAlong_const]
    exact D1 i
  have hi1 (i:I):cylCovariantLie K G z i 1=0 := by
    rw [hEval]
    simp only [hd1',hK1,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero,hg1',mul_ite,mul_one]
    simp [D0,D,Coordinate.partialAlong_const]
    exact D0 i
  have hang (a b:Fin 3):cylCovariantLie K G z (angularIndex a) (angularIndex b)=0 := by
    rw [hEval]
    have hsum (f:I→ℝ):(∑ l:I,f l)=f 0+f 1+∑ l:Fin 3,f (angularIndex l) := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      change f 0+(f 1+∑ l:Fin 3,f (angularIndex l))=_
      ring
    simp only [hsum,show K z 0=0 from rfl,show K z 1=0 from rfl,D0,D1,zero_mul,mul_zero,zero_add,add_zero]
    change (∑ l:Fin 3,K z (angularIndex l)*D (angularIndex l) (fun y=>G y (angularIndex a) (angularIndex b)) z)+
      (∑ l:Fin 3,D (angularIndex a) (fun y=>K y (angularIndex l)) z*G z (angularIndex l) (angularIndex b))+
      ∑ l:Fin 3,G z (angularIndex a) (angularIndex l)*D (angularIndex b) (fun y=>K y (angularIndex l)) z=0
    simp_rw [hGa,hKa,show ∀ l:Fin 3,K z (angularIndex l)=c.chartHorizonAngularVector k z l from fun l=>congrFun (hKa l) z,
      show ∀ a b:Fin 3,G z (angularIndex a) (angularIndex b)=Q z a b from fun a b=>congrFun (hGa a b) z]
    exact h a b
  ext i j
  refine Fin.cases (h0j j) (fun i'=>?_ ) i
  refine Fin.cases (h1j j) (fun a=>?_ ) i'
  refine Fin.cases (hi0 (angularIndex a)) (fun j'=>?_ ) j
  exact Fin.cases (hi1 (angularIndex a)) (fun b=>hang a b) j'

/-- The true section density is the auxiliary null-block density;
the actual Killing field preserves it and its inverse matrix. -/
theorem chartLeadingKilling_density_inverse {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) :
    cylDiv (cylMetricDensity (c.chartLeadingAuxMetric g)) (c.chartLeadingDrift k) z=0 ∧
      cylPrincipalLie (c.chartLeadingDrift k) (fun y=>(c.chartLeadingAuxMetric g y)⁻¹) z=0 := by
  have hG:=c.chartLeadingAuxMetric_smooth hg.toGaussianNullVacuumData4
  have hd:∀ y∈c.chartHorizonDomain,(c.chartLeadingAuxMetric g y).det≠0:=fun _ hy=>c.chartLeadingAuxMetric_det_ne_zero hg.toGaussianNullVacuumData4 hy
  have hK:=c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k)
  have h:=c.chartLeadingAuxMetric_killing hg hΩ hz
  exact ⟨cylKilling_density_divergence c.chartHorizonDomain_open hG hz (hd z hz) h,
    cylKilling_inverse_principal c.chartHorizonDomain_open hG hd hK hz h⟩

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
