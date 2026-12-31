/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingFixedFluxCoordinates
import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.LocalDivergence
import TruthMines.Core.Analysis.CompactTests
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Fixed product-of-spheres extension of a tangent current. The
auxiliary five-coordinate domain is the product of the meridional
three-space and angular two-space, not spacetime. -/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.Toroidal

private theorem dconst (x : E) (i : I) (c : ℝ) : D i (fun _=>c) x=0 :=
  Coordinate.partialAlong_const e i c x
private theorem dadd {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : I) :
    D i (fun y=>f y+g y) x=D i f x+D i g x :=
  Coordinate.partialAlong_add e hf hg i
private theorem dsub {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : I) :
    D i (fun y=>f y-g y) x=D i f x-D i g x :=
  Coordinate.partialAlong_sub e hf hg i
private theorem dmul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : I) :
    D i (fun y=>f y*g y) x=D i f x*g x+f x*D i g x :=
  Coordinate.partialAlong_mul e hf hg i
private theorem ddiv {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hn : g x≠0) (i : I) :
    D i (fun y=>f y/g y) x=D i f x/g x-f x*D i g x/(g x)^2 :=
  fluxD_div hf hg hn i

private theorem dcomp {f : E → ℝ} {g : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) (i : I) :
    D i (f ∘ g) x=∑ j : I,D j f (g x)*D i (fun y=>g y j) x := by
  have hslot (j : I) : fderiv ℝ g x (e i) j=D i (fun y=>g y j) x := by
    unfold D Coordinate.partialAlong
    change _=fderiv ℝ ((ContinuousLinearMap.proj j : E →L[ℝ] ℝ) ∘ g) x (e i)
    rw [((ContinuousLinearMap.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
    rfl
  have hb : fderiv ℝ g x (e i)=∑ j : I,D i (fun y=>g y j) x • e j := by
    ext j
    rw [hslot j]
    simp [e,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  unfold D Coordinate.partialAlong
  rw [fderiv_comp _ hf hg,ContinuousLinearMap.comp_apply,hb,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [map_smul,smul_eq_mul,mul_comm]; rfl

private def pLen (y : E) : ℝ := Real.sqrt (y 0^2+y 1^2+y 2^2)
private def qLen (y : E) : ℝ := Real.sqrt (y 3^2+y 4^2)
private def auxGood : Set E := {y | 0<pLen y ∧ 0<qLen y}

private theorem pLen_sq (y : E) : pLen y^2=y 0^2+y 1^2+y 2^2 :=
  Real.sq_sqrt (by positivity)
private theorem qLen_sq (y : E) : qLen y^2=y 3^2+y 4^2 :=
  Real.sq_sqrt (by positivity)
private theorem pLen_cont : Continuous pLen := by unfold pLen; fun_prop
private theorem qLen_cont : Continuous qLen := by unfold qLen; fun_prop
private theorem auxGood_open : IsOpen auxGood :=
  (isOpen_lt continuous_const pLen_cont).inter (isOpen_lt continuous_const qLen_cont)
private theorem pLen_cd : ContDiffOn ℝ ∞ pLen auxGood := by
  unfold pLen
  apply (by fun_prop : ContDiffOn ℝ ∞ (fun y:E=>y 0^2+y 1^2+y 2^2) auxGood).sqrt
  intro y hy h
  have h' := pLen_sq y
  rw [h] at h'
  exact (ne_of_gt hy.1) (sq_eq_zero_iff.mp h')
private theorem qLen_cd : ContDiffOn ℝ ∞ qLen auxGood := by
  unfold qLen
  apply (by fun_prop : ContDiffOn ℝ ∞ (fun y:E=>y 3^2+y 4^2) auxGood).sqrt
  intro y hy h
  have h' := qLen_sq y
  rw [h] at h'
  exact (ne_of_gt hy.2) (sq_eq_zero_iff.mp h')

private theorem dpLen {y : E} (hy : y∈auxGood) (i : I) :
    D i pLen y=(y 0*e i 0+y 1*e i 1+y 2*e i 2)/pLen y := by
  have hd := (pLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hf (j : I) : DifferentiableAt ℝ (fun x:E=>x j) y := by fun_prop
  have h := congrArg (fun f=>D i f y) (funext fun z=>show pLen z*pLen z=
    z 0*z 0+z 1*z 1+z 2*z 2 by simpa [pow_two] using pLen_sq z)
  have hv (j : I) : DifferentiableAt ℝ (fun z=>z j*z j) y := (hf j).fun_mul (hf j)
  have hv01 : DifferentiableAt ℝ (fun z=>z 0*z 0+z 1*z 1) y := (hv 0).fun_add (hv 1)
  rw [dmul hd hd,dadd hv01 (hv 2),dadd (hv 0) (hv 1),
    dmul (hf 0) (hf 0),dmul (hf 1) (hf 1),dmul (hf 2) (hf 2)] at h
  simp only [fluxD_coord] at h
  apply (eq_div_iff hy.1.ne').mpr
  linear_combination h/2

private theorem dqLen {y : E} (hy : y∈auxGood) (i : I) :
    D i qLen y=(y 3*e i 3+y 4*e i 4)/qLen y := by
  have hd := (qLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hf (j : I) : DifferentiableAt ℝ (fun x:E=>x j) y := by fun_prop
  have h := congrArg (fun f=>D i f y) (funext fun z=>show qLen z*qLen z=
    z 3*z 3+z 4*z 4 by simpa [pow_two] using qLen_sq z)
  have hv (j : I) : DifferentiableAt ℝ (fun z=>z j*z j) y := (hf j).fun_mul (hf j)
  rw [dmul hd hd,dadd (hv 3) (hv 4),
    dmul (hf 3) (hf 3),dmul (hf 4) (hf 4)] at h
  simp only [fluxD_coord] at h
  apply (eq_div_iff hy.2.ne').mpr
  linear_combination h/2

private def projAux (ν : ℝ) (y : E) : E :=
  ![radius ν*y 0/pLen y,radius ν*y 1/pLen y,radius ν*y 2/pLen y,
    y 3/qLen y,y 4/qLen y]

private theorem projAux_cd (ν : ℝ) : ContDiffOn ℝ ∞ (projAux ν) auxGood := by
  rw [contDiffOn_pi]
  intro i
  have hp (j : I) : ContDiffOn ℝ ∞ (fun y:E=>radius ν*y j/pLen y) auxGood :=
    (contDiffOn_const.mul (by fun_prop)).div pLen_cd fun _ hy=>hy.1.ne'
  have hq (j : I) : ContDiffOn ℝ ∞ (fun y:E=>y j/qLen y) auxGood :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun y:E=>y j) auxGood).div qLen_cd fun _ hy=>hy.2.ne'
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hq 3
  · exact hq 4

private theorem projAux_levels {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {y : E} (hy : y∈auxGood) :
    pLen (projAux ν y)=radius ν ∧ qLen (projAux ν y)=1 := by
  have hp := pLen_sq y
  have hq := qLen_sq y
  have hp' := pLen_sq (projAux ν y)
  have hq' := qLen_sq (projAux ν y)
  change pLen (projAux ν y)^2=(radius ν*y 0/pLen y)^2+
    (radius ν*y 1/pLen y)^2+(radius ν*y 2/pLen y)^2 at hp'
  change qLen (projAux ν y)^2=(y 3/qLen y)^2+(y 4/qLen y)^2 at hq'
  constructor
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (radius_pos hν hν1).le).mp
    change pLen (projAux ν y)^2=(radius ν)^2
    rw [hp']
    field_simp [hy.1.ne']
    linear_combination -(radius ν)^2*hp
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    change qLen (projAux ν y)^2=1^2
    rw [hq']
    field_simp [hy.2.ne']
    linear_combination -hq

private theorem projAux_eq {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {y : E}
    (hp : pLen y=radius ν) (hq : qLen y=1) : projAux ν y=y := by
  ext i
  fin_cases i <;> simp [projAux,hp,hq,(radius_pos hν hν1).ne']

private def meridW (ν : ℝ) (y : E) : ℝ := center ν+y 2
private def angle3 (y : E) : ℝ := y 3/qLen y
private def angle4 (y : E) : ℝ := y 4/qLen y
private def rawPoint (ν t : ℝ) (y : E) : E :=
    ![t,y 0,y 1,meridW ν y*angle3 y,meridW ν y*angle4 y]

private theorem angle_sq {y : E} (hy : y∈auxGood) : angle3 y^2+angle4 y^2=1 := by
  unfold angle3 angle4
  field_simp [hy.2.ne']
  exact (qLen_sq y).symm

private theorem angle_cd (j : I) : ContDiffOn ℝ ∞ (fun y:E=>y j/qLen y) auxGood :=
  (by fun_prop : ContDiffOn ℝ ∞ (fun y:E=>y j) auxGood).div qLen_cd fun _ hy=>hy.2.ne'

private theorem rawPoint_cd (ν t : ℝ) : ContDiffOn ℝ ∞ (rawPoint ν t) auxGood := by
  rw [contDiffOn_pi]
  intro i
  have hw : ContDiffOn ℝ ∞ (meridW ν) auxGood := by unfold meridW; fun_prop
  fin_cases i
  · exact contDiffOn_const
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun y:E=>y 0) auxGood)
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun y:E=>y 1) auxGood)
  · exact hw.mul (angle_cd 3)
  · exact hw.mul (angle_cd 4)

private theorem rawPoint_width {ν t : ℝ} {y : E} (hy : y∈auxGood) (hw : 0<meridW ν y) :
    fluxWidth (rawPoint ν t y)=meridW ν y := by
  have he : u2 (rawPoint ν t y)=(meridW ν y)^2 := by
    change (meridW ν y*angle3 y)^2+(meridW ν y*angle4 y)^2=_
    linear_combination (meridW ν y)^2*angle_sq hy
  unfold fluxWidth
  rw [he,Real.sqrt_sq hw.le]

private theorem projAux_width {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {y : E} (hy : y∈auxGood) :
    0<meridW ν (projAux ν y) := by
  have hp := (projAux_levels hν hν1 hy).1
  have hs := pLen_sq (projAux ν y)
  rw [hp] at hs
  have he : |projAux ν y 2| ≤ radius ν := by
    apply (sq_le_sq₀ (abs_nonneg _) (radius_pos hν hν1).le).mp
    rw [sq_abs]
    linarith [sq_nonneg (projAux ν y 0),sq_nonneg (projAux ν y 1)]
  unfold meridW
  linarith [(abs_le.mp he).1,radius_lt_center hν hν1]

private theorem rawPoint_horizon {ν t : ℝ} (hν : 0<ν) (hν1 : ν<1) {y : E} (hy : y∈auxGood)
    (hp : pLen y=radius ν) (hw : 0<meridW ν y) : rho ν (rawPoint ν t y)=1 := by
  apply (rho_eq_iff hν zero_lt_one (by simpa using hν1) _).mpr
  simp only [mul_one]
  change u1 (rawPoint ν t y)+(fluxWidth (rawPoint ν t y)-center ν)^2=(radius ν)^2
  rw [rawPoint_width hy hw]
  have hs := pLen_sq y
  rw [hp] at hs
  change y 0^2+y 1^2+(meridW ν y-center ν)^2=(radius ν)^2
  unfold meridW
  linarith [hs]

private def rawRegion (ν t : ℝ) (V : Set E) : Set E :=
   auxGood ∩ {y | 0<meridW ν y} ∩ rawPoint ν t ⁻¹' V

private theorem rawRegion_open {ν t : ℝ} {V : Set E} (ho : IsOpen V) :
    IsOpen (rawRegion ν t V) := by
  have hw : Continuous (meridW ν) := by unfold meridW; fun_prop
  have hh : IsOpen (auxGood∩rawPoint ν t ⁻¹' V) :=
    (rawPoint_cd ν t).continuousOn.isOpen_inter_preimage auxGood_open ho
  have he : rawRegion ν t V=(auxGood∩rawPoint ν t ⁻¹' V)∩{y | 0<meridW ν y} := by
    ext y
    simp [rawRegion,and_left_comm,and_comm]
  rw [he]
  exact hh.inter (isOpen_lt continuous_const hw)

private def rawRadial (ν t : ℝ) (G : E → E) (y : E) : ℝ :=
  angle3 y*G (rawPoint ν t y) 3+angle4 y*G (rawPoint ν t y) 4

private def rawCurrent (ν t : ℝ) (G : E → E) (y : E) : E :=
  ![meridW ν y*G (rawPoint ν t y) 1,meridW ν y*G (rawPoint ν t y) 2,
    meridW ν y*rawRadial ν t G y,
    G (rawPoint ν t y) 3-angle3 y*rawRadial ν t G y,
    G (rawPoint ν t y) 4-angle4 y*rawRadial ν t G y]

private theorem rawCurrent_cd {ν t : ℝ} {G : E → E} {V : Set E}
    (hG : ∀ i,ContDiffOn ℝ ∞ (fun x=>G x i) V) (i : I) :
    ContDiffOn ℝ ∞ (fun y=>rawCurrent ν t G y i) (rawRegion ν t V) := by
  have hv : rawRegion ν t V⊆auxGood := fun _ hy=>hy.1.1
  have hP := (rawPoint_cd ν t).mono hv
  have hg (j : I) := (hG j).comp hP (fun _ hy=>hy.2)
  have h3 := (angle_cd 3).mono hv
  have h4 := (angle_cd 4).mono hv
  have hw : ContDiffOn ℝ ∞ (meridW ν) (rawRegion ν t V) := by unfold meridW; fun_prop
  have hr : ContDiffOn ℝ ∞ (rawRadial ν t G) (rawRegion ν t V) :=
    (h3.mul (hg 3)).add (h4.mul (hg 4))
  fin_cases i
  · exact hw.mul (hg 1)
  · exact hw.mul (hg 2)
  · exact hw.mul hr
  · exact (hg 3).sub (h3.mul hr)
  · exact (hg 4).sub (h4.mul hr)

private theorem rawCurrent_tangentP {ν t : ℝ} (hν : 0<ν) (hν1 : ν<1) {G : E→E}
    {V : Set E} (hV : V⊆fixedDomain ν)
    (htan : ∀ x∈V,fluxDirectional (fixedLevel ν) (G x) x=0)
    {y : E} (hy : y∈rawRegion ν t V) :
    y 0*rawCurrent ν t G y 0+y 1*rawCurrent ν t G y 1+y 2*rawCurrent ν t G y 2=0 := by
  have hd := hV hy.2
  have ht := htan _ hy.2
  rw [fluxDirectional_level hν hν1 hd,rawPoint_width hy.1.1 hy.1.2] at ht
  have hden : (radius ν)^2*fixedLevel ν (rawPoint ν t y)≠0 :=
    mul_ne_zero (pow_ne_zero _ (radius_pos hν hν1).ne') (fluxLevel_pos hν hν1 hd).ne'
  have hn := (div_eq_zero_iff.mp ht).resolve_right hden
  change y 0*G (rawPoint ν t y) 1+y 1*G (rawPoint ν t y) 2+
    (meridW ν y-center ν)*((meridW ν y*angle3 y*G (rawPoint ν t y) 3+
      meridW ν y*angle4 y*G (rawPoint ν t y) 4)/meridW ν y)=0 at hn
  change y 0*(meridW ν y*G (rawPoint ν t y) 1)+y 1*(meridW ν y*G (rawPoint ν t y) 2)+
    y 2*(meridW ν y*rawRadial ν t G y)=0
  unfold rawRadial
  have he : meridW ν y-center ν=y 2 := by unfold meridW; ring
  rw [he] at hn
  have hw : 0<meridW ν y := hy.1.2
  field_simp [hw.ne'] at hn
  linear_combination meridW ν y*hn

private theorem rawCurrent_tangentQ {ν t : ℝ} {G : E→E} {V : Set E} {y : E}
    (hy : y∈rawRegion ν t V) :
    y 3*rawCurrent ν t G y 3+y 4*rawCurrent ν t G y 4=0 := by
  have h := qLen_sq y
  change y 3*(G (rawPoint ν t y) 3-angle3 y*rawRadial ν t G y)+
    y 4*(G (rawPoint ν t y) 4-angle4 y*rawRadial ν t G y)=0
  unfold rawRadial angle3 angle4
  field_simp [hy.1.1.2.ne']
  linear_combination (y 3*G (rawPoint ν t y) 3+y 4*G (rawPoint ν t y) 4)*h

private theorem dangle3 {y : E} (hy : y∈auxGood) (i : I) :
    D i angle3 y=e i 3/qLen y-y 3*(y 3*e i 3+y 4*e i 4)/qLen y^3 := by
  have hd := (qLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  unfold angle3
  rw [ddiv (by fun_prop) hd hy.2.ne',fluxD_coord,dqLen hy]
  field_simp [hy.2.ne']
private theorem dangle4 {y : E} (hy : y∈auxGood) (i : I) :
    D i angle4 y=e i 4/qLen y-y 4*(y 3*e i 3+y 4*e i 4)/qLen y^3 := by
  have hd := (qLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  unfold angle4
  rw [ddiv (by fun_prop) hd hy.2.ne',fluxD_coord,dqLen hy]
  field_simp [hy.2.ne']


private theorem dmeridW (ν : ℝ) (y : E) (i : I) : D i (meridW ν) y=e i 2 := by
  unfold meridW
  rw [dadd (differentiableAt_const _) (by fun_prop),dconst,zero_add,fluxD_coord]

private theorem drawPoint {ν t : ℝ} {y : E} (hy : y∈auxGood) (i : I) :
    D i (fun z=>rawPoint ν t z 0) y=0 ∧
    D i (fun z=>rawPoint ν t z 1) y=e i 0 ∧
    D i (fun z=>rawPoint ν t z 2) y=e i 1 ∧
    D i (fun z=>rawPoint ν t z 3) y=e i 2*angle3 y+meridW ν y*D i angle3 y ∧
    D i (fun z=>rawPoint ν t z 4) y=e i 2*angle4 y+meridW ν y*D i angle4 y := by
  have hw : DifferentiableAt ℝ (meridW ν) y := by unfold meridW; fun_prop
  have h3 : DifferentiableAt ℝ angle3 y := ((angle_cd 3).contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have h4 : DifferentiableAt ℝ angle4 y := ((angle_cd 4).contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨dconst _ _ _,fluxD_coord _ _ _,fluxD_coord _ _ _,?_,?_⟩
  · change D i (fun z=>meridW ν z*angle3 z) y=_
    rw [dmul hw h3,dmeridW]
  · change D i (fun z=>meridW ν z*angle4 z) y=_
    rw [dmul hw h4,dmeridW]

private theorem rawCurrent_div {ν t : ℝ} {G : E→E} {V : Set E}
    (ho : IsOpen V) (hG : ∀ i,ContDiffOn ℝ ∞ (fun x=>G x i) V)
    {y : E} (hy : y∈rawRegion ν t V) (hq : qLen y=1)
    (hzero : D 0 (fun x=>G x 0) (rawPoint ν t y)=0) :
    fluxDivergence (rawCurrent ν t G) y=meridW ν y*fluxDivergence G (rawPoint ν t y) := by
  let x := rawPoint ν t y
  let H (j : I) := fun z=>G (rawPoint ν t z) j
  have hGd (j : I) := ((hG j).contDiffAt (ho.mem_nhds hy.2)).differentiableAt (by simp)
  have hP := ((rawPoint_cd ν t).contDiffAt (auxGood_open.mem_nhds hy.1.1)).differentiableAt (by simp)
  have hdH (j : I) : DifferentiableAt ℝ (H j) y := (hGd j).comp y hP
  have h3 : DifferentiableAt ℝ angle3 y := ((angle_cd 3).contDiffAt (auxGood_open.mem_nhds hy.1.1)).differentiableAt (by simp)
  have h4 : DifferentiableAt ℝ angle4 y := ((angle_cd 4).contDiffAt (auxGood_open.mem_nhds hy.1.1)).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (meridW ν) y := by unfold meridW; fun_prop
  have hRd : DifferentiableAt ℝ (rawRadial ν t G) y := (h3.mul (hdH 3)).add (h4.mul (hdH 4))
  have ha3 : angle3 y=y 3 := by simp [angle3,hq]
  have ha4 : angle4 y=y 4 := by simp [angle4,hq]
  have hnorm := qLen_sq y
  rw [hq,one_pow] at hnorm
  have hH (i j : I) : D i (H j) y =
      D 1 (fun z=>G z j) x*e i 0+D 2 (fun z=>G z j) x*e i 1+
      D 3 (fun z=>G z j) x*(e i 2*angle3 y+meridW ν y*D i angle3 y)+
      D 4 (fun z=>G z j) x*(e i 2*angle4 y+meridW ν y*D i angle4 y) := by
    change D i ((fun z=>G z j) ∘ rawPoint ν t) y=_
    rw [dcomp (hGd j) hP,Fin.sum_univ_five,(drawPoint hy.1.1 i).1,
      (drawPoint hy.1.1 i).2.1,(drawPoint hy.1.1 i).2.2.1,
      (drawPoint hy.1.1 i).2.2.2.1,(drawPoint hy.1.1 i).2.2.2.2,mul_zero,zero_add]
  have hrad (i : I) : D i (rawRadial ν t G) y =
      D i angle3 y*H 3 y+angle3 y*D i (H 3) y+
      (D i angle4 y*H 4 y+angle4 y*D i (H 4) y) := by
    change D i (fun z=>angle3 z*H 3 z+angle4 z*H 4 z) y=_
    have h31 : DifferentiableAt ℝ (fun z=>angle3 z*H 3 z) y := h3.fun_mul (hdH 3)
    have h41 : DifferentiableAt ℝ (fun z=>angle4 z*H 4 z) y := h4.fun_mul (hdH 4)
    rw [dadd h31 h41,dmul h3 (hdH 3),dmul h4 (hdH 4)]
  have hdiv0 :
      D 0 (fun z=>rawCurrent ν t G z 0) y=meridW ν y*D 1 (fun z=>G z 1) x := by
    change D 0 (fun z=>meridW ν z*H 1 z) y=_
    rw [dmul hw (hdH 1),dmeridW,hH,dangle3 hy.1.1,dangle4 hy.1.1]
    simp [e]
  have hdiv1 :
      D 1 (fun z=>rawCurrent ν t G z 1) y=meridW ν y*D 2 (fun z=>G z 2) x := by
    change D 1 (fun z=>meridW ν z*H 2 z) y=_
    rw [dmul hw (hdH 2),dmeridW,hH,dangle3 hy.1.1,dangle4 hy.1.1]
    simp [e]
  have hdiv2 :
      D 2 (fun z=>rawCurrent ν t G z 2) y=rawRadial ν t G y+
        meridW ν y*(y 3*(y 3*D 3 (fun z=>G z 3) x+y 4*D 4 (fun z=>G z 3) x)+
          y 4*(y 3*D 3 (fun z=>G z 4) x+y 4*D 4 (fun z=>G z 4) x)) := by
    change D 2 (fun z=>meridW ν z*rawRadial ν t G z) y=_
    rw [dmul hw hRd,dmeridW,hrad,hH,hH]
    simp [dangle3 hy.1.1,dangle4 hy.1.1,e,ha3,ha4,mul_comm]
  have hdivq (i : I) (h : i=3 ∨ i=4) :
      D i (fun z=>rawCurrent ν t G z i) y=
        D i (H i) y-D i (fun z=>z i/qLen z) y*rawRadial ν t G y-
          (y i/qLen y)*D i (rawRadial ν t G) y := by
    rcases h with rfl|rfl
    · change D 3 (fun z=>H 3 z-angle3 z*rawRadial ν t G z) y=_
      have hd : DifferentiableAt ℝ (fun z=>angle3 z*rawRadial ν t G z) y := h3.fun_mul hRd
      rw [dsub (hdH 3) hd,dmul h3 hRd]
      change _=D 3 (H 3) y-D 3 angle3 y*rawRadial ν t G y-angle3 y*D 3 (rawRadial ν t G) y
      ring
    · change D 4 (fun z=>H 4 z-angle4 z*rawRadial ν t G z) y=_
      have hd : DifferentiableAt ℝ (fun z=>angle4 z*rawRadial ν t G z) y := h4.fun_mul hRd
      rw [dsub (hdH 4) hd,dmul h4 hRd]
      change _=D 4 (H 4) y-D 4 angle4 y*rawRadial ν t G y-angle4 y*D 4 (rawRadial ν t G) y
      ring
  have hchain (j : I) : y 3*D 3 (H j) y+y 4*D 4 (H j) y=0 := by
    rw [hH,hH]
    simp [dangle3 hy.1.1,dangle4 hy.1.1,hq,e]
    linear_combination (meridW ν y*(y 3*D 3 (fun z=>G z j) x+y 4*D 4 (fun z=>G z j) x))*hnorm
  have hang : y 3*D 3 angle3 y+y 4*D 4 angle3 y=0 ∧
      y 3*D 3 angle4 y+y 4*D 4 angle4 y=0 := by
    constructor
    · simp [dangle3 hy.1.1,hq,e]
      linear_combination y 3*hnorm
    · simp [dangle4 hy.1.1,hq,e]
      linear_combination y 4*hnorm
  have hradzero : y 3*D 3 (rawRadial ν t G) y+y 4*D 4 (rawRadial ν t G) y=0 := by
    rw [hrad,hrad]
    linear_combination H 3 y*hang.1+H 4 y*hang.2+angle3 y*hchain 3+angle4 y*hchain 4
  have htrace : D 3 angle3 y+D 4 angle4 y=1 := by
    simp [dangle3 hy.1.1,dangle4 hy.1.1,e,hq]
    linarith only [hnorm]
  have hq' := congrArg (fun i=>i) (hdivq 3 (Or.inl rfl))
  have hq'' := hdivq 4 (Or.inr rfl)
  change D 3 (fun z=>rawCurrent ν t G z 3) y=
    D 3 (H 3) y-D 3 angle3 y*rawRadial ν t G y-angle3 y*D 3 (rawRadial ν t G) y at hq'
  change D 4 (fun z=>rawCurrent ν t G z 4) y=
    D 4 (H 4) y-D 4 angle4 y*rawRadial ν t G y-angle4 y*D 4 (rawRadial ν t G) y at hq''
  have hsum :
      D 3 (fun z=>rawCurrent ν t G z 3) y+D 4 (fun z=>rawCurrent ν t G z 4) y=
      D 3 (H 3) y+D 4 (H 4) y-rawRadial ν t G y := by
    rw [hq',hq'',ha3,ha4]
    linear_combination -rawRadial ν t G y*htrace-hradzero
  unfold fluxDivergence
  rw [Fin.sum_univ_five,Fin.sum_univ_five,hdiv0,hdiv1,hdiv2]
  have hz : D 0 (fun z=>G z 0) x=0 := hzero
  rw [hz,zero_add]
  rw [add_assoc (meridW ν y*D 1 (fun z=>G z 1) x+meridW ν y*D 2 (fun z=>G z 2) x) _ _]
  -- Combine the last two angular slots before using the exact cylindrical chain rule.
  have h34 := hsum
  rw [hH,hH] at h34
  simp [dangle3 hy.1.1,dangle4 hy.1.1,hq,e,ha3,ha4] at h34
  linear_combination h34

private def divP (A : E→E) (y : E) : ℝ :=
  D 0 (fun z=>A z 0) y+D 1 (fun z=>A z 1) y+D 2 (fun z=>A z 2) y
private def divQ (A : E→E) (y : E) : ℝ :=
  D 3 (fun z=>A z 3) y+D 4 (fun z=>A z 4) y

private theorem fluxDivergence_split (A : E→E) (y : E) :
    fluxDivergence A y=divP A y+divQ A y := by
  unfold fluxDivergence divP divQ
  rw [Fin.sum_univ_five]
  ring

private theorem pTraceCorrection {A : E→E} {V : Set E} (ho : IsOpen V)
    (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (ht : ∀ y∈V,y 0*A y 0+y 1*A y 1+y 2*A y 2=0)
    {z : E} (hz : z∈V) :
    z 0*(z 0*D 0 (fun y=>A y 0) z+z 1*D 0 (fun y=>A y 1) z+z 2*D 0 (fun y=>A y 2) z)+
      z 1*(z 0*D 1 (fun y=>A y 0) z+z 1*D 1 (fun y=>A y 1) z+z 2*D 1 (fun y=>A y 2) z)+
      z 2*(z 0*D 2 (fun y=>A y 0) z+z 1*D 2 (fun y=>A y 1) z+z 2*D 2 (fun y=>A y 2) z)=0 := by
  have he : (fun y=>y 0*A y 0+y 1*A y 1+y 2*A y 2)=ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact ht y hy
  have hh (i : I) := congrArg (fun L : E →L[ℝ] ℝ=>L (e i)) (he.fderiv_eq (𝕜:=ℝ))
  have hd (i : I) := ((hA i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hp (i : I) : DifferentiableAt ℝ (fun y:E=>y i) z := by fun_prop
  have hmul (i : I) : DifferentiableAt ℝ (fun y=>y i*A y i) z := (hp i).mul (hd i)
  have hj (i : I) : e i 0*A z 0+z 0*D i (fun y=>A y 0) z+
    (e i 1*A z 1+z 1*D i (fun y=>A y 1) z)+
    (e i 2*A z 2+z 2*D i (fun y=>A y 2) z)=0 := by
    have hi := hh i
    change D i (fun y=>y 0*A y 0+y 1*A y 1+y 2*A y 2) z=D i (fun _=>0) z at hi
    have hm01 : DifferentiableAt ℝ (fun y=>y 0*A y 0+y 1*A y 1) z := (hmul 0).fun_add (hmul 1)
    rw [dadd hm01 (hmul 2),dadd (hmul 0) (hmul 1),
      dmul (hp 0) (hd 0),dmul (hp 1) (hd 1),dmul (hp 2) (hd 2),dconst] at hi
    simpa only [fluxD_coord] using hi
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  simp [e] at h0 h1 h2
  linear_combination z 0*h0+z 1*h1+z 2*h2-ht z hz

private theorem qTraceCorrection {A : E→E} {V : Set E} (ho : IsOpen V)
    (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (ht : ∀ y∈V,y 3*A y 3+y 4*A y 4=0)
    {z : E} (hz : z∈V) :
    z 3*(z 3*D 3 (fun y=>A y 3) z+z 4*D 3 (fun y=>A y 4) z)+
      z 4*(z 3*D 4 (fun y=>A y 3) z+z 4*D 4 (fun y=>A y 4) z)=0 := by
  have he : (fun y=>y 3*A y 3+y 4*A y 4)=ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact ht y hy
  have hh (i : I) := congrArg (fun L : E →L[ℝ] ℝ=>L (e i)) (he.fderiv_eq (𝕜:=ℝ))
  have hd (i : I) := ((hA i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hp (i : I) : DifferentiableAt ℝ (fun y:E=>y i) z := by fun_prop
  have hmul (i : I) : DifferentiableAt ℝ (fun y=>y i*A y i) z := (hp i).mul (hd i)
  have hj (i : I) : e i 3*A z 3+z 3*D i (fun y=>A y 3) z+
    (e i 4*A z 4+z 4*D i (fun y=>A y 4) z)=0 := by
    have hi := hh i
    change D i (fun y=>y 3*A y 3+y 4*A y 4) z=D i (fun _=>0) z at hi
    rw [dadd (hmul 3) (hmul 4),dmul (hp 3) (hd 3),dmul (hp 4) (hd 4),dconst] at hi
    simpa only [fluxD_coord] using hi
  have h3 := hj 3
  have h4 := hj 4
  simp [e] at h3 h4
  linear_combination z 3*h3+z 4*h4-ht z hz

private theorem dprojP {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {y : E} (hy : y∈auxGood)
    (i j : I) (hj : j.val<3) :
    D i (fun z=>projAux ν z j) y=radius ν/pLen y*(e i j-
      if i.val<3 then projAux ν y i*projAux ν y j/(radius ν)^2 else 0) := by
  have hp := (pLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hj' : (fun z=>projAux ν z j)=(fun z=>radius ν*z j/pLen z) := by
    funext z
    fin_cases j <;> simp_all [projAux]
  have hcoord : DifferentiableAt ℝ (fun z:E=>z j) y := by fun_prop
  have hnum : DifferentiableAt ℝ (fun z=>radius ν*z j) y := (differentiableAt_const _).fun_mul hcoord
  rw [hj',ddiv hnum hp hy.1.ne',
    dmul (differentiableAt_const (radius ν)) hcoord,dconst,zero_mul,zero_add,fluxD_coord,dpLen hy]
  fin_cases i <;> fin_cases j <;> norm_num at hj
  all_goals norm_num [projAux,e,Pi.single_apply]
  all_goals field_simp [(radius_pos hν hν1).ne',hy.1.ne']

private theorem dprojQ {ν : ℝ} {y : E} (hy : y∈auxGood)
    (i j : I) (hj : 3 ≤ j.val) :
    D i (fun z=>projAux ν z j) y=(qLen y)⁻¹*(e i j-
      if 3 ≤ i.val then projAux ν y i*projAux ν y j else 0) := by
  have hq := (qLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hj' : (fun z=>projAux ν z j)=(fun z=>z j/qLen z) := by
    funext z
    fin_cases j <;> simp_all [projAux]
  rw [hj',ddiv (by fun_prop) hq hy.2.ne',fluxD_coord,dqLen hy]
  fin_cases i <;> fin_cases j <;> norm_num at hj
  all_goals norm_num [projAux,e,Pi.single_apply]
  all_goals ring

private theorem projDivP {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {A : E→E} {V : Set E}
    (ho : IsOpen V) (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (ht : ∀ y∈V,y 0*A y 0+y 1*A y 1+y 2*A y 2=0)
    {y : E} (hy : y∈auxGood) (hz : projAux ν y∈V) :
    divP (A ∘ projAux ν) y=radius ν/pLen y*divP A (projAux ν y) := by
  let z := projAux ν y
  have hp := ((projAux_cd ν).contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hd (i : I) := ((hA i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hD (i j : I) (hi : i.val<3) :
      D i (fun w=>A (projAux ν w) j) y=radius ν/pLen y*
        (D i (fun w=>A w j) z-z i/(radius ν)^2*
          (z 0*D 0 (fun w=>A w j) z+z 1*D 1 (fun w=>A w j) z+z 2*D 2 (fun w=>A w j) z)) := by
    rw [show (fun w=>A (projAux ν w) j)=(fun w=>A w j) ∘ projAux ν from rfl,
      dcomp (hd j) hp,Fin.sum_univ_five,
      dprojP hν hν1 hy _ 0 (by decide),dprojP hν hν1 hy _ 1 (by decide),
      dprojP hν hν1 hy _ 2 (by decide),dprojQ hy _ 3 (by decide),dprojQ hy _ 4 (by decide)]
    fin_cases i <;> norm_num at hi
    all_goals norm_num [e,Pi.single_apply,z]
    all_goals ring
  have h0 := pTraceCorrection ho hA ht hz
  unfold divP Function.comp
  rw [hD 0 0 (by decide),hD 1 1 (by decide),hD 2 2 (by decide)]
  dsimp [z] at *
  linear_combination -(radius ν/pLen y/(radius ν)^2)*h0

private theorem projDivQ {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {A : E→E} {V : Set E}
    (ho : IsOpen V) (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (ht : ∀ y∈V,y 3*A y 3+y 4*A y 4=0)
    {y : E} (hy : y∈auxGood) (hz : projAux ν y∈V) :
    divQ (A ∘ projAux ν) y=(qLen y)⁻¹*divQ A (projAux ν y) := by
  let z := projAux ν y
  have hp := ((projAux_cd ν).contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hd (i : I) := ((hA i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hD (i j : I) (hi : 3 ≤ i.val) :
      D i (fun w=>A (projAux ν w) j) y=(qLen y)⁻¹*
        (D i (fun w=>A w j) z-z i*
          (z 3*D 3 (fun w=>A w j) z+z 4*D 4 (fun w=>A w j) z)) := by
    rw [show (fun w=>A (projAux ν w) j)=(fun w=>A w j) ∘ projAux ν from rfl,
      dcomp (hd j) hp,Fin.sum_univ_five,
      dprojP hν hν1 hy _ 0 (by decide),dprojP hν hν1 hy _ 1 (by decide),
      dprojP hν hν1 hy _ 2 (by decide),dprojQ hy _ 3 (by decide),dprojQ hy _ 4 (by decide)]
    fin_cases i <;> norm_num at hi
    all_goals norm_num [e,Pi.single_apply,z]
    all_goals ring
  have h0 := qTraceCorrection ho hA ht hz
  unfold divQ Function.comp
  rw [hD 3 3 (by decide),hD 4 4 (by decide)]
  dsimp [z] at *
  linear_combination -(qLen y)⁻¹*h0

private def extendedCurrent (ν : ℝ) (A : E→E) (y : E) : E :=
  fun i=>if i.val<3 then A (projAux ν y) i else radius ν*qLen y/pLen y*A (projAux ν y) i

private theorem extendedCurrent_cd {ν : ℝ} {A : E→E} {V : Set E}
    (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (hproj : MapsTo (projAux ν) auxGood V) (i : I) :
    ContDiffOn ℝ ∞ (fun y=>extendedCurrent ν A y i) auxGood := by
  have hc : ContDiffOn ℝ ∞ (fun y=>A (projAux ν y) i) auxGood := (hA i).comp (projAux_cd ν) hproj
  have hs : ContDiffOn ℝ ∞ (fun y=>radius ν*qLen y/pLen y) auxGood :=
    (contDiffOn_const.mul qLen_cd).div pLen_cd fun _ hy=>hy.1.ne'
  by_cases hi : i.val<3
  · simpa only [extendedCurrent,ite_eq_left hi] using hc
  · simpa only [extendedCurrent,ite_eq_right hi] using hs.mul hc

private theorem extendedTangentP {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {A : E→E}
    {y : E} (hy : y∈auxGood)
    (ht : projAux ν y 0*A (projAux ν y) 0+
      projAux ν y 1*A (projAux ν y) 1+projAux ν y 2*A (projAux ν y) 2=0) :
    y 0*extendedCurrent ν A y 0+y 1*extendedCurrent ν A y 1+y 2*extendedCurrent ν A y 2=0 := by
  have he := ht
  change radius ν*y 0/pLen y*A (projAux ν y) 0+
    radius ν*y 1/pLen y*A (projAux ν y) 1+
    radius ν*y 2/pLen y*A (projAux ν y) 2=0 at he
  field_simp [hy.1.ne'] at he
  have hR := radius_pos hν hν1
  have h : radius ν*(y 0*A (projAux ν y) 0+y 1*A (projAux ν y) 1+
      y 2*A (projAux ν y) 2)=0 := by linear_combination he
  simpa [extendedCurrent] using (mul_eq_zero.mp h).resolve_left hR.ne'

private theorem extendedTangentQ {ν : ℝ} {A : E→E} {y : E} (hy : y∈auxGood)
    (ht : projAux ν y 3*A (projAux ν y) 3+projAux ν y 4*A (projAux ν y) 4=0) :
    y 3*extendedCurrent ν A y 3+y 4*extendedCurrent ν A y 4=0 := by
  change y 3/qLen y*A (projAux ν y) 3+y 4/qLen y*A (projAux ν y) 4=0 at ht
  field_simp [hy.2.ne'] at ht
  simp [extendedCurrent]
  linear_combination (radius ν*qLen y/pLen y)*ht

private theorem extended_div {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {A : E→E} {V : Set E} (ho : IsOpen V)
    (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (htP : ∀ y∈V,y 0*A y 0+y 1*A y 1+y 2*A y 2=0)
    (htQ : ∀ y∈V,y 3*A y 3+y 4*A y 4=0)
    {y : E} (hy : y∈auxGood) (hz : projAux ν y∈V) :
    fluxDivergence (extendedCurrent ν A) y=radius ν/pLen y*fluxDivergence A (projAux ν y) := by
  have hP := projDivP hν hν1 ho hA htP hy hz
  have hQ := projDivQ hν hν1 ho hA htQ hy hz
  have hp := (pLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hq := (qLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hmap := ((projAux_cd ν).contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hd (i : I) : DifferentiableAt ℝ (fun z=>A (projAux ν z) i) y :=
    (((hA i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).comp y hmap
  have hn := fluxDiff_div ((differentiableAt_const (radius ν)).fun_mul hq) hp hy.1.ne'
  have hconst (i : I) (hi : 3 ≤ i.val) :
      D i (fun z=>radius ν*qLen z/pLen z) y=radius ν/pLen y*D i qLen y := by
    have hnum : DifferentiableAt ℝ (fun z=>radius ν*qLen z) y := (differentiableAt_const _).fun_mul hq
    rw [ddiv hnum hp hy.1.ne',
      dmul (differentiableAt_const (radius ν)) hq,dconst,zero_mul,zero_add,dpLen hy]
    fin_cases i <;> norm_num at hi
    all_goals norm_num [e]
    all_goals ring
  have h3 : D 3 (fun z=>extendedCurrent ν A z 3) y=radius ν/pLen y*D 3 qLen y*A (projAux ν y) 3+
      radius ν*qLen y/pLen y*D 3 (fun z=>A (projAux ν z) 3) y := by
    change D 3 (fun z=>(radius ν*qLen z/pLen z)*A (projAux ν z) 3) y=_
    rw [dmul hn (hd 3),hconst 3 (by decide)]
  have h4 : D 4 (fun z=>extendedCurrent ν A z 4) y=radius ν/pLen y*D 4 qLen y*A (projAux ν y) 4+
      radius ν*qLen y/pLen y*D 4 (fun z=>A (projAux ν z) 4) y := by
    change D 4 (fun z=>(radius ν*qLen z/pLen z)*A (projAux ν z) 4) y=_
    rw [dmul hn (hd 4),hconst 4 (by decide)]
  have ht := htQ _ hz
  have hqt : D 3 qLen y*A (projAux ν y) 3+D 4 qLen y*A (projAux ν y) 4=0 := by
    rw [dqLen hy,dqLen hy]
    simp [e]
    exact ht
  have hp' : divP (extendedCurrent ν A) y=divP (A ∘ projAux ν) y := rfl
  have hqsum : divQ (extendedCurrent ν A) y=radius ν*qLen y/pLen y*divQ (A ∘ projAux ν) y := by
    unfold divQ Function.comp
    rw [h3,h4]
    linear_combination (radius ν/pLen y)*hqt
  rw [fluxDivergence_split,fluxDivergence_split,hp',hP,hqsum,hQ]
  field_simp [hy.1.ne',hy.2.ne']

private def bumpP {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) : ContDiffBump (radius ν) :=
  ⟨radius ν/4,radius ν/2,by linarith [radius_pos hν hν1],by linarith [radius_pos hν hν1]⟩

private def bumpQ : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

private def auxCut {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (y : E) : ℝ :=
  bumpP hν hν1 (pLen y)*bumpQ (qLen y)

private def localizedCurrent {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (A : E→E) (y : E) : E :=
  fun i=>auxCut hν hν1 y*extendedCurrent ν A y i

private theorem cutP_inner {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {s : ℝ}
    (hs : s<radius ν/2) : bumpP hν hν1 s=0 := by
  apply (bumpP hν hν1).zero_of_le_dist
  rw [Real.dist_eq]
  change radius ν/2 ≤ |s-radius ν|
  linarith [neg_le_abs (s-radius ν)]
private theorem cutP_outer {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {s : ℝ}
    (hs : radius ν+radius ν/2≤s) : bumpP hν hν1 s=0 := by
  apply (bumpP hν hν1).zero_of_le_dist
  rw [Real.dist_eq]
  change radius ν/2 ≤ |s-radius ν|
  linarith [le_abs_self (s-radius ν)]
private theorem cutQ_inner {s : ℝ} (hs : s<1/2) : bumpQ s=0 := by
  apply bumpQ.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2≤|s-1|
  linarith [neg_le_abs (s-1)]
private theorem cutQ_outer {s : ℝ} (hs : 1+1/2≤s) : bumpQ s=0 := by
  apply bumpQ.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2≤|s-1|
  linarith [le_abs_self (s-1)]

private theorem localized_zero_near {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (A : E→E)
    {y : E} (hy : y∉auxGood) :
    localizedCurrent hν hν1 A =ᶠ[𝓝 y] fun _=>0 := by
  by_cases hp : 0<pLen y
  · have hq : qLen y<1/2 := by
      have hn : ¬ 0<qLen y := fun h=>hy ⟨hp,h⟩
      linarith
    filter_upwards [qLen_cont.continuousAt.eventually (Iio_mem_nhds hq)] with z hz
    ext i
    simp [localizedCurrent,auxCut,cutQ_inner hz]
  · have hh : pLen y<radius ν/2 := by linarith [radius_pos hν hν1]
    filter_upwards [pLen_cont.continuousAt.eventually (Iio_mem_nhds hh)] with z hz
    ext i
    simp [localizedCurrent,auxCut,cutP_inner hν hν1 hz]

private theorem localized_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {A : E→E} {V : Set E}
    (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (hproj : MapsTo (projAux ν) auxGood V) (i : I) :
    ContDiff ℝ ∞ (fun y=>localizedCurrent hν hν1 A y i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y∈auxGood
  · have hc := (((bumpP hν hν1).contDiff.comp_contDiffOn pLen_cd).mul
      (bumpQ.contDiff.comp_contDiffOn qLen_cd)).mul (extendedCurrent_cd hA hproj i)
    exact hc.contDiffAt (auxGood_open.mem_nhds hy)
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [localized_zero_near hν hν1 A hy] with z hz
    exact congrFun hz i

private theorem dcutComp {f : E→ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    {r : ℝ} (b : ContDiffBump r) (i : I) :
    D i (b ∘ f) x=deriv b (f x)*D i f x := by
  have hd : DifferentiableAt ℝ (b : ℝ→ℝ) (f x) := (b.contDiffAt (n:=1)).differentiableAt (by simp)
  unfold D Coordinate.partialAlong
  rw [fderiv_comp _ hd hf,ContinuousLinearMap.comp_apply]
  change fderiv ℝ b (f x) (fderiv ℝ f x (e i))=_
  calc
    _ = fderiv ℝ b (f x) ((fderiv ℝ f x (e i)) • (1:ℝ)) := by simp
    _ = _ := by rw [map_smul,smul_eq_mul]; exact mul_comm _ _


private theorem localized_div {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {A : E→E} {V : Set E}
    (ho : IsOpen V) (hA : ∀ i,ContDiffOn ℝ ∞ (fun y=>A y i) V)
    (htP : ∀ y∈V,y 0*A y 0+y 1*A y 1+y 2*A y 2=0)
    (htQ : ∀ y∈V,y 3*A y 3+y 4*A y 4=0) (hproj : MapsTo (projAux ν) auxGood V)
    {y : E} (hy : y∈auxGood) :
    fluxDivergence (localizedCurrent hν hν1 A) y=
      auxCut hν hν1 y*(radius ν/pLen y)*fluxDivergence A (projAux ν y) := by
  let B := extendedCurrent ν A
  have hp := (pLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hq := (qLen_cd.contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hbp : DifferentiableAt ℝ (bumpP hν hν1 : ℝ→ℝ) (pLen y) :=
    ((bumpP hν hν1).contDiffAt (n:=1)).differentiableAt (by simp)
  have hbq : DifferentiableAt ℝ (bumpQ : ℝ→ℝ) (qLen y) :=
    (bumpQ.contDiffAt (n:=1)).differentiableAt (by simp)
  have hp' : DifferentiableAt ℝ (fun z=>bumpP hν hν1 (pLen z)) y := hbp.comp y hp
  have hq' : DifferentiableAt ℝ (fun z=>bumpQ (qLen z)) y := hbq.comp y hq
  have hCut : DifferentiableAt ℝ (auxCut hν hν1) y := hp'.mul hq'
  have hB (i : I) := ((extendedCurrent_cd hA hproj i).contDiffAt (auxGood_open.mem_nhds hy)).differentiableAt (by simp)
  have hTP := extendedTangentP hν hν1 hy (htP _ (hproj hy))
  have hTQ := extendedTangentQ hy (htQ _ (hproj hy))
  have hDp : fluxDirectional pLen (B y) y=0 := by
    unfold fluxDirectional
    simp only [dpLen hy,Fin.sum_univ_five]
    simp [e]
    field_simp [hy.1.ne']
    simpa only [mul_zero] using hTP
  have hDq : fluxDirectional qLen (B y) y=0 := by
    unfold fluxDirectional
    simp only [dqLen hy,Fin.sum_univ_five]
    simp [e]
    field_simp [hy.2.ne']
    simpa only [mul_zero] using hTQ
  have hD (i : I) : D i (auxCut hν hν1) y=
      deriv (bumpP hν hν1) (pLen y)*D i pLen y*bumpQ (qLen y)+
      bumpP hν hν1 (pLen y)*(deriv bumpQ (qLen y)*D i qLen y) := by
    unfold auxCut
    rw [dmul hp' hq']
    exact congrArg₂ (·+·)
      (congrArg (·*bumpQ (qLen y)) (dcutComp hp (bumpP hν hν1) i))
      (congrArg (bumpP hν hν1 (pLen y)*·) (dcutComp hq bumpQ i))
  have hcutFlux : fluxDirectional (auxCut hν hν1) (B y) y=0 := by
    unfold fluxDirectional at hDp hDq ⊢
    simp only [hD,add_mul,Finset.sum_add_distrib]
    have he :
      (∑ i : I,deriv (bumpP hν hν1) (pLen y)*D i pLen y*bumpQ (qLen y)*B y i)=
        deriv (bumpP hν hν1) (pLen y)*bumpQ (qLen y)*(∑ i : I,D i pLen y*B y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>by ring
    rw [he, hDp, mul_zero,zero_add]
    have he' : (∑ i : I,bumpP hν hν1 (pLen y)*(deriv bumpQ (qLen y)*D i qLen y)*B y i)=
        bumpP hν hν1 (pLen y)*deriv bumpQ (qLen y)*(∑ i : I,D i qLen y*B y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>by ring
    rw [he',hDq,mul_zero]
  have hslot (i : I) : D i (fun z=>localizedCurrent hν hν1 A z i) y=
      D i (auxCut hν hν1) y*B y i+auxCut hν hν1 y*D i (fun z=>B z i) y :=
    dmul hCut (hB i) i
  unfold fluxDivergence
  simp only [hslot,Finset.sum_add_distrib,← Finset.mul_sum]
  change fluxDirectional (auxCut hν hν1) (B y) y+
    auxCut hν hν1 y*fluxDivergence B y=_
  rw [hcutFlux,zero_add,extended_div hν hν1 ho hA htP htQ hy (hproj hy)]
  unfold fluxDivergence
  ring

private def auxCoord : EuclideanSpace ℝ I ≃L[ℝ] E :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : I=>ℝ)

private theorem auxCoord_single (i : I) : auxCoord (EuclideanSpace.single i 1)=e i := by
  ext j
  simp [auxCoord,e,EuclideanSpace.single,Pi.single_apply,eq_comm]

private theorem localized_compact {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (A : E→E) :
    HasCompactSupport (auxCoord.symm ∘ localizedCurrent hν hν1 A ∘ auxCoord) := by
  let M := max (radius ν+radius ν/2) (1+1/2:ℝ)
  let K : Set E := Icc (fun _=>-M) (fun _=>M)
  have hk : IsCompact K := isCompact_Icc
  refine HasCompactSupport.intro (hk.image auxCoord.symm.continuous) (fun z hz=>?_ )
  let y := auxCoord z
  have hy : y∉K := fun h=>hz ⟨y,h,auxCoord.symm_apply_apply z⟩
  have he : radius ν+radius ν/2≤pLen y ∨ 1+1/2≤qLen y := by
    by_contra! hn
    have hM : 0≤M := by unfold M; positivity
    apply hy
    have hbound (i : I) : |y i|≤M := by
      apply (sq_le_sq₀ (abs_nonneg _) hM).mp
      rw [sq_abs]
      have hp := pLen_sq y
      have hq := qLen_sq y
      have hpm : pLen y≤M := hn.1.le.trans (le_max_left _ _)
      have hqm : qLen y≤M := hn.2.le.trans (le_max_right _ _)
      have hp' : pLen y^2≤M^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpm 2
      have hq' : qLen y^2≤M^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hqm 2
      rw [hp] at hp'
      rw [hq] at hq'
      fin_cases i
      · change y 0^2≤M^2; linarith [sq_nonneg (y 1),sq_nonneg (y 2)]
      · change y 1^2≤M^2; linarith [sq_nonneg (y 0),sq_nonneg (y 2)]
      · change y 2^2≤M^2; linarith [sq_nonneg (y 0),sq_nonneg (y 1)]
      · change y 3^2≤M^2; linarith [sq_nonneg (y 4)]
      · change y 4^2≤M^2; linarith [sq_nonneg (y 3)]
    exact ⟨fun i=>(abs_le.mp (hbound i)).1,fun i=>(abs_le.mp (hbound i)).2⟩
  have h0 : localizedCurrent hν hν1 A y=0 := by
    ext i
    rcases he with h|h
    · simp [localizedCurrent,auxCut,cutP_outer hν hν1 h]
    · simp [localizedCurrent,auxCut,cutQ_outer h]
  simp only [Function.comp_apply]
  change auxCoord.symm (localizedCurrent hν hν1 A y)=0
  rw [h0,map_zero]

private theorem compact_nonnegative_div_zero {J : E→E}
    (hc : ∀ i,ContDiff ℝ ∞ (fun y=>J y i))
    (hk : HasCompactSupport (auxCoord.symm ∘ J ∘ auxCoord))
    (hn : ∀ y,0≤fluxDivergence J y) : ∀ y,fluxDivergence J y=0 := by
  let W := auxCoord.symm ∘ J ∘ auxCoord
  have hcJ : ContDiff ℝ ∞ J := contDiff_pi.mpr hc
  have hcW : ContDiff ℝ 1 W :=
    (auxCoord.symm.contDiff.comp (hcJ.comp auxCoord.contDiff)).of_le (by simp)
  let f := fun z : EuclideanSpace ℝ I => ∑ i : I,
    fderiv ℝ (fun z=>W z i) z (EuclideanSpace.single i 1)
  have hf (z) : f z=fluxDivergence J (auxCoord z) := by
    unfold f fluxDivergence
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ ((fun x=>J x i) ∘ auxCoord) z (EuclideanSpace.single i 1)=_
    have hd : DifferentiableAt ℝ (fun x=>J x i) (auxCoord z) := (hc i).differentiable (by simp) _
    rw [fderiv_comp _ hd auxCoord.differentiableAt,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.fderiv]
    change fderiv ℝ (fun x=>J x i) (auxCoord z) (auxCoord (EuclideanSpace.single i 1))=_
    rw [auxCoord_single]
    rfl
  have hφ (i : I) : TruthMines.Core.Analysis.IsC1TestOn univ (fun z=>W z i) :=
    ⟨(EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hcW,
      hk.comp_left (g:=fun v : EuclideanSpace ℝ I=>v i) rfl,Set.subset_univ _⟩
  have hi : MeasureTheory.Integrable f := MeasureTheory.integrable_finsetSum _ fun i _=>
    (hφ i).integrable_fderiv (EuclideanSpace.single i 1)
  have hz : ∫ z, f z=0 := ManifoldDivergence.integral_divergence_eq_zero_of_hasCompactSupport W hcW hk
  have hpos : 0≤f := fun z=>by rw [hf]; exact hn _
  have hcon : Continuous f := by
    unfold f
    exact continuous_finsetSum _ fun i _=>((hφ i).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg hpos hi).mp hz
  have hall := (hcon.ae_eq_iff_eq MeasureTheory.volume (continuous_const (y:=(0:ℝ)))).mp hae
  intro y
  have he := congrFun hall (auxCoord.symm y)
  rw [hf,auxCoord.apply_symm_apply] at he
  exact he

private theorem dtime_of_shift {f : E→ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (ht : ∀ s:ℝ, f (shift s x)=f x) : D 0 f x=0 := by
  have hl : HasDerivAt (fun s:ℝ=>shift s x) (e 0) 0 := by
    simpa [shift] using (((hasDerivAt_id' (0:ℝ)).smul_const (e 0)).const_add x)
  have hd : HasFDerivAt f (fderiv ℝ f x) (shift 0 x) := by simpa [shift] using hf.hasFDerivAt
  have he := hd.comp_hasDerivAt (0:ℝ) hl
  have h : (fun s=>f (shift s x))=(fun _:ℝ=>f x) := funext ht
  change HasDerivAt (fun s=>f (shift s x)) (D 0 f x) 0 at he
  rw [h] at he
  exact he.unique (hasDerivAt_const _ _)

private theorem fixedFactor_shift (ν t : ℝ) (x : E) :
    fixedFactor ν (shift t x)=fixedFactor ν x := by
  have h1 : u1 (shift t x)=u1 x := by simp [u1,shift,e]
  have h2 : u2 (shift t x)=u2 x := by simp [u2,shift,e]
  have hM : fixedMeridian ν (shift t x)=fixedMeridian ν x := by
    ext i; fin_cases i <;> simp [fixedMeridian,shift,e,u2]
  simp only [fixedFactor,fixedLevel,hM,h1,h2,rho_shift]

private theorem corrected_time_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {F : E→E} {U : Set E} (ho : IsOpen U) (hF : ∀ i,ContDiffOn ℝ ∞ (fun x=>F x i) U)
    (hstat : ∀ s x, x∈U → F (shift s x)=F x)
    {x : E} (hx : x∈U∩fixedDomain ν) :
    D 0 (fun y=>correctedFlux ν F y 0) x=0 := by
  apply dtime_of_shift (((correctedFlux_cd hν hν1 ho hF 0).contDiffAt
    ((ho.inter (fixedDomain_open ν)).mem_nhds hx)).differentiableAt (by simp))
  intro t
  simp [correctedFlux,fixedRadial,hstat t x hx.1,fixedFactor_shift]

private theorem rawPoint_lift {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : rho ν x=1) : ∃ y∈auxGood,pLen y=radius ν ∧ qLen y=1 ∧
      rawPoint ν (x 0) y=x := by
  have hd := horizon_fixedDomain hν hν1 hx
  have hw := fluxWidth_pos hd
  let y : E := ![x 1,x 2,fluxWidth x-center ν,x 3/fluxWidth x,x 4/fluxWidth x]
  have hp := fixedLevel_square hν hν1 x
  rw [(fixedLevel_eq_one_iff hν hν1 x).mpr hx,one_pow,mul_one] at hp
  have hp' : pLen y=radius ν := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (radius_pos hν hν1).le).mp
    change pLen y^2=(radius ν)^2
    rw [pLen_sq]
    change x 1^2+x 2^2+(fluxWidth x-center ν)^2=(radius ν)^2
    exact hp.symm
  have hq : qLen y=1 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    change qLen y^2=1^2
    rw [qLen_sq]
    change (x 3/fluxWidth x)^2+(x 4/fluxWidth x)^2=1^2
    field_simp [hw.ne']
    exact (fluxWidth_sq x).symm
  refine ⟨y,⟨by rw [hp']; exact radius_pos hν hν1,by rw [hq]; norm_num⟩,hp',hq,?_⟩
  ext i
  fin_cases i <;> simp [rawPoint,y,meridW,angle3,angle4,hq] <;> field_simp [hw.ne']

end TruthMines.Results.BlackRingRigidity.Toroidal

namespace TruthMines.Results.BlackRingRigidity
open Toroidal

/-- A stationary current tangent to the true horizon defining function
has zero divergence on the horizon if its divergence there is
nonnegative. The compact fixed-product sphere integration uses the true
positive defining-function factor and no metric-specific hypothesis. -/
theorem horizon_divergence_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {F : E→E} {U : Set E} (ho : IsOpen U)
    (hCover : ∀ x,rho ν x=1→x∈U)
    (_hU : ∀ t, MapsTo (shift t) U U)
    (hstat : ∀ t x,x∈U→F (shift t x)=F x)
    (hSmooth : ∀ i,ContDiffOn ℝ ∞ (fun x=>F x i) U)
    (hTan : ∀ x∈U,∑ i : I,D i (rho ν) x*F x i=0)
    (hNonneg : ∀ x,rho ν x=1→0≤∑ i : I,D i (fun y=>F y i) x) :
    ∀ x,rho ν x=1→∑ i : I,D i (fun y=>F y i) x=0 := by
  intro x hx
  let V := U∩fixedDomain ν
  let G := correctedFlux ν F
  let t := x 0
  let A := rawCurrent ν t G
  let W := rawRegion ν t V
  have hV : IsOpen V := ho.inter (fixedDomain_open ν)
  have hG (i : I) : ContDiffOn ℝ ∞ (fun y=>G y i) V :=
    correctedFlux_cd hν hν1 ho hSmooth i
  have htG : ∀ y∈V,fluxDirectional (fixedLevel ν) (G y) y=0 := fun y hy=>
    correctedFlux_tangent hν hν1 hy.2 (hTan _ hy.1)
  have hW : IsOpen W := rawRegion_open hV
  have hA (i : I) : ContDiffOn ℝ ∞ (fun y=>A y i) W := rawCurrent_cd hG i
  have htP : ∀ y∈W,y 0*A y 0+y 1*A y 1+y 2*A y 2=0 :=
    fun _ hy=>rawCurrent_tangentP hν hν1 inter_subset_right htG hy
  have htQ : ∀ y∈W,y 3*A y 3+y 4*A y 4=0 := fun _ hy=>rawCurrent_tangentQ hy
  have hH : ∀ y∈auxGood,rho ν (rawPoint ν t (projAux ν y))=1 := by
    intro y hy
    have hl := projAux_levels hν hν1 hy
    have hy' : projAux ν y∈auxGood := ⟨by rw [hl.1]; exact radius_pos hν hν1,
      by rw [hl.2]; norm_num⟩
    exact rawPoint_horizon hν hν1 hy' hl.1 (projAux_width hν hν1 hy)
  have hproj : MapsTo (projAux ν) auxGood W := by
    intro y hy
    have hl := projAux_levels hν hν1 hy
    have hy' : projAux ν y∈auxGood := ⟨by rw [hl.1]; exact radius_pos hν hν1,
      by rw [hl.2]; norm_num⟩
    exact ⟨⟨hy',projAux_width hν hν1 hy⟩,hCover _ (hH y hy),
      horizon_fixedDomain hν hν1 (hH y hy)⟩
  let J := localizedCurrent hν hν1 A
  have hJ (i : I) : ContDiff ℝ ∞ (fun y=>J y i) := localized_cd hν hν1 hA hproj i
  have hJdiv : ∀ y,0≤fluxDivergence J y := by
    intro y
    by_cases hy : y∈auxGood
    · have hyH := hH y hy
      have hdivG := correctedFlux_divergence hν hν1 ho hSmooth (hCover _ hyH) hyH
      have hD0 := corrected_time_zero hν hν1 ho hSmooth hstat
        (show rawPoint ν t (projAux ν y)∈V from ⟨hCover _ hyH,horizon_fixedDomain hν hν1 hyH⟩)
      have he := rawCurrent_div hV hG (hproj hy) (projAux_levels hν hν1 hy).2 hD0
      rw [show fluxDivergence J y=_ from localized_div hν hν1 hW hA htP htQ hproj hy,he,hdivG]
      exact mul_nonneg (mul_nonneg (mul_nonneg (bumpP hν hν1).nonneg bumpQ.nonneg)
        (div_nonneg (radius_pos hν hν1).le hy.1.le))
        (mul_nonneg (projAux_width hν hν1 hy).le
          (div_nonneg (hNonneg _ hyH) (fixedFactor_pos hν hν1 _).le))
    · have hEq := localized_zero_near hν hν1 A hy
      unfold fluxDivergence
      apply Finset.sum_nonneg
      intro i _
      have he : (fun z=>J z i)=ᶠ[𝓝 y] fun _=>0 := by
        filter_upwards [hEq] with z hz
        exact congrFun hz i
      unfold D Coordinate.partialAlong
      rw [he.fderiv_eq]
      simp
  have hvan := compact_nonnegative_div_zero hJ (localized_compact hν hν1 A) hJdiv
  obtain ⟨y,hy,hp,hq,hx'⟩ := rawPoint_lift hν hν1 hx
  have he := localized_div hν hν1 hW hA htP htQ hproj hy
  have hP := projAux_eq hν hν1 hp hq
  have hbp : bumpP hν hν1 (radius ν)=1 :=
    (bumpP hν hν1).one_of_mem_closedBall (Metric.mem_closedBall_self (bumpP hν hν1).rIn_pos.le)
  have hbq : bumpQ 1=1 := bumpQ.one_of_mem_closedBall (Metric.mem_closedBall_self bumpQ.rIn_pos.le)
  have hvan' := hvan y
  change fluxDivergence J y=0 at hvan'
  rw [he,hP] at hvan'
  simp only [auxCut,hp,hq,hbp,hbq,one_mul,mul_one,div_self (radius_pos hν hν1).ne'] at hvan'
  have hd0 := corrected_time_zero hν hν1 ho hSmooth hstat
    (show rawPoint ν t y∈V from by rw [show rawPoint ν t y=x from hx']; exact
      ⟨hCover _ hx,horizon_fixedDomain hν hν1 hx⟩)
  have hyW : y∈W := hP ▸ hproj hy
  have hd := rawCurrent_div hV hG hyW hq hd0
  rw [hd,show rawPoint ν t y=x from hx',correctedFlux_divergence hν hν1 ho hSmooth (hCover _ hx) hx] at hvan'
  have hw : 0<meridW ν y := hyW.1.2
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hvan').resolve_left hw.ne')).resolve_right (fixedFactor_pos hν hν1 x).ne'

end TruthMines.Results.BlackRingRigidity
