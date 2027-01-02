/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingFixedToroidalLevel
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Convert a current tangent to the true ring defining function into
one tangent to the fixed meridional sphere, preserving its divergence
on the horizon up to the explicit positive defining-function factor. -/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.Toroidal

def fluxWidth (x : E) : ℝ := Real.sqrt (u2 x)

def fluxDirectional (f : E → ℝ) (V : E) (x : E) : ℝ :=
  ∑ i : I, D i f x * V i

def fluxDivergence (V : E → E) (x : E) : ℝ :=
  ∑ i : I, D i (fun y => V y i) x

def fixedRadial (ν : ℝ) (x : E) : E :=
  ![0, x 1/fixedLevel ν x, x 2/fixedLevel ν x,
    (fluxWidth x-center ν)*x 3/fluxWidth x/fixedLevel ν x,
    (fluxWidth x-center ν)*x 4/fluxWidth x/fixedLevel ν x]

def correctedFlux (ν : ℝ) (F : E → E) (x : E) : E :=
  fun i => F x i/fixedFactor ν x +
    (fixedLevel ν x-1)*(fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2)*
      fixedRadial ν x i

theorem fluxWidth_pos {ν : ℝ} {x : E} (hx : x ∈ fixedDomain ν) : 0<fluxWidth x :=
  Real.sqrt_pos_of_pos hx.2.1

theorem fluxWidth_sq (x : E) : (fluxWidth x)^2=u2 x :=
  Real.sq_sqrt (u2_nonneg x)

theorem fluxLevel_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x ∈ fixedDomain ν) : 0<fixedLevel ν x :=
  div_pos (norm_pos_iff.mpr hx.2.2) (radius_pos hν hν1)

theorem fluxWidth_cd (ν : ℝ) : ContDiffOn ℝ ∞ fluxWidth (fixedDomain ν) :=
  (by unfold u2; fun_prop : ContDiffOn ℝ ∞ u2 (fixedDomain ν)).sqrt (fun _ hx=>hx.2.1.ne')

theorem fixedRadial_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (i : I) :
    ContDiffOn ℝ ∞ (fun x => fixedRadial ν x i) (fixedDomain ν) := by
  have hs := fixedLevel_cd hν hν1
  have hw := fluxWidth_cd ν
  have hsn : ∀ x ∈ fixedDomain ν, fixedLevel ν x≠0 := fun _ hx=>(fluxLevel_pos hν hν1 hx).ne'
  have hwn : ∀ x ∈ fixedDomain ν, fluxWidth x≠0 := fun _ hx=>(fluxWidth_pos hx).ne'
  fin_cases i
  · exact contDiffOn_const
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun x:E=>x 1) _).div hs hsn
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun x:E=>x 2) _).div hs hsn
  · exact ((((hw.sub contDiffOn_const).mul (by fun_prop :
        ContDiffOn ℝ ∞ (fun x:E=>x 3) _)).div hw hwn).div hs hsn)
  · exact ((((hw.sub contDiffOn_const).mul (by fun_prop :
        ContDiffOn ℝ ∞ (fun x:E=>x 4) _)).div hw hwn).div hs hsn)

theorem fluxD_coord (x : E) (i j : I) : D i (fun y:E=>y j) x=e i j := by
  change fderiv ℝ (fun y:E=>y j) x (e i)=_
  rw [show (fun y:E=>y j)=(ContinuousLinearMap.proj j : E →L[ℝ] ℝ) from rfl,
    ContinuousLinearMap.fderiv]
  rfl

theorem fluxDiff_div {f g : E→ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hn : g x≠0) :
    DifferentiableAt ℝ (fun y=>f y/g y) x := by
  have hI := (hasDerivAt_inv hn).comp_hasFDerivAt x hg.hasFDerivAt
  change DifferentiableAt ℝ (fun y=>f y/ g y) x
  simpa only [div_eq_mul_inv,Function.comp_apply] using hf.fun_mul hI.differentiableAt

theorem fluxD_div {f g : E→ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hn : g x≠0) (i : I) :
    D i (fun y=>f y/g y) x=D i f x/g x-f x*D i g x/(g x)^2 := by
  have hI := (hasDerivAt_inv hn).comp_hasFDerivAt x hg.hasFDerivAt
  simp only [div_eq_mul_inv]
  change D i (fun y=>f y*(((fun z:ℝ=>z⁻¹) ∘ g) y)) x=_
  unfold D
  rw [Coordinate.partialAlong_mul e hf hI.differentiableAt]
  unfold Coordinate.partialAlong
  rw [hI.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,Function.comp_apply]
  ring

theorem fluxD_width {ν : ℝ} {x : E} (hx : x ∈ fixedDomain ν) (i : I) :
    D i fluxWidth x=(x 3*e i 3+x 4*e i 4)/fluxWidth x := by
  have hwd := ((fluxWidth_cd ν).contDiffAt ((fixedDomain_open ν).mem_nhds hx)).differentiableAt (by simp)
  have he : (fun y=>fluxWidth y*fluxWidth y)=u2 := funext fun y=>by simpa [pow_two] using fluxWidth_sq y
  have h := congrArg (fun f=>D i f x) he
  change Coordinate.partialAlong e i (fun y=>fluxWidth y*fluxWidth y) x=D i u2 x at h
  rw [Coordinate.partialAlong_mul e hwd hwd,D_u2] at h
  change D i fluxWidth x*fluxWidth x+fluxWidth x*D i fluxWidth x=_ at h
  apply (eq_div_iff (fluxWidth_pos hx).ne').mpr
  linear_combination h/2

theorem fluxD_level {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x ∈ fixedDomain ν) (i : I) :
    D i (fixedLevel ν) x =
      (x 1*e i 1+x 2*e i 2+(fluxWidth x-center ν)*
        ((x 3*e i 3+x 4*e i 4)/fluxWidth x))/((radius ν)^2*fixedLevel ν x) := by
  have hsd := ((fixedLevel_cd hν hν1).contDiffAt ((fixedDomain_open ν).mem_nhds hx)).differentiableAt (by simp)
  have hwd := ((fluxWidth_cd ν).contDiffAt ((fixedDomain_open ν).mem_nhds hx)).differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ u1 x := by unfold u1; fun_prop
  have hq : DifferentiableAt ℝ (fun y=>fluxWidth y-center ν) x := hwd.sub_const _
  have he : (fun y=>(radius ν)^2*(fixedLevel ν y*fixedLevel ν y)) =
      (fun y=>u1 y+(fluxWidth y-center ν)*(fluxWidth y-center ν)) := by
    funext y
    simpa [pow_two,fluxWidth] using fixedLevel_square hν hν1 y
  have h := congrArg (fun f=>Coordinate.partialAlong e i f x) he
  have hss : DifferentiableAt ℝ (fun y=>fixedLevel ν y*fixedLevel ν y) x := hsd.mul hsd
  have hqq : DifferentiableAt ℝ (fun y=>(fluxWidth y-center ν)*(fluxWidth y-center ν)) x := hq.mul hq
  rw [Coordinate.partialAlong_mul e (differentiableAt_const ((radius ν)^2)) hss,
    Coordinate.partialAlong_const,zero_mul,zero_add,Coordinate.partialAlong_mul e hsd hsd,
    Coordinate.partialAlong_add e h1 hqq,Coordinate.partialAlong_mul e hq hq,
    Coordinate.partialAlong_sub e hwd (differentiableAt_const _),Coordinate.partialAlong_const,
    sub_zero] at h
  change (radius ν)^2*(D i (fixedLevel ν) x*fixedLevel ν x+
    fixedLevel ν x*D i (fixedLevel ν) x)=D i u1 x+
    (D i fluxWidth x*(fluxWidth x-center ν)+(fluxWidth x-center ν)*D i fluxWidth x) at h
  rw [D_u1,fluxD_width hx] at h
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (radius_pos hν hν1).ne')
    (fluxLevel_pos hν hν1 hx).ne')).mpr
  linear_combination h/2

theorem fluxDirectional_level {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x ∈ fixedDomain ν) (V : E) :
    fluxDirectional (fixedLevel ν) V x =
      (x 1*V 1+x 2*V 2+(fluxWidth x-center ν)*((x 3*V 3+x 4*V 4)/fluxWidth x))/
        ((radius ν)^2*fixedLevel ν x) := by
  unfold fluxDirectional
  simp only [fluxD_level hν hν1 hx,Fin.sum_univ_five]
  simp [e]
  ring

theorem fluxDirectional_radial {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x ∈ fixedDomain ν) :
    fluxDirectional (fixedLevel ν) (fixedRadial ν x) x=1 := by
  rw [fluxDirectional_level hν hν1 hx]
  have hw := fluxWidth_sq x
  have hs := fixedLevel_square hν hν1 x
  change (radius ν)^2*(fixedLevel ν x)^2=u1 x+(fluxWidth x-center ν)^2 at hs
  change (x 1*(x 1/fixedLevel ν x)+x 2*(x 2/fixedLevel ν x)+
    (fluxWidth x-center ν)*((x 3*((fluxWidth x-center ν)*x 3/fluxWidth x/fixedLevel ν x)+
      x 4*((fluxWidth x-center ν)*x 4/fluxWidth x/fixedLevel ν x))/fluxWidth x))/
      ((radius ν)^2*fixedLevel ν x)=1
  field_simp [(fluxWidth_pos hx).ne',(fluxLevel_pos hν hν1 hx).ne',(radius_pos hν hν1).ne']
  unfold u1 at hs
  unfold u2 at hw
  linear_combination -(fluxWidth x)^2*hs-(fluxWidth x-center ν)^2*hw

theorem fluxDirectional_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {F : E → E}
    {U : Set E} (_ho : IsOpen U) (hF : ∀ i,ContDiffOn ℝ ∞ (fun x=>F x i) U) :
    ContDiffOn ℝ ∞ (fun x=>fluxDirectional (fixedFactor ν) (F x) x) (U∩fixedDomain ν) := by
  unfold fluxDirectional D Coordinate.partialAlong
  exact ContDiffOn.sum fun i _ =>
    ((((fixedFactor_cd hν hν1).fderiv_of_isOpen (fixedDomain_open ν) (by simp)).clm_apply
      contDiffOn_const).mono inter_subset_right).mul ((hF i).mono inter_subset_left)

theorem correctedFlux_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {F : E → E}
    {U : Set E} (ho : IsOpen U) (hF : ∀ i,ContDiffOn ℝ ∞ (fun x=>F x i) U) (i : I) :
    ContDiffOn ℝ ∞ (fun x=>correctedFlux ν F x i) (U∩fixedDomain ν) := by
  have hc := (fixedFactor_cd hν hν1).mono (inter_subset_right : U∩fixedDomain ν ⊆ _)
  have hs := (fixedLevel_cd hν hν1).mono (inter_subset_right : U∩fixedDomain ν ⊆ _)
  have hcn : ∀ x∈U∩fixedDomain ν,fixedFactor ν x≠0 := fun x _=>(fixedFactor_pos hν hν1 x).ne'
  unfold correctedFlux
  exact (((hF i).mono inter_subset_left).div hc hcn).add
    (((hs.sub contDiffOn_const).mul ((fluxDirectional_cd hν hν1 ho hF).div (hc.pow 2)
      (fun x hx=>pow_ne_zero _ (hcn x hx)))).mul ((fixedRadial_cd hν hν1 i).mono inter_subset_right))

theorem correctedFlux_tangent {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {F : E → E}
    {x : E} (hx : x ∈ fixedDomain ν)
    (htan : fluxDirectional (rho ν) (F x) x=0) :
    fluxDirectional (fixedLevel ν) (correctedFlux ν F x) x=0 := by
  have hsd := ((fixedLevel_cd hν hν1).contDiffAt ((fixedDomain_open ν).mem_nhds hx)).differentiableAt (by simp)
  have hqd := ((fixedFactor_cd hν hν1).contDiffAt ((fixedDomain_open ν).mem_nhds hx)).differentiableAt (by simp)
  have he (i : I) := congrArg (fun f=>Coordinate.partialAlong e i f x)
    (funext (rho_sub_one_eq_fixed hν hν1))
  have hr (i : I) : D i (rho ν) x=
      D i (fixedLevel ν) x*fixedFactor ν x+(fixedLevel ν x-1)*D i (fixedFactor ν) x := by
    have hi := he i
    have hρ := ((contDiffOn_rho hν).contDiffAt (ringRegular_open.mem_nhds hx.1)).differentiableAt (by simp)
    rw [Coordinate.partialAlong_sub e hρ (differentiableAt_const _),Coordinate.partialAlong_const,sub_zero,
      Coordinate.partialAlong_mul e (hsd.sub_const _) hqd,
      Coordinate.partialAlong_sub e hsd (differentiableAt_const _),Coordinate.partialAlong_const,sub_zero] at hi
    exact hi
  have ht : fixedFactor ν x*fluxDirectional (fixedLevel ν) (F x) x+
      (fixedLevel ν x-1)*fluxDirectional (fixedFactor ν) (F x) x=0 := by
    unfold fluxDirectional at htan ⊢
    simp only [hr,add_mul,Finset.sum_add_distrib,Finset.mul_sum] at *
    calc
      _ = (∑ i : I,D i (fixedLevel ν) x*fixedFactor ν x*F x i)+
          (∑ i : I,(fixedLevel ν x-1)*D i (fixedFactor ν) x*F x i) := by
        congr 1 <;> exact Finset.sum_congr rfl fun i _=>by ring
      _ = 0 := htan
  have hR := fluxDirectional_radial hν hν1 hx
  unfold fluxDirectional at hR ⊢
  simp only [correctedFlux,mul_add,Finset.sum_add_distrib]
  have hsplit :
      (∑ i : I,D i (fixedLevel ν) x*(F x i/fixedFactor ν x)) =
        fluxDirectional (fixedLevel ν) (F x) x/fixedFactor ν x := by
    rw [fluxDirectional,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _=>by ring
  rw [hsplit]
  have hsplit' :
      (∑ i : I,D i (fixedLevel ν) x*((fixedLevel ν x-1)*
        (fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2)*fixedRadial ν x i)) =
        (fixedLevel ν x-1)*(fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2) := by
    calc
      _ = ((fixedLevel ν x-1)*(fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2))*
          (∑ i : I,D i (fixedLevel ν) x*fixedRadial ν x i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _=>by ring
      _ = _ := by rw [hR,mul_one]
  rw [hsplit']
  field_simp [(fixedFactor_pos hν hν1 x).ne']
  linear_combination ht

theorem correctedFlux_divergence {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {F : E → E}
    {U : Set E} (ho : IsOpen U) (hF : ∀ i,ContDiffOn ℝ ∞ (fun x=>F x i) U)
    {x : E} (hxU : x∈U) (hx : rho ν x=1) :
    fluxDivergence (correctedFlux ν F) x=fluxDivergence F x/fixedFactor ν x := by
  have hd := horizon_fixedDomain hν hν1 hx
  have hs := (fixedLevel_eq_one_iff hν hν1 x).mpr hx
  have hsd := ((fixedLevel_cd hν hν1).contDiffAt ((fixedDomain_open ν).mem_nhds hd)).differentiableAt (by simp)
  have hqd := ((fixedFactor_cd hν hν1).contDiffAt ((fixedDomain_open ν).mem_nhds hd)).differentiableAt (by simp)
  have hfd (i) := ((hF i).contDiffAt (ho.mem_nhds hxU)).differentiableAt (by simp)
  have hdA : DifferentiableAt ℝ (fun y=>fluxDirectional (fixedFactor ν) (F y) y) x :=
    ((fluxDirectional_cd hν hν1 ho hF).contDiffAt ((ho.inter (fixedDomain_open ν)).mem_nhds
      ⟨hxU,hd⟩)).differentiableAt (by simp)
  have hqd2 : DifferentiableAt ℝ (fun y=>fixedFactor ν y ^ 2) x := hqd.pow 2
  have hAd : DifferentiableAt ℝ (fun y=>fluxDirectional (fixedFactor ν) (F y) y/(fixedFactor ν y)^2) x :=
    fluxDiff_div hdA hqd2 (pow_ne_zero _ (fixedFactor_pos hν hν1 x).ne')
  have hRd (i) := ((fixedRadial_cd hν hν1 i).contDiffAt ((fixedDomain_open ν).mem_nhds hd)).differentiableAt (by simp)
  have hslot (i : I) : D i (fun y=>correctedFlux ν F y i) x =
      D i (fun y=>F y i) x/fixedFactor ν x-F x i*D i (fixedFactor ν) x/(fixedFactor ν x)^2+
      D i (fixedLevel ν) x*(fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2)*fixedRadial ν x i := by
    have hs1 : DifferentiableAt ℝ (fun y=>fixedLevel ν y-1) x := hsd.sub_const 1
    have hsA : DifferentiableAt ℝ (fun y=>(fixedLevel ν y-1)*
        (fluxDirectional (fixedFactor ν) (F y) y/(fixedFactor ν y)^2)) x := hs1.fun_mul hAd
    have hsR : DifferentiableAt ℝ (fun y=>(fixedLevel ν y-1)*
        (fluxDirectional (fixedFactor ν) (F y) y/(fixedFactor ν y)^2)*fixedRadial ν y i) x :=
      hsA.fun_mul (hRd i)
    unfold correctedFlux D
    rw [Coordinate.partialAlong_add e (fluxDiff_div (hfd i) hqd (fixedFactor_pos hν hν1 x).ne') hsR,
      Coordinate.partialAlong_mul e hsA (hRd i),
      Coordinate.partialAlong_mul e hs1 hAd,
      Coordinate.partialAlong_sub e hsd (differentiableAt_const _),Coordinate.partialAlong_const,sub_zero,
      hs,sub_self]
    simp only [zero_mul,add_zero]
    change D i (fun y=>F y i/fixedFactor ν y) x+_ = _
    rw [fluxD_div (hfd i) hqd (fixedFactor_pos hν hν1 x).ne']
    rfl
  unfold fluxDivergence
  simp only [hslot,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
  have hqsum : (∑ i : I,F x i*D i (fixedFactor ν) x) =
      fluxDirectional (fixedFactor ν) (F x) x := by
    unfold fluxDirectional
    exact Finset.sum_congr rfl fun i _=>mul_comm _ _
  rw [hqsum]
  have hR := fluxDirectional_radial hν hν1 hd
  have hss : (∑ i : I,D i (fixedLevel ν) x*
      (fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2)*fixedRadial ν x i) =
      fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2 := by
    calc
      _ = (fluxDirectional (fixedFactor ν) (F x) x/(fixedFactor ν x)^2)*
        fluxDirectional (fixedLevel ν) (fixedRadial ν x) x := by
          unfold fluxDirectional
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _=>by ring
      _ = _ := by rw [hR,mul_one]
  rw [hss,sub_add_cancel]

end TruthMines.Results.BlackRingRigidity.Toroidal
