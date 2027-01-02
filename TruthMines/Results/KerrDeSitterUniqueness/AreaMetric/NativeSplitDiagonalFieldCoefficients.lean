/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSplitDiagonalCurvature
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Coefficients of actual scalar fields on a diagonal split chart

The local notations below expand to the literal native coordinate
Hessian and inverse-metric traces. They do not introduce new tensor
definitions. The actual fields are identified on an open chart,
so the first and second derivatives are of their real germs.
-/

@[expose] public noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "D" => Coordinate.partialAlong planarBasis
local notation "Hess" =>
  (fun (g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ)(h:OrbitPlane→ℝ)(p:OrbitPlane)
    (i j:OrbitSlot) => D i (D j h) p -
      ∑ k:OrbitSlot,Coordinate.christoffel D g p k i j*D k h p)
local notation "Tr" =>
  (fun (g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ)(h:OrbitPlane→ℝ)(p:OrbitPlane) =>
    Matrix.trace ((g p)⁻¹*Matrix.of (fun i j=>Hess g h p i j)))
local notation "Dot" =>
  (fun (g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ)(h k:OrbitPlane→ℝ)(p:OrbitPlane) =>
    Matrix.trace ((g p)⁻¹*Matrix.of (fun i j=>D i h p*D j k p)))

section Diagonal

variable {R₂:ℝ}{α f:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))(hR:0<R₂)
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (Apos:∀z∈Ioo (-1:ℝ) 1,0<α z)(Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (hg:EqOn g (splitDiagonalMetric R₂ α f) O){p:OrbitPlane}(hp:p∈O)

include Oo hO hR hα hf Apos Fpos hg hp in
theorem splitDiagonal_hess_coefficients (h:OrbitPlane→ℝ):
    Hess g h p 0 0=D 0 (D 0 h) p+deriv f p.1/(2*f p.1)*D 0 h p ∧
    Hess g h p 0 1=D 0 (D 1 h) p-deriv α p.1/α p.1*D 1 h p ∧
    Hess g h p 1 0=D 1 (D 0 h) p-deriv α p.1/α p.1*D 1 h p ∧
    Hess g h p 1 1=D 1 (D 1 h) p+f p.1*α p.1*deriv α p.1/R₂*D 0 h p := by
  simp only [splitDiagonal_christoffel Oo hO hR hα hf Apos Fpos hg hp,
    Fin.sum_univ_two]
  constructor <;> simp [splitDiagonalSymbols] <;> ring

include Oo hO hR hα hf Apos Fpos hg hp in
theorem splitDiagonal_trace_coefficient (h:OrbitPlane→ℝ):
    Tr g h p=f p.1/R₂*D 0 (D 0 h) p+((α p.1)^2)⁻¹*D 1 (D 1 h) p+
      (deriv f p.1/(2*R₂)+f p.1*deriv α p.1/(R₂*α p.1))*D 0 h p := by
  have z:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have a:=Apos _ z
  have F:=Fpos _ z
  simp only [splitDiagonal_inverse hR Apos Fpos hO hg hp,Matrix.trace,Fin.sum_univ_two]
  simp
  simp [splitDiagonal_christoffel Oo hO hR hα hf Apos Fpos hg hp,splitDiagonalSymbols]
  field_simp [hR.ne',a.ne',F.ne']
  ring

omit Oo hα hf in
include hO hR Apos Fpos hg hp in
theorem splitDiagonal_dot_coefficient (h k:OrbitPlane→ℝ):
    Dot g h k p=f p.1/R₂*(D 0 h p*D 0 k p)+((α p.1)^2)⁻¹*(D 1 h p*D 1 k p) := by
  simp only [splitDiagonal_inverse hR Apos Fpos hO hg hp,Matrix.trace,Fin.sum_univ_two]
  simp

end Diagonal

/-- The actual first derivatives of a separated field on an open
neighborhood, with no assumptions outside the two profile domains. -/
theorem splitSeparated_first_jet {I J:Set ℝ}{O:Set OrbitPlane}
    (Io:IsOpen I)(Jo:IsOpen J)(Oo:IsOpen O)(hO:O⊆I×ˢ J)
    {A B:ℝ→ℝ}(hA:ContDiffOn ℝ ∞ A I)(hB:ContDiffOn ℝ ∞ B J)
    {h:OrbitPlane→ℝ}(he:EqOn h (fun w=>A w.1*B w.2) O){p:OrbitPlane}(hp:p∈O):
    D 0 h p=deriv A p.1*B p.2 ∧ D 1 h p=A p.1*deriv B p.2 := by
  have da:DifferentiableAt ℝ A p.1:=(hA.contDiffAt (Io.mem_nhds (hO hp).1)).differentiableAt (by simp)
  have db:DifferentiableAt ℝ B p.2:=(hB.contDiffAt (Jo.mem_nhds (hO hp).2)).differentiableAt (by simp)
  have A1:HasFDerivAt (fun w:OrbitPlane=>A w.1)
      ((fderiv ℝ A p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    da.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have B1:HasFDerivAt (fun w:OrbitPlane=>B w.2)
      ((fderiv ℝ B p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    db.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have E:h=ᶠ[𝓝 p] fun w=>A w.1*B w.2:=by
    filter_upwards [Oo.mem_nhds hp] with w hw
    exact he hw
  unfold Coordinate.partialAlong
  rw [E.fderiv_eq,fderiv_fun_mul A1.differentiableAt B1.differentiableAt,A1.fderiv,B1.fderiv]
  constructor
  · change _ = (fderiv ℝ A p.1) 1 * B p.2
    rw [show planarBasis (0:OrbitSlot)=(1,0) by rfl]
    simp
    ring
  · change _ = A p.1 * (fderiv ℝ B p.2) 1
    rw [show planarBasis (1:OrbitSlot)=(0,1) by rfl]
    simp

/-- The genuine second derivatives come from the first derivative
identities on the same open neighborhood. -/
theorem splitSeparated_jets {I J:Set ℝ}{O:Set OrbitPlane}
    (Io:IsOpen I)(Jo:IsOpen J)(Oo:IsOpen O)(hO:O⊆I×ˢ J)
    {A B:ℝ→ℝ}(hA:ContDiffOn ℝ ∞ A I)(hB:ContDiffOn ℝ ∞ B J)
    {h:OrbitPlane→ℝ}(he:EqOn h (fun w=>A w.1*B w.2) O){p:OrbitPlane}(hp:p∈O):
    D 0 h p=deriv A p.1*B p.2 ∧ D 1 h p=A p.1*deriv B p.2 ∧
    D 0 (D 0 h) p=deriv (deriv A) p.1*B p.2 ∧
    D 0 (D 1 h) p=deriv A p.1*deriv B p.2 ∧
    D 1 (D 0 h) p=deriv A p.1*deriv B p.2 ∧
    D 1 (D 1 h) p=A p.1*deriv (deriv B) p.2 := by
  have j:=splitSeparated_first_jet Io Jo Oo hO hA hB he hp
  have e0:EqOn (D 0 h) (fun w=>deriv A w.1*B w.2) O:=by
    intro w hw
    exact (splitSeparated_first_jet Io Jo Oo hO hA hB he hw).1
  have e1:EqOn (D 1 h) (fun w=>A w.1*deriv B w.2) O:=by
    intro w hw
    exact (splitSeparated_first_jet Io Jo Oo hO hA hB he hw).2
  have a':ContDiffOn ℝ ∞ (deriv A) I:=hA.deriv_of_isOpen Io (by simp)
  have b':ContDiffOn ℝ ∞ (deriv B) J:=hB.deriv_of_isOpen Jo (by simp)
  have j0:=splitSeparated_first_jet Io Jo Oo hO a' hB e0 hp
  have j1:=splitSeparated_first_jet Io Jo Oo hO hA b' e1 hp
  exact ⟨j.1,j.2,j0.1,j1.1,j0.2,j1.2⟩

private theorem splitSqrt_profile_smooth {R₂:ℝ}{f:ℝ→ℝ}
    (hR:0<R₂)(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z):
    ContDiffOn ℝ ∞ (fun z=>Real.sqrt (R₂*f z)) (Ioo (-1:ℝ) 1) := by
  exact (contDiffOn_const.mul hf).sqrt (fun z hz=>(mul_pos hR (Fpos z hz)).ne')

private theorem splitSqrt_profile_jets {R₂:ℝ}{f:ℝ→ℝ}
    (hR:0<R₂)(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z){z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    let v:=fun t=>Real.sqrt (R₂*f t)
    0<v z ∧ (v z)^2=R₂*f z ∧ deriv v z=v z*deriv f z/(2*f z) ∧
      deriv (deriv v) z=v z*(deriv (deriv f) z/(2*f z)-(deriv f z)^2/(4*(f z)^2)) := by
  dsimp only
  let v:=fun t=>Real.sqrt (R₂*f t)
  have vpos:∀t∈Ioo (-1:ℝ) 1,0<v t:=fun t ht=>Real.sqrt_pos.mpr (mul_pos hR (Fpos t ht))
  have vsq:∀t∈Ioo (-1:ℝ) 1,(v t)^2=R₂*f t:=fun t ht=>Real.sq_sqrt (mul_pos hR (Fpos t ht)).le
  have vsm:=splitSqrt_profile_smooth hR hf Fpos
  have H1(t:ℝ)(ht:t∈Ioo (-1:ℝ) 1):deriv v t=v t*deriv f t/(2*f t):=by
    have df:DifferentiableAt ℝ f t:=(hf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have d:=((df.hasDerivAt.const_mul R₂).sqrt (mul_pos hR (Fpos t ht)).ne').deriv
    change deriv v t=R₂*deriv f t/(2*v t) at d
    rw [d]
    field_simp [(vpos t ht).ne',(Fpos t ht).ne']
    rw [vsq t ht]
    ring
  have H2:deriv (deriv v) z= v z*(deriv (deriv f) z/(2*f z)-(deriv f z)^2/(4*(f z)^2)):=by
    have e:deriv v=ᶠ[𝓝 z] fun t=>v t*deriv f t/(2*f t):=by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      exact H1 t ht
    have dv:DifferentiableAt ℝ v z:=(vsm.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
    have df:DifferentiableAt ℝ f z:=(hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
    have df':DifferentiableAt ℝ (deriv f) z:=
      ((hf.deriv_of_isOpen isOpen_Ioo (m:=1) (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
    rw [e.deriv_eq]
    have d:=((dv.hasDerivAt.mul df'.hasDerivAt).div (df.hasDerivAt.const_mul 2) (by
      exact mul_ne_zero (by norm_num) (Fpos z hz).ne')).deriv
    change deriv (fun t=>v t*deriv f t/(2*f t)) z = _ at d
    rw [d,H1 z hz]
    simp only [Pi.mul_apply]
    field_simp [(Fpos z hz).ne']
    ring
  exact ⟨vpos z hz,vsq z hz,H1 z hz,H2⟩

section Fields

variable {R₂:ℝ}{α f u:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))(hR:0<R₂)
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (hu:ContDiff ℝ ∞ u)
    (Apos:∀z∈Ioo (-1:ℝ) 1,0<α z)(Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (Upos:∀x,0<u x)
    (hg:EqOn g (splitDiagonalMetric R₂ α f) O)
    {U V:OrbitPlane→ℝ}
    (hU:EqOn U (fun w=>α w.1*u w.2) O)
    (hV:EqOn V (fun w=>Real.sqrt (R₂*f w.1)) O)
    {p:OrbitPlane}(hp:p∈O)

include Oo hO hR hα hf hu Apos Fpos Upos hg hU hV hp in
/-- Actual lapse and azimuthal-radius contractions. The displayed
quotients use the positive profiles, and no equation is imposed. -/
theorem splitDiagonal_lapse_radius_coefficients:
    0<U p ∧ 0<V p ∧
    Hess g U p 0 0/U p=deriv (deriv α) p.1/α p.1+deriv f p.1*deriv α p.1/(2*f p.1*α p.1) ∧
    Hess g U p 0 1=0 ∧ Hess g U p 1 0=0 ∧
    Hess g U p 1 1/U p=deriv (deriv u) p.2/u p.2+f p.1*(deriv α p.1)^2/R₂ ∧
    Hess g V p 0 0/V p=deriv (deriv f) p.1/(2*f p.1) ∧
    Hess g V p 0 1=0 ∧ Hess g V p 1 0=0 ∧
    Hess g V p 1 1/V p=α p.1*deriv α p.1*deriv f p.1/(2*R₂) ∧
    Tr g U p/U p=deriv (deriv u) p.2/(u p.2*(α p.1)^2)+
      (f p.1*deriv (deriv α) p.1/α p.1+deriv f p.1*deriv α p.1/(2*α p.1)+
        f p.1*(deriv α p.1)^2/(α p.1)^2)/R₂ ∧
    Tr g V p/V p=deriv (deriv f) p.1/(2*R₂)+deriv f p.1*deriv α p.1/(2*R₂*α p.1) ∧
    Dot g U V p/(U p*V p)=deriv f p.1*deriv α p.1/(2*R₂*α p.1) := by
  let v:=fun z=>Real.sqrt (R₂*f z)
  have z:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have A:=Apos _ z
  have F:=Fpos _ z
  have uu:=Upos p.2
  have vsm:=splitSqrt_profile_smooth hR hf Fpos
  have ⟨vp,_,v1,v2⟩:=splitSqrt_profile_jets hR hf Fpos z
  change 0<v p.1 at vp
  change deriv v p.1=v p.1*deriv f p.1/(2*f p.1) at v1
  change deriv (deriv v) p.1=v p.1*(deriv (deriv f) p.1/(2*f p.1)-(deriv f p.1)^2/(4*(f p.1)^2)) at v2
  have eV:EqOn V (fun w=>v w.1*(fun _ : ℝ=>1) w.2) O:=by
    intro w hw
    simpa [v] using hV hw
  have JU:=splitSeparated_jets isOpen_Ioo isOpen_univ Oo hO hα hu.contDiffOn hU hp
  have JV:=splitSeparated_jets isOpen_Ioo isOpen_univ Oo hO vsm
    (contDiffOn_const (c:=(1:ℝ))) eV hp
  simp only [deriv_const,deriv_const',mul_one,mul_zero] at JV
  change D 0 V p=deriv v p.1 ∧ D 1 V p=0 ∧
    D 0 (D 0 V) p=deriv (deriv v) p.1 ∧ D 0 (D 1 V) p=0 ∧
    D 1 (D 0 V) p=0 ∧ D 1 (D 1 V) p=0 at JV
  have HU:=splitDiagonal_hess_coefficients Oo hO hR hα hf Apos Fpos hg hp U
  have HV:=splitDiagonal_hess_coefficients Oo hO hR hα hf Apos Fpos hg hp V
  have TU:=splitDiagonal_trace_coefficient Oo hO hR hα hf Apos Fpos hg hp U
  have TV:=splitDiagonal_trace_coefficient Oo hO hR hα hf Apos Fpos hg hp V
  have DU:=splitDiagonal_dot_coefficient hO hR Apos Fpos hg hp U V
  have uval:U p=α p.1*u p.2:=hU hp
  have vval:V p=v p.1:=hV hp
  refine ⟨by rw [uval]; positivity,by rw [vval]; exact vp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [HU.1,uval,JU.1,JU.2.2.1]
    field_simp [A.ne',F.ne',uu.ne']
  · rw [HU.2.1,JU.2.2.2.1,JU.2.1]
    field_simp [A.ne']
    ring
  · rw [HU.2.2.1,JU.2.2.2.2.1,JU.2.1]
    field_simp [A.ne']
    ring
  · rw [HU.2.2.2,uval,JU.2.2.2.2.2,JU.1]
    field_simp [A.ne',uu.ne',hR.ne']
  · rw [HV.1,vval,JV.1,JV.2.2.1,v1,v2]
    field_simp [vp.ne',F.ne'];ring
  · rw [HV.2.1,JV.2.2.2.1,JV.2.1]
    ring
  · rw [HV.2.2.1,JV.2.2.2.2.1,JV.2.1]
    ring
  · rw [HV.2.2.2,vval,JV.2.2.2.2.2,JV.1,v1]
    field_simp [vp.ne',F.ne',hR.ne'];ring
  · rw [TU,uval,JU.2.2.1,JU.2.2.2.2.2,JU.1]
    field_simp [A.ne',uu.ne',hR.ne']
    ring
  · rw [TV,vval,JV.2.2.1,JV.2.2.2.2.2,JV.1,v1,v2]
    field_simp [vp.ne',F.ne',A.ne',hR.ne'];ring
  · rw [DU,uval,vval,JU.1,JU.2.1,JV.1,JV.2.1,v1]
    field_simp [vp.ne',A.ne',uu.ne',F.ne',hR.ne'];ring

omit hU Upos in
include Oo hO hR hα hf hu Apos Fpos hg hV hp in
/-- The signed physical twist field and the actual density and log
radius. All identities retain the indicated chart germs. -/
theorem splitDiagonal_twist_coefficients {Y:ℝ→ℝ}{Yphys ρ P:OrbitPlane→ℝ}
    (hY:ContDiffOn ℝ ∞ Y (Ioo (-1:ℝ) 1))
    (eY:EqOn Yphys (fun w=>-Y w.1) O)
    (eρ:EqOn ρ (fun w=>α w.1*Real.sqrt (R₂*f w.1)*u w.2) O)
    (eP:EqOn P (fun w=>Real.log (Real.sqrt (R₂*f w.1))) O)
    (up:0<u p.2):
    D 0 Yphys p= -deriv Y p.1 ∧ D 1 Yphys p=0 ∧
    Tr g Yphys p= -(f p.1/R₂)*deriv (deriv Y) p.1-
      (deriv f p.1/(2*R₂)+f p.1*deriv α p.1/(R₂*α p.1))*deriv Y p.1 ∧
    Dot g ρ Yphys p/ρ p= -(f p.1/R₂)*deriv Y p.1*
      (deriv α p.1/α p.1+deriv f p.1/(2*f p.1)) ∧
    Dot g P Yphys p= -(deriv f p.1*deriv Y p.1)/(2*R₂) ∧
    Dot g Yphys Yphys p/(4*(V p)^4)=(deriv Y p.1)^2/(4*R₂^3*f p.1) := by
  let v:=fun z=>Real.sqrt (R₂*f z)
  have z:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have a:=Apos _ z
  have F:=Fpos _ z
  have vsm:=splitSqrt_profile_smooth hR hf Fpos
  have ⟨vp,vsq,v1,_⟩:=splitSqrt_profile_jets hR hf Fpos z
  change 0<v p.1 at vp
  change (v p.1)^2=R₂*f p.1 at vsq
  change deriv v p.1=v p.1*deriv f p.1/(2*f p.1) at v1
  have yE:EqOn Yphys (fun w=>(-Y) w.1*(fun _ :ℝ=>1) w.2) O:=by
    intro w hw
    simpa using eY hw
  have yj:=splitSeparated_jets isOpen_Ioo isOpen_univ Oo hO hY.neg
    (contDiffOn_const (c:=(1:ℝ))) yE hp
  simp only [deriv_const,deriv_const',mul_one,mul_zero] at yj
  change D 0 Yphys p=deriv (-Y) p.1 ∧ D 1 Yphys p=0 ∧
    D 0 (D 0 Yphys) p=deriv (deriv (-Y)) p.1 ∧ D 0 (D 1 Yphys) p=0 ∧
    D 1 (D 0 Yphys) p=0 ∧ D 1 (D 1 Yphys) p=0 at yj
  simp only [deriv.neg'] at yj
  have Y2:deriv (fun t=>-deriv Y t) p.1= -deriv (deriv Y) p.1:=deriv.neg
  rw [Y2] at yj
  have rE:EqOn ρ (fun w=>(α*v) w.1*u w.2) O:=eρ
  have rj:=splitSeparated_first_jet isOpen_Ioo isOpen_univ Oo hO (hα.mul vsm) hu.contDiffOn rE hp
  have dv:DifferentiableAt ℝ v p.1:=(vsm.contDiffAt (isOpen_Ioo.mem_nhds z)).differentiableAt (by simp)
  have da:DifferentiableAt ℝ α p.1:=(hα.contDiffAt (isOpen_Ioo.mem_nhds z)).differentiableAt (by simp)
  change D 0 ρ p=deriv (α*v) p.1*u p.2 ∧ D 1 ρ p=(α*v) p.1*deriv u p.2 at rj
  rw [deriv_mul da dv] at rj
  simp only [Pi.mul_apply] at rj
  have Plsm:ContDiffOn ℝ ∞ (fun z=>Real.log (v z)) (Ioo (-1:ℝ) 1):=
    vsm.log (fun t ht=>(Real.sqrt_pos.mpr (mul_pos hR (Fpos t ht))).ne')
  have pE:EqOn P (fun w=>Real.log (v w.1)*(fun _ :ℝ=>1) w.2) O:=by
    intro w hw
    simpa [v] using eP hw
  have pj:=splitSeparated_first_jet isOpen_Ioo isOpen_univ Oo hO Plsm
    (contDiffOn_const (c:=(1:ℝ))) pE hp
  have dlog:deriv (fun t=>Real.log (v t)) p.1=deriv v p.1/v p.1:=
    (dv.hasDerivAt.log vp.ne').deriv
  simp only [deriv_const,mul_one,mul_zero,dlog] at pj
  have TY:=splitDiagonal_trace_coefficient Oo hO hR hα hf Apos Fpos hg hp Yphys
  have DR:=splitDiagonal_dot_coefficient hO hR Apos Fpos hg hp ρ Yphys
  have DP:=splitDiagonal_dot_coefficient hO hR Apos Fpos hg hp P Yphys
  have DY:=splitDiagonal_dot_coefficient hO hR Apos Fpos hg hp Yphys Yphys
  have rvalue:ρ p=α p.1*v p.1*u p.2:=eρ hp
  have vval:V p=v p.1:=hV hp
  refine ⟨yj.1,yj.2.1,?_,?_,?_,?_⟩
  · rw [TY,yj.2.2.1,yj.2.2.2.2.2,yj.1]
    ring
  · rw [DR,rvalue,rj.1,rj.2,yj.1,yj.2.1,v1]
    field_simp [a.ne',vp.ne',up.ne',F.ne',hR.ne'];ring
  · rw [DP,pj.1,pj.2,yj.1,yj.2.1,v1]
    field_simp [vp.ne',F.ne',hR.ne'];ring
  · rw [DY,yj.1,yj.2.1,vval,show (v p.1)^4=(R₂*f p.1)^2 by rw [←vsq];ring]
    field_simp [F.ne',hR.ne'];ring

end Fields
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
