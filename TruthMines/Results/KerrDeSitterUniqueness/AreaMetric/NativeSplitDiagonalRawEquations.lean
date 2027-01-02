/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSplitDiagonalFieldCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Literal interior split-cylinder equations

The actual scalar and substatic equations, supplied for the same
coordinate fields, imply the four raw equations of section 9. This
chapter retains the open chart and profile identifications. In
particular it does not choose a separation constant at another point,
extend any equation to the poles or infer an entire split geometry.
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
local notation "Ric" =>
  (fun (g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ)(p:OrbitPlane)(i j:OrbitSlot) =>
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) p i j)
local notation "Lratio" =>
  (fun (g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ)(U V:OrbitPlane→ℝ)(p:OrbitPlane) =>
    Tr g U p/U p+Dot g U V p/(U p*V p))
local notation "B0" =>
  (fun (V Y:OrbitPlane→ℝ)(p:OrbitPlane)=>D 0 Y p/(2*(V p)^2))
local notation "Bsq" =>
  (fun (g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ)(V Y:OrbitPlane→ℝ)(p:OrbitPlane) =>
    Dot g Y Y p/(4*(V p)^4))

private theorem split_flux_derivative {α f Y:ℝ→ℝ}
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (hY:ContDiffOn ℝ ∞ Y (Ioo (-1:ℝ) 1)){z:ℝ}(hz:z∈Ioo (-1:ℝ) 1)(F:0<f z):
    deriv (fun w=>α w^2*deriv Y w/f w) z =
      ((2*α z*deriv α z*deriv Y z+α z^2*deriv (deriv Y) z)*f z-
        α z^2*deriv Y z*deriv f z)/(f z)^2 := by
  have da:DifferentiableAt ℝ α z:=(hα.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have df:DifferentiableAt ℝ f z:=(hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have dY:DifferentiableAt ℝ (deriv Y) z:=
    ((hY.deriv_of_isOpen isOpen_Ioo (m:=1) (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have h:=(((da.hasDerivAt.pow 2).mul dY.hasDerivAt).div df.hasDerivAt F.ne').deriv
  convert h using 1
  simp only [Nat.cast_ofNat,show (2-1:ℕ)=1 by norm_num,pow_one,Pi.mul_apply,Pi.pow_apply]

private theorem split_area_derivative {α f:ℝ→ℝ}
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    deriv (fun w=>f w*deriv (fun t=>α t^2) w) z/2 =
      f z*α z*deriv (deriv α) z+deriv f z*α z*deriv α z+f z*(deriv α z)^2 := by
  have da:DifferentiableAt ℝ α z:=(hα.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have df:DifferentiableAt ℝ f z:=(hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have dα:DifferentiableAt ℝ (deriv α) z:=
    ((hα.deriv_of_isOpen isOpen_Ioo (m:=1) (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have e:(fun w=>f w*deriv (fun t=>α t^2) w)=ᶠ[𝓝 z] fun w=>f w*2*α w*deriv α w:=by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    have d:DifferentiableAt ℝ α w:=(hα.contDiffAt (isOpen_Ioo.mem_nhds hw)).differentiableAt (by simp)
    rw [deriv_fun_pow d]
    norm_num
    ring
  rw [e.deriv_eq]
  have H:=(((df.hasDerivAt.mul_const 2).mul da.hasDerivAt).mul dα.hasDerivAt).deriv
  change deriv (fun w=>f w*2*α w*deriv α w) z = _ at H
  rw [H]
  simp only [Pi.mul_apply]
  ring

/-- The exact four raw equations at an admitted point of a genuine
diagonal split chart. The native covariant equations are explicit
premises, with the physical twist equal to the negative of the
transverse profile used in the classifier. -/
theorem splitDiagonal_raw_equations {R₂ Λ:ℝ}{α f u Y:ℝ→ℝ}
    {g:OrbitPlane→Matrix OrbitSlot OrbitSlot ℝ}{O:Set OrbitPlane}
    (Oo:IsOpen O)(hO:O⊆Ioo (-1:ℝ) 1×ˢ (univ:Set ℝ))(hR:0<R₂)
    (hα:ContDiffOn ℝ ∞ α (Ioo (-1:ℝ) 1))(hf:ContDiffOn ℝ ∞ f (Ioo (-1:ℝ) 1))
    (hu:ContDiff ℝ ∞ u)(hY:ContDiffOn ℝ ∞ Y (Ioo (-1:ℝ) 1))
    (Apos:∀z∈Ioo (-1:ℝ) 1,0<α z)(Fpos:∀z∈Ioo (-1:ℝ) 1,0<f z)
    (Upos:∀x,0<u x)(hg:EqOn g (splitDiagonalMetric R₂ α f) O)
    {U V Yphys ρ P:OrbitPlane→ℝ}
    (hU:EqOn U (fun w=>α w.1*u w.2) O)
    (hV:EqOn V (fun w=>Real.sqrt (R₂*f w.1)) O)
    (eY:EqOn Yphys (fun w=>-Y w.1) O)
    (eρ:EqOn ρ (fun w=>α w.1*Real.sqrt (R₂*f w.1)*u w.2) O)
    (eP:EqOn P (fun w=>Real.log (Real.sqrt (R₂*f w.1))) O)
    {p:OrbitPlane}(hp:p∈O)
    (hbase00:Ric g p 0 0-Hess g V p 0 0/V p-Hess g U p 0 0/U p+
      Lratio g U V p*g p 0 0=2*B0 V Yphys p*B0 V Yphys p)
    (hang: -Tr g V p/V p-Dot g U V p/(U p*V p)+Lratio g U V p=
      4*Bsq g V Yphys p)
    (hlapse:Lratio g U V p=2*Bsq g V Yphys p-Λ)
    (htwi:Tr g Yphys p= -Dot g ρ Yphys p/ρ p+4*Dot g P Yphys p):
    deriv (fun w=>α w^2*deriv Y w/f w) p.1=0 ∧
    deriv (deriv α) p.1/α p.1=(deriv Y p.1)^2/(4*R₂^2*(f p.1)^2) ∧
    (f p.1*deriv (deriv α) p.1+deriv f p.1*deriv α p.1/2)/α p.1=
      -deriv (deriv f) p.1/4-Λ*R₂/2 ∧
    R₂*(deriv (deriv u) p.2/u p.2)=(deriv Y p.1)^2*(α p.1)^2/(2*R₂^2*f p.1)-
      Λ*R₂*(α p.1)^2-deriv (fun w=>f w*deriv (fun t=>α t^2) w) p.1/2 := by
  have z:p.1∈Ioo (-1:ℝ) 1:=(hO hp).1
  have A:=Apos _ z
  have F:=Fpos _ z
  have up:=Upos p.2
  obtain ⟨_,_,U00,_,_,_,V00,_,_,_,TU,TV,UV⟩:=
    splitDiagonal_lapse_radius_coefficients Oo hO hR hα hf hu Apos Fpos Upos hg hU hV hp
  obtain ⟨Y0,_,TY,RY,PY,B2⟩:=
    splitDiagonal_twist_coefficients Oo hO hR hα hf hu Apos Fpos hg hV hp hY eY eρ eP up
  have B2':Bsq g V Yphys p=(deriv Y p.1)^2/(4*R₂^3*f p.1):=B2
  have v2:(V p)^2=R₂*f p.1:=by rw [hV hp,Real.sq_sqrt (mul_pos hR F).le]
  have R00:Ric g p 0 0=splitDiagonalBaseCurvature R₂ α f p.1*g p 0 0:=
    splitDiagonal_ricci Oo hO hR hα hf Apos Fpos hg hp 0 0
  have l0:Lratio g U V p=2*((deriv Y p.1)^2/(4*R₂^3*f p.1))-Λ:=by
    rw [←B2]
    exact hlapse
  have ebase:2*f p.1*deriv (deriv α) p.1/α p.1+deriv f p.1*deriv α p.1/α p.1+
      deriv (deriv f) p.1/2+Λ*R₂=0:=by
    rw [R00,V00,U00,l0,hg hp] at hbase00
    simp [splitDiagonalBaseCurvature,splitDiagonalMetric] at hbase00
    change _=2*(D 0 Yphys p/(2*(V p)^2))*(D 0 Yphys p/(2*(V p)^2)) at hbase00
    rw [Y0,v2] at hbase00
    linear_combination (norm := (field_simp [hR.ne',A.ne',F.ne'];ring)) (-f p.1)*hbase00
  have eangular:deriv (deriv f) p.1/2+deriv f p.1*deriv α p.1/α p.1+Λ*R₂+
      (deriv Y p.1)^2/(2*R₂^2*f p.1)=0:=by
    rw [neg_div] at hang
    rw [TV,UV,l0,B2'] at hang
    linear_combination (norm := (field_simp [hR.ne',A.ne',F.ne'];ring)) (-R₂)*hang
  have eflux:f p.1*deriv (deriv Y) p.1+
      2*f p.1*deriv α p.1/α p.1*deriv Y p.1-deriv f p.1*deriv Y p.1=0:=by
    rw [neg_div] at htwi
    rw [TY,RY,PY] at htwi
    linear_combination (norm := (field_simp [hR.ne',A.ne',F.ne'];ring)) (-R₂)*htwi
  refine ⟨?_,?_,?_,?_⟩
  · rw [split_flux_derivative hα hf hY z F]
    linear_combination (norm := (field_simp [A.ne',F.ne'];ring)) ((α p.1)^2/(f p.1)^2)*eflux
  · linear_combination (norm := (field_simp [hR.ne',A.ne',F.ne'];ring)) (ebase-eangular)/(2*f p.1)
  · linear_combination (norm := (field_simp [A.ne'];ring)) ebase/2
  · change Tr g U p/U p+Dot g U V p/(U p*V p)=_ at l0
    rw [TU,UV] at l0
    rw [split_area_derivative hα hf z]
    linear_combination (norm := (field_simp [hR.ne',A.ne',F.ne',up.ne'];ring)) (R₂*(α p.1)^2)*l0

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
