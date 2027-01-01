/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import Mathlib.Tactic

/-! # Static divided density: the off-axis four-dimensional equation

Only local smoothness on the positive radial domain is used.
A smooth even function with the same germ at a strictly positive
point is an auxiliary device for applying the already proved radial
Laplacian formula. No regularity of the actual quotient at zero
normal distance is inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem positive_point_even_germ {V:Set OrbitPlane}(hV:IsOpen V)
    (hpositive:∀p∈V,0<p.1){g:OrbitPlane→ℝ}(hg:ContDiffOn ℝ ∞ g V)
    {p:OrbitPlane}(hp:p∈V):
    ∃w:OrbitPlane→ℝ,ContDiff ℝ ∞ w∧(∀x y,w (-x,y)=w (x,y))∧w=ᶠ[𝓝 p]g:=by
  obtain ⟨χ,hχ,_,hsub,hone⟩:=exists_compact_neighborhood_cutoff
    (isCompact_singleton (x:=p)) hV (singleton_subset_iff.mpr hp)
  let u:OrbitPlane→ℝ:=fun x=>χ x*g x
  have hu:ContDiff ℝ ∞ u:=by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx:x∈V
    · exact hχ.contDiffAt.mul (hg.contDiffAt (hV.mem_nhds hx))
    · have hnot:x∉tsupport χ:=fun h=>hx (hsub h)
      have hn:(tsupport χ)ᶜ∈𝓝 x:=isClosed_closure.isOpen_compl.mem_nhds hnot
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hn] with y hy
      change χ y*g y=0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  let mirror:OrbitPlane→OrbitPlane:=fun p=>(-p.1,p.2)
  let w:OrbitPlane→ℝ:=fun x=>u x+u (mirror x)
  have hm:ContDiff ℝ ∞ mirror:=contDiff_fst.neg.prodMk contDiff_snd
  refine ⟨w,hu.add (hu.comp hm),?_,?_⟩
  · intro x y
    change u (-x,y)+u (- -x,y)=u (x,y)+u (-x,y)
    rw [neg_neg,add_comm]
  · filter_upwards [hV.mem_nhds hp,hone p (mem_singleton p)] with x hx hχx
    have hn:mirror x∉V:=fun h=>by
      have H:=hpositive (mirror x) h
      change 0< -x.1 at H
      linarith [hpositive x hx]
    have hz:χ (mirror x)=0:=image_eq_zero_of_notMem_tsupport (fun h=>hn (hsub h))
    change χ x*g x+χ (mirror x)*g (mirror x)=g x
    rw [hχx,hz,one_mul,zero_mul,add_zero]

private theorem radial_local_first_germ {f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:f=ᶠ[𝓝 p]g)(i:Fin 2):orbD i f=ᶠ[𝓝 p]orbD i g:=
  h.eventuallyEq_nhds.mono fun _z hz=>corner_orbD_germ hz i

private theorem radial_local_laplacian_germ {f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:f=ᶠ[𝓝 p]g):
    conformalLaplacian 1 f p=conformalLaplacian 1 g p:=by
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 g) p+orbD 1 (orbD 1 g) p
  rw [corner_orbD_germ (radial_local_first_germ h 0) 0,
    corner_orbD_germ (radial_local_first_germ h 1) 1]

/-- The actual four-dimensional radial Laplacian at any point with
strictly positive radial distance. The auxiliary even extension is
used only to compute the native derivatives at this point. -/
theorem lift4_laplacian_off_axis {V:Set OrbitPlane}(hV:IsOpen V)
    (hpositive:∀p∈V,0<p.1){g:OrbitPlane→ℝ}(hg:ContDiffOn ℝ ∞ g V)
    {z:E₄}(hz:radialPoint4 z∈V):
    ContDiffAt ℝ ∞ (lift4 g) z∧Δ (lift4 g) z=
      conformalLaplacian 1 g (radialPoint4 z)+
        (2/(radialPoint4 z).1)*orbD 0 g (radialPoint4 z):=by
  let p:=radialPoint4 z
  have hp:0<p.1:=hpositive p hz
  obtain ⟨w,hw,he,hwg⟩:=positive_point_even_germ hV hpositive hg hz
  obtain ⟨a,ha,hae,hfac⟩:=even_normal_derivative_quotient hw he
  have hEg:lift4 w=ᶠ[𝓝 z]lift4 g:=
    hwg.comp_tendsto radialPoint4_continuous.continuousAt.tendsto
  have hsm:ContDiffAt ℝ ∞ (lift4 g) z:=
    (lift4_smooth hw he).contDiffAt.congr_of_eventuallyEq hEg.symm
  refine ⟨hsm,?_⟩
  have H:=lift4_laplacian hw he ha hae hfac z
  have hl:Δ (lift4 w) z=Δ (lift4 g) z:=
    (InnerProductSpace.laplacian_congr_nhds hEg).eq_of_nhds
  have h2:orbD 0 (orbD 0 w) p=a p+p.1*orbD 0 a p:=by
    rw [show orbD 0 w=fun q=>q.1*a q from funext hfac,orbD_mul contDiff_fst ha]
    have J:orbD 0 (Prod.fst:OrbitPlane→ℝ) p=1:=by
      change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 0)=_
      rw [ContinuousLinearMap.fderiv];rfl
    rw [J,one_mul]
  rw [←hl,←radial_local_laplacian_germ hwg,←corner_orbD_germ hwg 0]
  rw [H]
  change 3*a p+p.1*orbD 0 a p+orbD 1 (orbD 1 w) p=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 w) p+orbD 1 (orbD 1 w) p+
      (2/p.1)*orbD 0 w p
  rw [h2,hfac]
  field_simp [hp.ne']
  ring

/-- The positive-normal quotient of a smooth density solving the
true planar equation satisfies the actual divided equation (7.8).
In particular its four-dimensional lift solves the stated equation
at every off-axis point over this open domain. -/
theorem staticDensity_off_axis_radial_equation {V:Set OrbitPlane}(hV:IsOpen V)
    (hpositive:∀p∈V,0<p.1){f Q:OrbitPlane→ℝ}(hf:ContDiffOn ℝ ∞ f V)
    (hEq:∀p∈V,conformalLaplacian 1 f p= -Q p*f p):
    let g:=fun p:OrbitPlane=>f p/p.1
    ContDiffOn ℝ ∞ g V∧
    (∀p∈V,conformalLaplacian 1 g p+(2/p.1)*orbD 0 g p= -Q p*g p)∧
    ∀z:E₄,radialPoint4 z∈V→
      ContDiffAt ℝ ∞ (lift4 g) z∧Δ (lift4 g) z= -(lift4 Q z*lift4 g z):=by
  let g:=fun p:OrbitPlane=>f p/p.1
  have hg:ContDiffOn ℝ ∞ g V:=hf.div contDiff_fst.contDiffOn (fun p hp=>(hpositive p hp).ne')
  have hdiv:∀p∈V,conformalLaplacian 1 g p+(2/p.1)*orbD 0 g p= -Q p*g p:=by
    intro p hp
    have hp0:0<p.1:=hpositive p hp
    obtain ⟨w,hw,_,hwg⟩:=positive_point_even_germ hV hpositive hg hp
    have hfw:f=ᶠ[𝓝 p] fun q=>q.1*w q:=by
      filter_upwards [hV.mem_nhds hp,hwg] with q hq he
      rw [he]
      change f q=q.1*(f q/q.1)
      field_simp [(hpositive q hq).ne']
    have H:=hEq p hp
    rw [radial_local_laplacian_germ hfw,radial_density_mul_laplacian hw] at H
    have E:p.1*conformalLaplacian 1 w p+2*orbD 0 w p= -Q p*(p.1*w p):=by
      rw [←hfw.eq_of_nhds]
      change p.1*((1:ℝ)⁻¹^2*orbD 0 (orbD 0 w) p+orbD 1 (orbD 1 w) p)+2*orbD 0 w p=_
      simpa using H
    rw [←radial_local_laplacian_germ hwg,←corner_orbD_germ hwg 0,←hwg.eq_of_nhds]
    apply (mul_left_cancel₀ hp0.ne')
    have K:p.1*(2/p.1*orbD 0 w p)=2*orbD 0 w p:=by field_simp [hp0.ne']
    linear_combination E+K
  refine ⟨hg,hdiv,?_⟩
  intro z hz
  obtain ⟨hs,H⟩:=lift4_laplacian_off_axis hV hpositive hg hz
  exact ⟨hs,by rw [H,hdiv _ hz];change -Q (radialPoint4 z)*g (radialPoint4 z)= -(Q (radialPoint4 z)*g (radialPoint4 z));ring⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
