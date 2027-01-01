/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonMeasure
import Mathlib.Tactic

/-! A genuine smooth odd density at a reflected flat edge has the
unique smooth even first-order quotient. The divided equation is
the actual four-dimensional radial Laplacian equation, including
at the radial origin. This lemma is conditional only on the local
positive density and equation of the actual reflected profile. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem smooth_odd_density_division {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fo:∀x y,f (-x,y)= -f (x,y)):
    ∃a:OrbitPlane→ℝ,ContDiff ℝ ∞ a ∧ (∀x y,a (-x,y)=a (x,y)) ∧
      (∀p,f p=p.1*a p) ∧ ∀y,a (0,y)=orbD 0 f (0,y):=by
  let u:OrbitPlane→ℝ:=fun p=>f (p.2,p.1)
  have us:ContDiff ℝ ∞ u:=fs.comp (contDiff_snd.prodMk contDiff_fst)
  have hz:∀y,u (y,0)=0:=by
    intro y
    have H:=fo 0 y
    rw [neg_zero] at H
    change f (0,y)=0
    linarith
  obtain ⟨b,bs,bfac,_⟩:=SmoothAxisDivision.smooth_transverse_division us hz
  let a:OrbitPlane→ℝ:=fun p=>b (p.2,p.1)
  have as:ContDiff ℝ ∞ a:=bs.comp (contDiff_snd.prodMk contDiff_fst)
  have fac(p:OrbitPlane):f p=p.1*a p:=bfac (p.2,p.1)
  refine ⟨a,as,?_,fac,?_⟩
  · intro x y
    by_cases hx:x=0
    · simp [hx]
    · have H:=fo x y
      rw [fac (-x,y),fac (x,y)] at H
      have E:x*(a (-x,y)-a (x,y))=0:=by linear_combination -H
      exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hx)
  · intro y
    rw [show f=fun p=>p.1*a p from funext fac,orbD_mul contDiff_fst as]
    have H:orbD 0 (Prod.fst:OrbitPlane→ℝ) (0,y)=1:=by
      change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,y) (planarBasis 0)=_
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [H]
    simp

private theorem newtonFlatPoint_zero : newtonFlatPoint (0:E₄)=0:=by
  unfold newtonFlatPoint radialPoint4
  rw [map_zero,norm_zero]
  ext i
  fin_cases i <;> simp [microscopicEuclidean]

theorem newtonFlatPoint_norm_le (z:E₄):‖newtonFlatPoint z‖≤‖z‖:=by
  have H:=newtonFlatPoint_dist_le z 0
  rwa [newtonFlatPoint_zero,dist_zero_right,dist_zero_right] at H

/-- The local positive-half-disk density equation extends to the
genuine even four-dimensional lift of the divided density. -/
theorem oddDensity_radialLift4 {f V:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(fo:∀x y,f (-x,y)= -f (x,y))
    (Vs:ContDiff ℝ ∞ V)
    (hpos:∀p,0<p.1→microscopicEuclidean p∈ball 0 1→0<f p)
    (hedge:∀y,microscopicEuclidean (0,y)∈ball 0 1→0<orbD 0 f (0,y))
    (hEq:∀p,0<p.1→microscopicEuclidean p∈ball 0 1→
      conformalLaplacian 1 f p= -(V p*f p)):
    ∃a:OrbitPlane→ℝ,ContDiff ℝ ∞ a ∧ (∀x y,a (-x,y)=a (x,y)) ∧
      (∀p,f p=p.1*a p) ∧ (∀y,a (0,y)=orbD 0 f (0,y)) ∧
      ∀z∈ball (0:E₄) 1,0<lift4 a z∧Δ (lift4 a) z= -(lift4 V z*lift4 a z):=by
  obtain ⟨a,as,ae,fac,edge⟩:=smooth_odd_density_division fs fo
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient as ae
  let l:=fun p:OrbitPlane=>3*g p+p.1*orbD 0 g p+orbD 1 (orbD 1 a) p
  let r:=fun p:OrbitPlane=> -(V p*a p)
  have lc:Continuous l:=(continuous_const.mul gs.continuous |>.add
    (continuous_fst.mul (orbD_smooth gs 0).continuous)).add (orbD_smooth (orbD_smooth as 1) 1).continuous
  have rc:Continuous r:=(Vs.continuous.mul as.continuous).neg
  have hsecond(p:OrbitPlane):orbD 0 (orbD 0 a) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 a=fun p=>p.1*g p from funext hg,orbD_mul contDiff_fst gs]
    have H:orbD 0 (Prod.fst:OrbitPlane→ℝ) p=1:=by
      change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 0)=_
      rw [ContinuousLinearMap.fderiv]
      rfl
    rw [H,one_mul]
  have hpositive(p:OrbitPlane)(hx:0<p.1)(hp:microscopicEuclidean p∈ball 0 1):l p=r p:=by
    have E:=hEq p hx hp
    rw [show f=fun p=>p.1*a p from funext fac,radial_density_mul_laplacian as,hsecond,hg] at E
    have H:p.1*l p=p.1*r p:=by
      dsimp [l,r]
      linear_combination E
    exact mul_left_cancel₀ hx.ne' H
  refine ⟨a,as,ae,fac,edge,?_⟩
  intro z hz
  let p:=radialPoint4 z
  have hp:microscopicEuclidean p∈ball 0 1:=
    mem_ball_zero_iff.mpr ((newtonFlatPoint_norm_le z).trans_lt (mem_ball_zero_iff.mp hz))
  have hp0:0≤p.1:=norm_nonneg _
  have ha:0<a p:=by
    rcases eq_or_lt_of_le hp0 with h|h
    · have E:p=(0,p.2):=Prod.ext h.symm rfl
      rw [E,edge]
      exact hedge _ (E ▸ hp)
    · have H:=hpos p h hp
      rw [fac] at H
      exact pos_of_mul_pos_right H h.le
  refine ⟨ha,?_⟩
  rw [lift4_laplacian as ae gs ge hg]
  change l p=r p
  rcases eq_or_lt_of_le hp0 with hx|hx
  · have E:p=(0,p.2):=Prod.ext hx.symm rfl
    rw [E]
    have ht:Tendsto (fun x:ℝ=>(x,p.2)) (𝓝[>] 0) (𝓝 (0,p.2)):=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have he:∀ᶠ x:ℝ in 𝓝[>] 0,microscopicEuclidean (x,p.2)∈ball 0 1:=
      (microscopicEuclidean_smooth.continuous.continuousAt.tendsto.comp ht).eventually
        (isOpen_ball.mem_nhds (E ▸ hp))
    have H:∀ᶠ x:ℝ in 𝓝[>] 0,l (x,p.2)=r (x,p.2):=by
      filter_upwards [he,self_mem_nhdsWithin] with x hx h0
      exact hpositive (x,p.2) h0 hx
    exact tendsto_nhds_unique (lc.continuousAt.tendsto.comp ht)
      ((rc.continuousAt.tendsto.comp ht).congr' (H.mono fun _ e=>e.symm))
  · exact hpositive p hx hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
