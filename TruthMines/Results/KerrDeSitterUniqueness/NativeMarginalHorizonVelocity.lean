/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonGraph
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.Tactic

/-! # The actual physical velocity of the characteristic meridians

The characteristics of the regular graph equation have precisely
the tangential label velocity which removes the tangential part
of the graph motion. In the original conformal chart the scaled
physical time derivative is U times the physical unit normal. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem graphCharPPartial_hasDerivAt {H:GraphCharState→ℝ}(h:ContDiff ℝ ∞ H)(t y v p:ℝ):
    HasDerivAt (fun r=>H (t,y,v,r)) (graphCharPPartial H (t,y,v,p)) p:=by
  have D:HasDerivAt (fun r:ℝ=>(t,y,v,r)) ((0,0,0,1):GraphCharState) p:=
    (hasDerivAt_const p t).prodMk ((hasDerivAt_const p y).prodMk
      ((hasDerivAt_const p v).prodMk (hasDerivAt_id p)))
  exact (h.differentiable (by simp) (t,y,v,p)).hasFDerivAt.comp_hasDerivAt p D

theorem marginalHamiltonian_slope_speed (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)
    {C:OrbitPlane→ℝ}(Cs:ContDiff ℝ ∞ C)
    (Ce:∀y r,marginalLapseFactor S x (y,r)=marginalKappa S x+r^2*C (y,r))
    {t:ℝ}(ht:t≠0)(y v p:ℝ):
    marginalKappa S x*t*graphCharPPartial (marginalHamiltonian S x C) (t,y,v,p)=
      S.U (marginalGraphPoint S x y (t*v))*Real.exp (-S.a (marginalGraphPoint S x y (t*v)))*
        (t*p)/Real.sqrt (1+t^2*p^2):=by
  let H:=marginalHamiltonian S x C
  let k:=marginalKappa S x
  let U:=S.U (marginalGraphPoint S x y (t*v))*Real.exp (-S.a (marginalGraphPoint S x y (t*v)))
  have hd:=graphCharPPartial_hasDerivAt (marginalHamiltonian_smooth S x Cs) t y v p
  have L:=((hd.const_mul t).const_add v).const_mul (k*t)
  have s0:0<1+t^2*p^2:=by positivity
  have D:=(((((hasDerivAt_id p).pow 2).const_mul (t^2)).const_add 1).sqrt s0.ne').const_mul U
  have E:(fun r=>k*t*(v+t*H (t,y,v,r)))=
      fun r=>U*Real.sqrt (1+t^2*r^2):=funext fun r=>marginalGraphG_physical S hx Ce t y v r
  change HasDerivAt (fun r=>k*t*(v+t*H (t,y,v,r))) _ p at L
  rw [E] at L
  have h:=L.unique D
  norm_num [id,Pi.pow_apply] at h
  change k*t*(t*graphCharPPartial H (t,y,v,p))=
    U*(t^2*(2*p)/(2*Real.sqrt (1+t^2*p^2))) at h
  change k*t*graphCharPPartial H (t,y,v,p)=U*(t*p)/Real.sqrt (1+t^2*p^2)
  apply mul_left_cancel₀ ht
  rw [show t*(k*t*graphCharPPartial H (t,y,v,p))=k*t*(t*graphCharPPartial H (t,y,v,p)) by ring,h]
  field_simp [(Real.sqrt_pos.mpr s0).ne']

namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

/-- The genuine meridional trajectory in the original conformal
chart, with characteristic label s and regular time t. -/
def physical (z:OrbitPlane):OrbitPlane:=
  marginalGraphPoint S x (graphCharY F.X z) (z.2*graphCharV F.X z)

def physicalSpan (z:OrbitPlane):OrbitPlane:=
  (horizonInwardSign x*(z.2*graphCharP F.X z)/S.μ,1)

def physicalNormalSpan (z:OrbitPlane):OrbitPlane:=
  (horizonInwardSign x/S.μ,-z.2*graphCharP F.X z)

def physicalGraphNorm (z:OrbitPlane):ℝ:=
  Real.sqrt (1+z.2^2*graphCharP F.X z^2)

theorem physical_regular {z:OrbitPlane}(hz:z∈graphCharSource F.ε):
    ContDiffAt ℝ ∞ F.physical z:=by
  have R:=F.family.regular z hz
  have Y:ContDiffAt ℝ ∞ (graphCharY F.X) z:=R.snd.fst
  have V:ContDiffAt ℝ ∞ (graphCharV F.X) z:=R.snd.snd.fst
  unfold physical marginalGraphPoint
  exact (contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_snd.mul V)).div_const _)).prodMk Y

theorem physical_initial {s:ℝ}(hs:s∈Icc (-1) (Real.pi+1)):
    F.physical (s,0)=(x,s):=by
  unfold physical marginalGraphPoint graphCharY graphCharV
  rw [F.family.initial s hs]
  simp [graphCharInitial]

theorem physical_s_direction {w:OrbitPlane}(hw:w∈graphProjectionDomain F.δ):
    planeD 0 F.physical w=orbitD 0 (graphCharY F.X) w•F.physicalSpan w := by
  let Y:=graphCharY F.X
  let V:=graphCharV F.X
  let P:=graphCharP F.X
  have ww:=F.source_sub hw
  have R:=F.family.regular w ww
  have dY:=tube_scalar_space_section (R.snd.fst.differentiableAt (by simp))
  have dV:=tube_scalar_space_section (R.snd.snd.fst.differentiableAt (by simp))
  have D:=(((dV.const_mul w.2).const_mul (horizonInwardSign x)).div_const S.μ).const_add x
  have DD:=D.prodMk dY
  change HasDerivAt (fun r=>F.physical (r,w.2)) _ w.1 at DD
  have H:=(planeD_space_section ((F.physical_regular ww).differentiableAt (by simp))).unique DD
  have C:=F.family.contact_zero (marginalHamiltonian_smooth S x F.C_smooth)
    (show w∈Ioo (-1) (Real.pi+1)×ˢIoo (-F.ε) F.ε from
      ⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,ww.2⟩) F.d_smooth
  have E:orbitD 0 V w=P w*orbitD 0 Y w:=sub_eq_zero.mp C
  rw [H]
  change (horizonInwardSign x*(w.2*orbitD 0 V w)/S.μ,orbitD 0 Y w)=_
  rw [E]
  ext <;> simp [physicalSpan,Y,P]
  ring

theorem physical_t_direction {w:OrbitPlane}(hw:w∈graphProjectionDomain F.δ)
    (hx:x=0∨x=Real.pi)(ht:w.2≠0):
    (marginalKappa S x*w.2)•planeD 1 F.physical w=
      (S.U (F.physical w)*Real.exp (-S.a (F.physical w))/F.physicalGraphNorm w)•
        F.physicalNormalSpan w := by
  let X:=F.X
  let Y:=graphCharY X
  let V:=graphCharV X
  let P:=graphCharP X
  let H:=marginalHamiltonian S x F.C
  let k:=marginalKappa S x
  let t:=w.2
  let y:=Y w
  let v:=V w
  let p:=P w
  let U:=S.U (F.physical w)*Real.exp (-S.a (F.physical w))
  let q:=F.physicalGraphNorm w
  have ww:=F.source_sub hw
  have teq:(X w).1=t:=F.family.time_eq w ww
  have e:X w=(t,y,v,p):=by ext <;> first | exact teq | rfl
  have hP:=marginalHamiltonian_slope_speed S hx F.C_smooth F.C_eq ht y v p
  change k*t*graphCharPPartial H (t,y,v,p)=U*(t*p)/q at hP
  have hG:=marginalGraphG_physical S hx F.C_eq t y v p
  change k*t*(v+t*H (t,y,v,p))=U*q at hG
  rw [←e] at hP hG
  have rates:=F.family.component_rates ww
  have dY:=rates.1
  have dV:=rates.2.1
  have dR:HasDerivAt (fun r=>r*V (w.1,r))
      (V w+t*(H (X w)-P w*graphCharPPartial H (X w))) t:=by
    convert (hasDerivAt_id t).mul dV using 1 <;> first | rfl | simp [V,H,X,P,t]
  have D:=(((dR.const_mul (horizonInwardSign x)).div_const S.μ).const_add x).prodMk dY
  change HasDerivAt (fun r=>F.physical (w.1,r)) _ t at D
  have Eq:=(planeD_time_section ((F.physical_regular ww).differentiableAt (by simp))).unique D
  rw [Eq]
  have q2:q^2=1+t^2*p^2:=Real.sq_sqrt (by positivity)
  have q0:q≠0:= (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<1+t^2*p^2)).ne'
  have A:k*t*(v+t*(H (X w)-p*graphCharPPartial H (X w)))=U/q:=by
    field_simp [q0] at hP ⊢
    linear_combination q*hG-t*p*hP+U*q2
  change (k*t)•(horizonInwardSign x*(v+t*(H (X w)-p*graphCharPPartial H (X w)))/S.μ,
    -graphCharPPartial H (X w))=(U/q)•(horizonInwardSign x/S.μ,-t*p)
  apply Prod.ext
  · simp only [Prod.smul_fst,smul_eq_mul]
    rw [show k*t*(horizonInwardSign x*(v+t*(H (X w)-p*graphCharPPartial H (X w)))/S.μ)=
      (k*t*(v+t*(H (X w)-p*graphCharPPartial H (X w))))*(horizonInwardSign x/S.μ) by ring,A]
  · simp only [Prod.smul_snd,smul_eq_mul]
    rw [mul_neg,hP]
    ring

theorem polar_interior {w:OrbitPlane}(hw:w∈Ioo 0 Real.pi×ˢIoo (-F.δ) F.δ):
    graphCharY F.X w∈Ioo 0 Real.pi:=by
  let Y:=graphCharY F.X
  have mon:StrictMonoOn (fun s=>Y (s,w.2)) (Icc 0 Real.pi):=by
    have R(s:ℝ)(hs:s∈Icc 0 Real.pi):ContDiffAt ℝ ∞ Y (s,w.2):=
      (F.family.regular (s,w.2) (F.source_sub ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hw.2⟩)).snd.fst
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro s hs
      exact (ContDiffAt.comp (f:=fun r:ℝ=>(r,w.2)) (g:=Y) s (R s hs)
        (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(tube_scalar_space_section ((R s (Ioo_subset_Icc_self hs)).differentiableAt (by simp))).deriv]
      exact (F.project_pos (s,w.2) (F.source_proj_closed ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hw.2⟩)).1
  have e:=F.edge w.2 hw.2
  have h0:=mon (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (Ioo_subset_Icc_self hw.1) hw.1.1
  have hπ:=mon (Ioo_subset_Icc_self hw.1)
    (show Real.pi∈Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) hw.1.2
  change Y (0,w.2)<Y w at h0
  change Y w<Y (Real.pi,w.2) at hπ
  change Y (0,w.2)=0∧Y (Real.pi,w.2)=Real.pi at e
  exact ⟨e.1.symm ▸ h0,e.2 ▸ hπ⟩

theorem physical_interior {w:OrbitPlane}(hw:w∈Ioo 0 Real.pi×ˢIoo 0 F.δ)
    (hx:x=0∨x=Real.pi):F.physical w∈Exterior:=by
  have ht:w.2∈Ioo (-F.δ) F.δ:=⟨(neg_lt_zero.mpr F.δ_pos).trans hw.2.1,hw.2.2⟩
  have hW:w∈graphProjectionDomain F.δ:=⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,ht⟩
  have R:=F.project_pos w (F.source_proj_closed hW)
  have rp:0<w.2*graphCharV F.X w:=mul_pos hw.2.1 R.2.1
  have rc:w.2*graphCharV F.X w<S.μ*Real.pi:=(abs_lt.mp R.2.2).2
  refine ⟨?_,F.polar_interior ⟨hw.1,ht⟩⟩
  let r:=w.2*graphCharV F.X w
  change x+horizonInwardSign x*r/S.μ∈Ioo 0 Real.pi
  rcases hx with e|e
  · rw [e];simp [horizonInwardSign]
    exact ⟨div_pos rp S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using rc)⟩
  · rw [e];simp [horizonInwardSign,Real.pi_pos.ne']
    have A:0<w.2*graphCharV F.X w/S.μ:=div_pos rp S.μ_pos
    have B:w.2*graphCharV F.X w/S.μ<Real.pi:=(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using rc)
    change 0<r/S.μ at A
    change r/S.μ<Real.pi at B
    rw [neg_div]
    constructor <;> linarith

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
