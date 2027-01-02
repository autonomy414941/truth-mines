/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGraphCharacteristics
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.Tactic

/-! # Contact equation of the actual characteristics

The true smooth characteristic flow preserves the contact identity
V_s=P Y_s. Differentiate the genuine system, use equality of mixed
partials and uniqueness for the resulting linear scalar ODE. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Core.Analysis.ODE

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def graphCharContact (X:OrbitPlane→GraphCharState)(z:OrbitPlane):ℝ:=
  orbitD 0 (graphCharV X) z-graphCharP X z*orbitD 0 (graphCharY X) z

private theorem graphCharD_components (H:GraphCharState→ℝ)(q w:GraphCharState):
    fderiv ℝ H q w=w.1*fderiv ℝ H q (1,0,0,0)+
      w.2.1*graphCharYPartial H q+w.2.2.1*graphCharVPartial H q+
        w.2.2.2*graphCharPPartial H q:=by
  have E:w=w.1•((1,0,0,0):GraphCharState)+w.2.1•((0,1,0,0):GraphCharState)+
      w.2.2.1•((0,0,1,0):GraphCharState)+w.2.2.2•((0,0,0,1):GraphCharState):=by
    ext <;> simp
  conv_lhs => rw [E]
  rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rfl

private theorem graphChar_space_chain {H:GraphCharState→ℝ}{X:OrbitPlane→GraphCharState}
    {z:OrbitPlane}(hH:DifferentiableAt ℝ H (X z))(hX:DifferentiableAt ℝ X z)
    (ht:orbitD 0 (fun w=>(X w).1) z=0):
    orbitD 0 (fun w=>H (X w)) z=
      graphCharYPartial H (X z)*orbitD 0 (graphCharY X) z+
      graphCharVPartial H (X z)*orbitD 0 (graphCharV X) z+
      graphCharPPartial H (X z)*orbitD 0 (graphCharP X) z:=by
  have A:fderiv ℝ (fun w=>H (X w)) z=(fderiv ℝ H (X z)).comp (fderiv ℝ X z):=
    (hH.hasFDerivAt.comp z hX.hasFDerivAt).fderiv
  have dt:(fderiv ℝ X z (planarBasis 0)).1=0:=by
    unfold orbitD at ht
    rw [hX.hasFDerivAt.fst.fderiv] at ht
    exact ht
  have dy:(fderiv ℝ X z (planarBasis 0)).2.1=orbitD 0 (graphCharY X) z:=by
    unfold graphCharY orbitD
    rw [hX.hasFDerivAt.snd.fst.fderiv]
    rfl
  have dv:(fderiv ℝ X z (planarBasis 0)).2.2.1=orbitD 0 (graphCharV X) z:=by
    unfold graphCharV orbitD
    rw [hX.hasFDerivAt.snd.snd.fst.fderiv]
    rfl
  have dp:(fderiv ℝ X z (planarBasis 0)).2.2.2=orbitD 0 (graphCharP X) z:=by
    unfold graphCharP orbitD
    rw [hX.hasFDerivAt.snd.snd.snd.fderiv]
    rfl
  change (fderiv ℝ (fun w=>H (X w)) z) (planarBasis 0)=_
  rw [A,ContinuousLinearMap.comp_apply,graphCharD_components,dt,dy,dv,dp]
  ring

variable {H:GraphCharState→ℝ}{α:ℝ→ℝ}{X:OrbitPlane→GraphCharState}{δ:ℝ}
variable (F:GraphCharacteristicFamily H α X δ) (hH:ContDiff ℝ ∞ H)
include F hH

theorem GraphCharacteristicFamily.contact_rate {z:OrbitPlane}
    (hz:z∈Ioo (-1) (Real.pi+1)×ˢIoo (-δ) δ):
    HasDerivAt (fun t=>graphCharContact X (z.1,t))
      (graphCharVPartial H (X z)*graphCharContact X z) z.2 := by
  let Y:=graphCharY X
  let V:=graphCharV X
  let P:=graphCharP X
  let J:=fun w=>H (X w)
  let B:=fun w=>graphCharPPartial H (X w)
  let A:=fun w=>graphCharYPartial H (X w)
  let C:=fun w=>graphCharVPartial H (X w)
  let Q:=graphCharContact X
  let O:=Ioo (-1:ℝ) (Real.pi+1)×ˢIoo (-δ) δ
  have sub:O⊆graphCharSource δ:=fun w hw=>⟨Ioo_subset_Icc_self hw.1,hw.2⟩
  have reg(w:OrbitPlane)(hw:w∈O):ContDiffAt ℝ ∞ X w:=F.regular w (sub hw)
  have yR(w:OrbitPlane)(hw:w∈O):ContDiffAt ℝ ∞ Y w:=(reg w hw).snd.fst
  have vR(w:OrbitPlane)(hw:w∈O):ContDiffAt ℝ ∞ V w:=(reg w hw).snd.snd.fst
  have pR(w:OrbitPlane)(hw:w∈O):ContDiffAt ℝ ∞ P w:=(reg w hw).snd.snd.snd
  have win:∀ᶠ w in 𝓝 z,w∈O:=(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  have eY:orbitD 1 Y=ᶠ[𝓝 z] fun w=>-B w:=win.mono fun w hw=>
    (orbitD_time_section ((yR w hw).differentiableAt (by simp))).unique (F.component_rates (sub hw)).1
  have eV:orbitD 1 V=ᶠ[𝓝 z] fun w=>J w-P w*B w:=win.mono fun w hw=>
    (orbitD_time_section ((vR w hw).differentiableAt (by simp))).unique (F.component_rates (sub hw)).2.1
  have ep:orbitD 1 P z=A z+P z*C z:=
    (orbitD_time_section ((pR z hz).differentiableAt (by simp))).unique (F.component_rates (sub hz)).2.2
  have dt:orbitD 0 (fun w=>(X w).1) z=0:=by
    have e:(fun w=>(X w).1)=ᶠ[𝓝 z] Prod.snd:=win.mono fun w hw=>F.time_eq w (sub hw)
    unfold orbitD
    rw [e.fderiv_eq,fderiv_snd]
    rfl
  have dJ:orbitD 0 J z=A z*orbitD 0 Y z+C z*orbitD 0 V z+B z*orbitD 0 P z:=
    graphChar_space_chain (hH.differentiable (by simp) _) ((reg z hz).differentiableAt (by simp)) dt
  have Jd:DifferentiableAt ℝ J z:=(hH.differentiable (by simp) _).comp z ((reg z hz).differentiableAt (by simp))
  have Bd:DifferentiableAt ℝ B z:=((graphCharPPartial_smooth hH).differentiable (by simp) _).comp z
    ((reg z hz).differentiableAt (by simp))
  have Pd: DifferentiableAt ℝ P z:=(pR z hz).differentiableAt (by simp)
  have Y0d:DifferentiableAt ℝ (orbitD 0 Y) z:=
    (directional_contDiffAt (n:=1) (planarBasis 0) ((yR z hz).of_le (by simp))).differentiableAt (by norm_num)
  have V0d:DifferentiableAt ℝ (orbitD 0 V) z:=
    (directional_contDiffAt (n:=1) (planarBasis 0) ((vR z hz).of_le (by simp))).differentiableAt (by norm_num)
  have Qd:DifferentiableAt ℝ Q z:=V0d.sub (Pd.mul Y0d)
  have dY:orbitD 1 (orbitD 0 Y) z= -orbitD 0 B z:=by
    rw [orbitD_comm_of_C2 ((yR z hz).of_le (by simp))]
    unfold orbitD
    rw [eY.fderiv_eq,fderiv_fun_neg]
    rfl
  have dV:orbitD 1 (orbitD 0 V) z=orbitD 0 J z-
      (orbitD 0 P z*B z+P z*orbitD 0 B z):=by
    rw [orbitD_comm_of_C2 ((vR z hz).of_le (by simp))]
    change directional (planarBasis 0) (orbitD 1 V) z=_
    have E:directional (planarBasis 0) (orbitD 1 V) z=
      directional (planarBasis 0) (fun w=>J w-P w*B w) z:=by
      unfold directional;rw [eV.fderiv_eq]
    have D:=directional_sub_real (planarBasis 0) Jd (Pd.mul Bd)
    change directional (planarBasis 0) (fun w=>J w-P w*B w) z=
      directional (planarBasis 0) J z-directional (planarBasis 0) (fun w=>P w*B w) z at D
    rw [E,D,directional_mul_real _ Pd Bd]
    rfl
  have Qrate:orbitD 1 Q z=C z*Q z:=by
    change directional (planarBasis 1) (fun w=>orbitD 0 V w-P w*orbitD 0 Y w) z=_
    have D:=directional_sub_real (planarBasis 1) V0d (Pd.mul Y0d)
    change directional (planarBasis 1) (fun w=>orbitD 0 V w-P w*orbitD 0 Y w) z=
      directional (planarBasis 1) (orbitD 0 V) z-directional (planarBasis 1) (fun w=>P w*orbitD 0 Y w) z at D
    rw [D,directional_mul_real _ Pd Y0d]
    change orbitD 1 (orbitD 0 V) z-(orbitD 1 P z*orbitD 0 Y z+P z*orbitD 1 (orbitD 0 Y) z)=_
    rw [dV,dY,dJ,ep]
    change _=C z*(orbitD 0 V z-P z*orbitD 0 Y z)
    ring
  have D:=orbitD_time_section Qd
  rwa [Qrate] at D

omit hH in
theorem GraphCharacteristicFamily.contact_initial {s:ℝ}
    (hs:s∈Ioo (-1) (Real.pi+1))(ha:ContDiff ℝ ∞ α):
    graphCharContact X (s,0)=0 := by
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have reg:=F.regular (s,0) ⟨Ioo_subset_Icc_self hs,h0⟩
  have win:∀ᶠ r in 𝓝 s,r∈Ioo (-1) (Real.pi+1):=isOpen_Ioo.mem_nhds hs
  have ey:(fun r=>graphCharY X (r,0))=ᶠ[𝓝 s] id:=win.mono fun r hr=>by
    change (X (r,0)).2.1=r
    rw [F.initial r (Ioo_subset_Icc_self hr)]
    rfl
  have ev:(fun r=>graphCharV X (r,0))=ᶠ[𝓝 s] α:=win.mono fun r hr=>by
    change (X (r,0)).2.2.1=α r
    rw [F.initial r (Ioo_subset_Icc_self hr)]
    rfl
  have y0:orbitD 0 (graphCharY X) (s,0)=1:=
    (tube_scalar_space_section (reg.snd.fst.differentiableAt (by simp))).unique
      ((hasDerivAt_id s).congr_of_eventuallyEq ey)
  have v0:orbitD 0 (graphCharV X) (s,0)=deriv α s:=
    (tube_scalar_space_section (reg.snd.snd.fst.differentiableAt (by simp))).unique
      (((ha.differentiable (by simp) s).hasDerivAt).congr_of_eventuallyEq ev)
  unfold graphCharContact graphCharP
  rw [y0,v0,F.initial s (Ioo_subset_Icc_self hs)]
  simp [graphCharInitial]

theorem GraphCharacteristicFamily.contact_zero {z:OrbitPlane}
    (hz:z∈Ioo (-1) (Real.pi+1)×ˢIoo (-δ) δ)(ha:ContDiff ℝ ∞ α):
    graphCharContact X z=0 := by
  let E:=Ioo (-δ) δ
  let q:=fun t=>graphCharContact X (z.1,t)
  let c:=fun t=>graphCharVPartial H (X (z.1,t))
  let v:=fun r:ℝ×ℝ=>c r.1*r.2
  have h0:(0:ℝ)∈E:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have cR:ContDiffOn ℝ 1 c E:=by
    intro t ht
    have R:ContDiffAt ℝ 1 (fun r=>X (z.1,r)) t:=
      ((F.regular (z.1,t) ⟨Ioo_subset_Icc_self hz.1,ht⟩).of_le (by simp)).comp t
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (((graphCharVPartial_smooth hH).contDiffAt.of_le (by simp)).comp t R).contDiffWithinAt
  have vR:ContDiffOn ℝ 1 v (E×ˢ(univ:Set ℝ)):=
    (cR.comp contDiff_fst.contDiffOn (fun w hw=>hw.1)).mul contDiff_snd.contDiffOn
  have q0:q 0=(fun _=>0) 0:=F.contact_initial hz.1 ha
  have E0:=eqOn_of_hasDerivAt_Ioo (isOpen_Ioo.prod isOpen_univ) vR h0
    (f:=q) (g:=fun _=>0)
    (fun t ht=>⟨F.contact_rate hH (show (z.1,t)∈Ioo (-1) (Real.pi+1)×ˢIoo (-δ) δ from ⟨hz.1,ht⟩),
      ht,mem_univ _⟩)
    (fun t ht=>⟨by simpa [v] using hasDerivAt_const t (0:ℝ),ht,mem_univ _⟩) q0
  exact E0 hz.2

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
