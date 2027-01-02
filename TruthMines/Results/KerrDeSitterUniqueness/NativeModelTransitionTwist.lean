/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionCharges
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularRouthian
public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistForms
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Actual regular twist under an equivariant model transition

The existing affine-orbit rigidity fixes the modulus and gives the
two possible signs. At fixed nonzero Komar charge the horizon sign
must be positive. The true twist differential transforms as a
pseudoscalar, and the prescribed axis values remove its additive
constant. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S R:Space}{I:Between S R}(E:Extension I)

theorem fixedSpin_sx_eq_one (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0):sx E=1:=by
  let c:ℝ:=Real.pi/2
  have hc:c∈Ioo 0 Real.pi:=⟨by dsimp [c]; linarith [Real.pi_pos],by dsimp [c]; linarith [Real.pi_pos]⟩
  have hq:(x0 E+sx E*c)∈Ioo 0 Real.pi:=(affine_interior E (show (c,c)∈Exterior from ⟨hc,hc⟩)).1
  have h:=komar_transport E c hc
  rw [TS.komar c hc,TR.komar _ hq,←hJ] at h
  rcases sx_cases E with e|e
  · exact e
  · rw [e] at h
    exact False.elim (hJne (by linarith))

theorem fixedSpin_x0_eq_zero (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0):x0 E=0:=by
  have h:=sx_width E
  rw [fixedSpin_sx_eq_one E TS TR hJ hJne,one_mul] at h
  linarith

theorem fixedSpin_affineMap (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0)(p:OrbitPlane):
    affineMap E p=(p.1,y0 E+sy E*p.2):=by
  simp [affineMap,fixedSpin_sx_eq_one E TS TR hJ hJne,fixedSpin_x0_eq_zero E TS TR hJ hJne]

theorem polar_transition_cases:
    (sy E=1 ∧ y0 E=0)∨(sy E= -1 ∧ y0 E=Real.pi):=by
  have h:=sy_height E
  rcases sy_cases E with e|e
  · left; rw [e,one_mul] at h; exact ⟨e,by linarith⟩
  · right; rw [e] at h; exact ⟨e,by linarith⟩

theorem polar_transition_sin (y:ℝ):Real.sin (y0 E+sy E*y)=Real.sin y:=by
  rcases polar_transition_cases E with ⟨hs,h0⟩|⟨hs,h0⟩
  · simp [hs,h0]
  · rw [hs,h0,neg_one_mul,←sub_eq_add_neg,Real.sin_pi_sub]

theorem polar_transition_cos (y:ℝ):Real.cos (y0 E+sy E*y)=sy E*Real.cos y:=by
  rcases polar_transition_cases E with ⟨hs,h0⟩|⟨hs,h0⟩
  · simp [hs,h0]
  · rw [hs,h0,neg_one_mul,←sub_eq_add_neg,Real.cos_pi_sub,neg_one_mul]

/-- The second actual drag derivative from the already-proved
affine metric profile, without an extra parity assumption. -/
theorem drag_dy (p:OrbitPlane)(h:p∈Exterior):
    orbD 1 S.drag p=I.s*sy E*orbD 1 R.drag (affineMap E p):=by
  have ev:S.drag=ᶠ[𝓝 p] fun z=>I.B+I.s*R.drag (affineMap E z):=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with z hz
    exact drag_profile E (exterior_subset_closed hz)
  rw [show orbD 1 S.drag p=orbD 1 (fun z=>I.B+I.s*R.drag (affineMap E z)) p from
    directional_congr (0,1) ev]
  have hfd:HasFDerivAt (fun z=>R.drag (affineMap E z))
      ((fderiv ℝ R.drag (affineMap E p)).comp (affineLinear E)) p:=
    ((R.drag_smooth.differentiable (by simp) _).hasFDerivAt).comp p (affine_deriv E p)
  have d:orbD 1 (fun z=>I.B+I.s*R.drag (affineMap E z)) p=
      I.s*orbD 1 (R.drag∘affineMap E) p:=by
    change fderiv ℝ (fun z=>I.B+I.s*R.drag (affineMap E z)) p (0,1)=I.s*fderiv ℝ (fun z=>R.drag (affineMap E z)) p (0,1)
    rw [((hfd.const_mul I.s).const_add I.B).fderiv,hfd.fderiv]
    simp
  rw [d]
  change I.s*dyConformal (R.drag∘affineMap E) p=_
  rw [comp_dy E R.drag (R.drag_smooth.differentiable (by simp))]
  change I.s*(sy E*orbD 1 R.drag (affineMap E p))=_
  ring

theorem twist_transition_derivatives (TS:GlobalTwist S)(TR:GlobalTwist R)
    {p:OrbitPlane}(hp:p∈Exterior):
    orbD 0 TS.Y p=sy E*orbD 0 TR.Y (affineMap E p) ∧
    orbD 1 TS.Y p=sx E*orbD 1 TR.Y (affineMap E p):=by
  have hq:=affine_interior E hp
  have hs:Real.sin p.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have ht:Real.sin (affineMap E p).1≠0:=(Real.sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2).ne'
  have w:weight S p=weight R (affineMap E p)/I.s:=by
    unfold weight
    rw [axial_profile E p (exterior_subset_closed hp),lapse_profile E p (exterior_subset_closed hp)]
    field_simp [I.s_pos.ne',(U_pos R hq).ne']
  have hμ: S.μ=R.μ:=(affine_orbit E).1
  constructor
  · rw [TS.dx,TR.dx,twistX_eq S hs,twistX_eq R ht,w,drag_dy E p hp,hμ]
    field_simp [I.s_pos.ne']
  · have d:orbD 0 S.drag p=I.s*sx E*orbD 0 R.drag (affineMap E p):=drag_dx E p hp
    rw [TS.dy,TR.dy,twistY_eq S hs,twistY_eq R ht,w,d,hμ]
    field_simp [I.s_pos.ne']

theorem fixedSpin_twist_profile (TS:GlobalTwist S)(TR:GlobalTwist R)
    (hJ:TS.J=TR.J)(hJne:TS.J≠0):
    EqOn TS.Y (fun p=>sy E*TR.Y (affineMap E p)) closedOrbitRect2:=by
  have hsx:=fixedSpin_sx_eq_one E TS TR hJ hJne
  refine (show EqOn TS.Y (fun p=>sy E*TR.Y (affineMap E p)) Exterior from ?_).of_subset_closure
    TS.smooth.continuous.continuousOn
    (continuous_const.mul (TR.smooth.continuous.comp (affine_smooth E).continuous)).continuousOn
    exterior_subset_closed (exterior_closure.symm ▸ Subset.rfl)
  intro p hp
  let g:=fun t:ℝ=>TS.Y (p.1,t)-sy E*TR.Y (affineMap E (p.1,t))
  have hd(t:ℝ):HasDerivAt g
      (orbD 1 TS.Y (p.1,t)-sy E*orbD 1 (TR.Y∘affineMap E) (p.1,t)) t:=
    (sliceY_hasDeriv TS.smooth p.1 t).sub
      ((sliceY_hasDeriv (TR.smooth.comp (affine_smooth E)) p.1 t).const_mul (sy E))
  have hz:EqOn (deriv g) 0 (Ioo (0:ℝ) Real.pi):=by
    intro t ht
    rw [(hd t).deriv,(twist_transition_derivatives E TS TR (show (p.1,t)∈Exterior from ⟨hp.1,ht⟩)).2,hsx]
    have d:orbD 1 (TR.Y∘affineMap E) (p.1,t)=sy E*orbD 1 TR.Y (affineMap E (p.1,t)):=
      comp_dy E TR.Y (TR.smooth.differentiable (by simp)) _
    have hsq:sy E*sy E=1:=by simpa [pow_two] using sy_sq E
    rw [d,←mul_assoc,hsq]
    simp
  obtain ⟨C,hC⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected (fun t _=>(hd t).differentiableAt.differentiableWithinAt) hz
  have hC':EqOn g (fun _=>C) (Icc (0:ℝ) Real.pi):=by
    apply (show EqOn g (fun _=>C) (Ioo (0:ℝ) Real.pi) from hC).of_subset_closure
      (fun t _=>(hd t).continuousAt.continuousWithinAt) continuousOn_const Ioo_subset_Icc_self
    rw [closure_Ioo Real.pi_pos.ne]
  have g0:g 0=0:=by
    unfold g
    rw [fixedSpin_affineMap E TS TR hJ hJne,TS.axisLeft,hJ]
    rcases polar_transition_cases E with ⟨hs,h0⟩|⟨hs,h0⟩
    · simp [hs,h0,TR.axisLeft]
    · simp [hs,h0,TR.axisRight]
  have Cz:C=0:=(hC' (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)).symm.trans g0
  have V:=hC p.2 hp.2
  rw [Cz] at V
  exact sub_eq_zero.mp V

end TruthMines.Results.KerrDeSitterUniqueness.Transition
end
