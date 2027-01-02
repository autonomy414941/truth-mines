/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeReconstructedDragging
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOffShellEinsteinRecovery
import Mathlib.Tactic

/-! # Reconstruction of the frozen spacetime from regular on-shell data

The original trial fields, two axis conditions and true reduced
equations suffice to construct the frozen smooth spacetime. The
Einstein field is proved from the off-shell coordinate Ricci
identities; it is not an additional premise. The angular momentum
and both horizon areas are the actual expressions in the statement. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F : RegularTrialFields)

theorem lapse_smooth : ContDiff ℝ ∞ F.lapse :=
  (sineCoord_smooth 0).mul (Real.contDiff_exp.comp (F.r_smooth.sub F.a_smooth))

theorem lapse_pos {p : OrbitPlane} (hp : p ∈ Exterior) : 0 < F.lapse p :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (Real.exp_pos _)

def reconstructionFields (μ : ℝ) (hμ : 0 < μ)
    (drag : OrbitPlane → ℝ) (hs : ContDiff ℝ ∞ drag) : OffShell.Fields where
  μ := μ
  U := F.lapse
  V := F.axial
  a := F.b
  drag := drag
  μ_pos := hμ
  U_smooth := F.lapse_smooth
  V_smooth := F.axial_smooth
  a_smooth := F.b_smooth
  drag_smooth := hs
  U_pos := F.lapse_pos
  V_pos := F.axial_pos

private theorem reconstruction_metric (μ : ℝ) (hμ : 0 < μ)
    (drag : OrbitPlane → ℝ) (hs : ContDiff ℝ ∞ drag) :
    conformalCircularMetric4 μ (fun p => Real.exp (F.r p-F.a p))
      (fun p=>Real.exp (F.a p)) F.b drag =
    blockLift (OffShell.Q (F.reconstructionFields μ hμ drag hs))
      (OffShell.G (F.reconstructionFields μ hμ drag hs)) := by
  funext q
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  change -(F.lapse (q 2,q 3))^2+(F.axial (q 2,q 3))^2*drag (q 2,q 3)^2 =
    (F.axial (q 2,q 3))^2*drag (q 2,q 3)^2-(F.lapse (q 2,q 3))^2
  ring

theorem reconstruction_dual (μ J : ℝ) (hμ : 0 < μ)
    (drag : OrbitPlane → ℝ) (hs : ContDiff ℝ ∞ drag)
    (dx : ∀ p, orbD 0 drag p= F.reconstructionDragX μ J p)
    (dy : ∀ p, orbD 1 drag p= F.reconstructionDragY μ p) :
    (F.reconstructionFields μ hμ drag hs).DualTwist (F.twist J) := by
  intro p hp
  have ex : Real.exp (-(2*F.routhianTargetLog p))=(F.axial p)⁻¹^4 := by
    unfold routhianTargetLog logAxial
    rw [show -(2*(2*Real.log (F.axial p)))=-(4*Real.log (F.axial p)) by ring,Real.exp_neg]
    have H := Real.exp_nat_mul (Real.log (F.axial p)) 4
    norm_num at H
    rw [H,Real.exp_log (F.axial_pos hp),inv_pow]
  obtain ⟨hx,hy⟩ := F.reconstruction_flux μ J hp
  rw [ex,F.rho_eq_product] at hx hy
  change orbD 0 (F.twist J) p=μ*(F.axial p^3/F.lapse p)*orbD 1 drag p ∧
    orbD 1 (F.twist J) p=-(μ⁻¹*(F.axial p^3/F.lapse p))*orbD 0 drag p
  rw [dx,dy,hx,hy]
  constructor <;> field_simp [hμ.ne',(F.axial_pos hp).ne',(F.lapse_pos hp).ne']

/-- The true Routhian residuals recover the scalar and both
trace-free Einstein equations for precisely these profiles. -/
theorem reconstruction_scalar_equations (μ Λ J : ℝ) (hμ : 0 < μ)
    {p : OrbitPlane} (hp : p ∈ Exterior)
    (hk : routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p=0)
    (hu : routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p=0)
    (hy : routhianELY μ F.rho F.routhianTargetLog (F.twist J) p=0)
    (hc : routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog (F.twist J) p=0)
    (hq : F.regularConstraint μ J p=0) :
    conformalEqV μ Λ F.lapse F.axial F.b (F.twist J) p=0 ∧
    conformalEqU μ Λ F.lapse F.axial F.b (F.twist J) p=0 ∧
    conformalEqY μ F.lapse F.axial (F.twist J) p=0 ∧
    conformalEqA μ F.lapse F.axial F.b (F.twist J) p=0 ∧
    virasoroSym μ F.lapse F.axial F.b (F.twist J) p=0 ∧
    virasoroIm μ F.lapse F.axial F.b (F.twist J) p=0 := by
  have H := routhian_euler_lagrange_and_virasoro_equivalence (Λ:=Λ) hμ.ne'
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior) hp
    (F.lapse_smooth.of_le (by simp)).contDiffOn (F.axial_smooth.of_le (by simp)).contDiffOn
    (F.b_smooth.of_le (by simp)).contDiffOn ((F.twist_smooth J).of_le (by simp)).contDiffOn
    (fun _ z=>F.lapse_pos z) (fun _ z=>F.axial_pos z)
  dsimp only at H
  have e : (fun z => F.b z+Real.log (F.axial z))=F.conformalLogField := by
    funext z
    unfold conformalLogField logAxial
    ring
  have f : (fun z => 2*Real.log (F.axial z))=F.routhianTargetLog := rfl
  rw [←F.rho_eq_product,e,f] at H
  obtain ⟨C,K,U,Y,Q⟩ := H
  rw [hu] at U
  have v := (mul_eq_zero.mp U.symm).resolve_left (F.lapse_pos hp).ne'
  rw [hk,v,mul_zero,zero_add] at K
  have u := (mul_eq_zero.mp (neg_eq_zero.mp K.symm)).resolve_left (F.axial_pos hp).ne'
  rw [hy] at Y
  have y := (mul_eq_zero.mp Y.symm).resolve_left (by norm_num)
  rw [hc,v,zero_div,add_zero] at C
  rw [←F.regularConstraint_eq_routhian μ J hp,hq] at Q
  have q0 := (mul_eq_zero.mp Q.symm).resolve_left (by norm_num)
  have qR := congrArg Complex.re q0
  have qI := congrArg Complex.im q0
  refine ⟨v,u,y,C.symm,?_,?_⟩
  · simpa using qR
  · simpa using qI

private theorem reconstructed_komar (S : Space) (μ J : ℝ)
    (hμ : S.μ=μ)
    (hU : S.U=F.lapse) (hV : S.V=F.axial)
    (dx : ∀ p, orbD 0 S.drag p=F.reconstructionDragX μ J p)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) Real.pi) : S.komarAngularMomentumSlice x=J := by
  have nx : Real.sin x≠0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have m : μ≠0 := hμ ▸ S.μ_pos.ne'
  have E (t : ℝ) : S.μ⁻¹*S.V (x,t)^3/S.U (x,t)*pderivOrbitX S.drag (x,t) =
      -orbD 1 (F.twist J) (x,t) := by
    change S.μ⁻¹*S.V (x,t)^3/S.U (x,t)*orbD 0 S.drag (x,t) = _
    rw [hμ,hU,hV,dx,(F.twist_rates J (x,t)).2]
    unfold reconstructionDragX lapse axial sineExp sineCoord
    simp only [Fin.isValue,one_ne_zero,ite_false,ite_true]
    have ex : Real.exp (F.r (x,t)-4*F.a (x,t))*Real.exp (F.a (x,t))^3 =
        Real.exp (F.r (x,t)-F.a (x,t)) := by
      rw [←Real.exp_nat_mul (F.a (x,t)) 3,←Real.exp_add]
      congr 1
      push_cast
      ring
    field_simp [m,nx,Real.exp_ne_zero _]
    linear_combination (norm := ring) (-Real.sin t^3*twistRegularPolar J F.W (x,t))*ex
  have I : IntervalIntegrable (fun t=>orbD 1 (F.twist J) (x,t)) volume 0 Real.pi :=
    ((orbD_smooth (F.twist_smooth J) 1).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have d (t : ℝ) : HasDerivAt (fun z=>F.twist J (x,z)) (orbD 1 (F.twist J) (x,t)) t :=
    sliceY_hasDeriv (F.twist_smooth J) x t
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t) I
  have e0 : F.twist J (x,0)= -4*J := by simp [twist,referenceTwist]; ring
  have eπ : F.twist J (x,Real.pi)=4*J := by simp [twist,referenceTwist]; ring
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.komarAngularMomentumSlice
  rw [funext E,intervalIntegral.integral_neg,FTC,e0,eπ]
  ring

/-- Actual reconstruction theorem. In particular the midpoint
Komar integral equals the prescribed spin, and both frozen horizon
areas agree with the regular trial-field areas. -/
theorem reconstruct_space (μ Λ J : ℝ) (hμ : 0 < μ) (hΛ : 0 < Λ)
    (hk : ∀ p ∈ Exterior, routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p=0)
    (hu : ∀ p ∈ Exterior, routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p=0)
    (hy : ∀ p ∈ Exterior, routhianELY μ F.rho F.routhianTargetLog (F.twist J) p=0)
    (hc : ∀ p ∈ Exterior, routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog (F.twist J) p=0)
    (hQ : ∀ p ∈ closedOrbitRect2, F.regularConstraint μ J p=0)
    (h0 : F.a (Real.pi/2,0)-F.b (Real.pi/2,0)=0)
    (hπ : F.a (Real.pi/2,Real.pi)-F.b (Real.pi/2,Real.pi)=0) :
    ∃ S : Space, S.μ=μ ∧ S.Λ=Λ ∧ S.u₀=(fun p=>Real.exp (F.r p-F.a p)) ∧
      S.v₀=(fun p=>Real.exp (F.a p)) ∧ S.a=F.b ∧
      (∀ p,orbD 0 S.drag p=F.reconstructionDragX μ J p) ∧
      (∀ p,orbD 1 S.drag p=F.reconstructionDragY μ p) ∧
      (∀ x∈Ioo (0:ℝ) Real.pi,S.komarAngularMomentumSlice x=J) ∧
      S.horizonAreaLeft=2*Real.pi*(∫ y in (0:ℝ)..Real.pi,Real.sin y*Real.exp (F.a (0,y)+F.b (0,y))) ∧
      S.horizonAreaRight=2*Real.pi*(∫ y in (0:ℝ)..Real.pi,
        Real.sin y*Real.exp (F.a (Real.pi,y)+F.b (Real.pi,y))) := by
  obtain ⟨drag,ds,dr,dx,dy⟩ := F.reconstructionDrag_exists μ J hμ hy
  have mid : Real.pi/2 ∈ Icc (0:ℝ) Real.pi :=
    ⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩
  obtain ⟨c0,hc0⟩ := F.constraint_axis_defect_constant hμ.ne' (Or.inl rfl) hQ
  obtain ⟨cπ,hcπ⟩ := F.constraint_axis_defect_constant hμ.ne' (Or.inr rfl) hQ
  have z0 := (hc0 _ mid).symm.trans h0
  have zπ := (hcπ _ mid).symm.trans hπ
  have expU : IsReflectedEven2D (fun p=>Real.exp (F.r p-F.a p)) := by
    intro x y
    rcases F.r_reflected x y with ⟨a,b,c,d⟩
    rcases F.a_reflected x y with ⟨e,f,g,h⟩
    exact ⟨by dsimp;rw [a,e],by dsimp;rw [b,f],by dsimp;rw [c,g],by dsimp;rw [d,h]⟩
  have expV : IsReflectedEven2D (fun p=>Real.exp (F.a p)) := by
    intro x y
    rcases F.a_reflected x y with ⟨e,f,g,h⟩
    exact ⟨by dsimp;rw [e],by dsimp;rw [f],by dsimp;rw [g],by dsimp;rw [h]⟩
  let S : Space := {
    μ := μ, Λ := Λ, μ_pos := hμ, Λ_pos := hΛ
    u₀ := fun p => Real.exp (F.r p-F.a p)
    v₀ := fun p => Real.exp (F.a p)
    a := F.b, drag := drag
    u₀_smooth := Real.contDiff_exp.comp (F.r_smooth.sub F.a_smooth)
    v₀_smooth := Real.contDiff_exp.comp F.a_smooth
    a_smooth := F.b_smooth, drag_smooth := ds
    u₀_reflected := expU, v₀_reflected := expV, a_reflected := F.b_reflected, drag_reflected := dr
    quotient_pos := fun _ _=>⟨Real.exp_pos _,Real.exp_pos _⟩
    strut_free_axes := fun x hx=>⟨congrArg Real.exp (sub_eq_zero.mp ((hc0 x hx).trans z0)),
      congrArg Real.exp (sub_eq_zero.mp ((hcπ x hx).trans zπ))⟩
    einstein_de_sitter := by
      dsimp only
      intro q hq i j
      have hp : orbitProj q∈Exterior := hq
      obtain ⟨v,u,_,a,re,im⟩ :=
        F.reconstruction_scalar_equations μ Λ J hμ hp (hk _ hp) (hu _ hp) (hy _ hp) (hc _ hp)
          (hQ _ ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩)
      rw [F.reconstruction_metric μ hμ drag ds]
      exact OffShell.Fields.ricci_of_reduced (F.reconstructionFields μ hμ drag ds) Λ
        (F.twist_smooth J) (F.reconstruction_dual μ J hμ drag ds dx dy) q hp v u a re im i j
  }
  refine ⟨S,rfl,rfl,rfl,rfl,rfl,dx,dy,?_,?_,?_⟩
  · intro x hx
    exact F.reconstructed_komar S μ J rfl rfl rfl dx hx
  · unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaLeft
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    change Real.sin y*Real.exp (F.a (0,y))*Real.exp (F.b (0,y))=Real.sin y*Real.exp (F.a (0,y)+F.b (0,y))
    rw [Real.exp_add,mul_assoc]
  · unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaRight
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    change Real.sin y*Real.exp (F.a (Real.pi,y))*Real.exp (F.b (Real.pi,y))=Real.sin y*Real.exp (F.a (Real.pi,y)+F.b (Real.pi,y))
    rw [Real.exp_add,mul_assoc]

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
