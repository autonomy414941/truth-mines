/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingConstraintJetsWirtinger
import Mathlib.Tactic

/-! # Exact off-shell Noether identity in the raw family residuals

No scalar equation is imposed. In the literal Routhian normalization
the four residuals are respectively minus the radius residual, the
p residual, the positive exp(-2p) multiple of the twist residual, and
the q residual. Substitution into the existing full Noether identity
retains the spatial derivative of the radius residual.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Exact values, not only the zero-equation equivalence. The local
scalar identities are the ones used in `targetEquations_of_routhian`. -/
theorem routhian_residual_values (μ : ℝ) (A : TargetBackground) {z : OrbitPlane}
    (ρs : ContDiffAt ℝ ∞ A.ρ z) (ps : ContDiffAt ℝ ∞ A.p z)
    (qs : ContDiffAt ℝ ∞ A.q z) (Ys : ContDiffAt ℝ ∞ A.Y z) :
    routhianELk μ A.Λ A.ρ A.q (fun q=>2*A.p q) z = -residualAt μ A 0 z ∧
    routhianELu μ A.Λ A.ρ A.q (fun q=>2*A.p q) A.Y z = residualAt μ A 1 z ∧
    routhianELY μ A.ρ (fun q=>2*A.p q) A.Y z = Real.exp (-2*A.p z)*residualAt μ A 2 z ∧
    routhianConstraintC μ A.Λ A.q (fun q=>2*A.p q) A.Y z = residualAt μ A 3 z := by
  let e:=fun q=>Real.exp (-2*A.p q)
  let u:=fun q=>2*A.p q
  have es:ContDiffAt ℝ ∞ e z:=Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps)
  have us:ContDiffAt ℝ ∞ u z:=contDiffAt_const.mul ps
  have pd2:DifferentiableAt ℝ (fun q=> -2*A.p q) z:=(differentiableAt_const (c:=(-2:ℝ))).mul (ps.differentiableAt (by simp))
  have ed(i:Fin 2):d μ i e z= -2*e z*d μ i A.p z:=by
    unfold e
    rw [d_exponential μ i pd2,
      d_scale μ i (-2) (ps.differentiableAt (by simp))]
    ring
  have expu(q:OrbitPlane):Real.exp (-(2*u q))=(e q)^2:=by
    unfold e u
    rw [show -(2*(2*A.p q))=(-2*A.p q)+(-2*A.p q) by ring,Real.exp_add,pow_two]
  have ExpΛ:A.Λ*Real.exp (2*A.q z-u z)=targetPotential A z:=by
    unfold u targetPotential
    congr 2
    ring
  have D(i:Fin 2):d μ i u z=2*d μ i A.p z:=d_scale μ i 2 (ps.differentiableAt (by simp))
  have dotU:conformalDot μ u u z=4*(∑i,(d μ i A.p z)^2):=by
    rw [dot_eq_dsum]
    simp only [Fin.sum_univ_two,D]
    ring
  have dotY:Real.exp (-(2*u z))*conformalDot μ A.Y A.Y z=
      4*(∑i,(targetB μ A i z)^2):=by
    rw [dot_eq_dsum,expu]
    simp only [Fin.sum_univ_two,targetB_eq]
    dsimp [e]
    ring
  have du:conformalDiv μ A.ρ u z=2*targetDivergence μ A z:=by
    rw [div_eq_dsum μ ρs us]
    unfold targetDivergence
    have E(i:Fin 2):(fun q=>A.ρ q*d μ i u q)=fun q=>2*(A.ρ q*d μ i A.p q):=by
      funext q
      have D' : d μ i u q=2*d μ i A.p q:=d_scale_nonzero μ i (by norm_num) A.p q
      rw [D']
      ring
    simp only [Fin.sum_univ_two,E,d_scale μ _ 2
      ((ρs.mul (d_smoothAt μ _ ps)).differentiableAt (by simp))]
    ring
  have Ydiv:conformalDiv μ (fun q=>A.ρ q*Real.exp (-(2*u q))) A.Y z=
      2*e z*((∑i,d μ i (fun q=>A.ρ q*targetB μ A i q) z)-
         2*A.ρ z*(∑i,d μ i A.p z*targetB μ A i z)):=by
    have ws:ContDiffAt ℝ ∞ (fun q=>A.ρ q*Real.exp (-(2*u q))) z:=
      ρs.mul (Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul us |>.neg))
    rw [div_eq_dsum μ ws Ys]
    have E(i:Fin 2):(fun q=>A.ρ q*Real.exp (-(2*u q))*d μ i A.Y q)=
        fun q=>2*(e q*(A.ρ q*targetB μ A i q)):=by
      funext q
      rw [expu,targetB_eq]
      dsimp [e]
      ring
    have D(i:Fin 2):d μ i (fun q=>2*(e q*(A.ρ q*targetB μ A i q))) z=
        2*d μ i e z*(A.ρ z*targetB μ A i z)+
        2*e z*d μ i (fun q=>A.ρ q*targetB μ A i q) z:=by
      rw [d_scale μ i 2 ((es.mul (ρs.mul (targetB_smoothAt μ A i ps Ys))).differentiableAt (by simp)),
        d_product μ i (es.differentiableAt (by simp))
          ((ρs.mul (targetB_smoothAt μ A i ps Ys)).differentiableAt (by simp))]
      ring
    simp only [Fin.sum_univ_two,E,D,ed]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · change routhianELk μ A.Λ A.ρ A.q u z =
      -(laplacian μ A.ρ z+2*targetPotential A z*A.ρ z)
    unfold routhianELk laplacian divergence
    rw [laplacian_eq_dsum μ ρs,←ExpΛ]
    ring
  · change routhianELu μ A.Λ A.ρ A.q u A.Y z =
      targetDivergence μ A z + A.ρ z*(2*(∑i,(targetB μ A i z)^2)+targetPotential A z)
    unfold routhianELu
    rw [du]
    nlinarith only [ExpΛ,dotY,congrArg (fun k:ℝ=>A.ρ z*k) ExpΛ,
      congrArg (fun k:ℝ=>A.ρ z*k) dotY]
  · change routhianELY μ A.ρ u A.Y z = e z*((∑i,d μ i (fun q=>A.ρ q*targetB μ A i q) z)-
      2*A.ρ z*(∑i,d μ i A.p z*targetB μ A i z))
    unfold routhianELY
    rw [Ydiv]
    ring
  · change routhianConstraintC μ A.Λ A.q u A.Y z =
      (laplacian μ A.q z+(∑i,(d μ i A.p z)^2))+((∑i,(targetB μ A i z)^2)+targetPotential A z)
    unfold routhianConstraintC laplacian divergence
    rw [laplacian_eq_dsum μ qs,dotU,dotY,ExpΛ]
    ring

namespace JointRegularFamily

variable (F : JointRegularFamily)

private theorem raw_slice_smoothOn (Λ J t : ℝ) :
    ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).ρ Exterior ∧
    ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).p Exterior ∧
    ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).q Exterior ∧
    ContDiffOn ℝ ∞ ((F.rawTarget Λ J).slice t).Y Exterior := by
  refine ⟨((F.rawRho_smooth Λ J).comp (contDiff_const.prodMk contDiff_id)).contDiffOn,
    ?_,?_,((F.rawTwist_smooth Λ J).comp (contDiff_const.prodMk contDiff_id)).contDiffOn⟩
  · apply (F.rawP_smoothOn Λ J).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    intro q hq
    exact hq.2
  · apply (F.rawQ_smoothOn Λ J).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    intro q hq
    exact hq.2

theorem rawTrial_logAxial (hrefl : F.ReflectedFamily) (Λ J t : ℝ)
    {p : OrbitPlane} (hp : p ∈ Exterior) :
    (F.rawTrial hrefl t).logAxial p = ((F.rawTarget Λ J).slice t).p p := by
  unfold RegularTrialFields.logAxial RegularTrialFields.axial sineExp sineCoord
  change Real.log (Real.sin p.2 * Real.exp (F.a (t,p))) = Real.log (Real.sin p.2)+F.a (t,p)
  rw [Real.log_mul (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne' (Real.exp_ne_zero _),Real.log_exp]

private theorem rawConstraint_eq_Q (hrefl : F.ReflectedFamily) (μ₀ Λ J t : ℝ)
    {p : OrbitPlane} (hp : p ∈ Exterior) :
    F.rawConstraint hrefl μ₀ J (t,p) =
      routhianQuadraticDiffQ (μ₀/F.scale t) ((F.rawTarget Λ J).slice t).ρ
        ((F.rawTarget Λ J).slice t).q (fun q=>2*((F.rawTarget Λ J).slice t).p q)
        ((F.rawTarget Λ J).slice t).Y p := by
  let T := F.rawTrial hrefl t
  let A := (F.rawTarget Λ J).slice t
  let μ := μ₀/F.scale t
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  have hρ : T.rho = A.ρ := rfl
  have hY : T.twist J = A.Y := rfl
  have hk : (fun q => (T.conformalLogField q : ℂ)) =ᶠ[𝓝 p] fun q => (A.q q : ℂ) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    unfold RegularTrialFields.conformalLogField
    rw [F.rawTrial_logAxial hrefl Λ J t hq]
    rfl
  have hu : (fun q => (T.routhianTargetLog q : ℂ)) =ᶠ[𝓝 p] fun q => ((2*A.p q:ℝ) : ℂ) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    unfold RegularTrialFields.routhianTargetLog
    rw [F.rawTrial_logAxial hrefl Λ J t hq]
  change T.regularConstraint μ J p = _
  rw [T.regularConstraint_eq_routhian μ J hp,hρ,hY]
  unfold routhianQuadraticDiffQ
  rw [dzConformal_congr hk,dzConformal_congr hu]
  have hval := hu.eq_of_nhds
  -- The real target value agrees as well as its complex derivative.
  have H : T.routhianTargetLog p = 2*A.p p := by exact_mod_cast hval
  rw [H]

/-- The full off-shell Noether identity, expressed directly in the
verified raw residual vocabulary. -/
theorem raw_noether (hrefl : F.ReflectedFamily) {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    (Λ J t : ℝ) (hs : F.scale t ≠ 0) {p : OrbitPlane} (hp : p ∈ Exterior) :
    let A := (F.rawTarget Λ J).slice t
    let μ := μ₀/F.scale t
    dbarConformal μ (fun q=>F.rawConstraint hrefl μ₀ J (t,q)) p =
      -(1/4:ℂ)*dzConformal μ (fun q=>(-F.rawResidual μ₀ Λ J 0 (t,q):ℝ)) p +
        (1/2:ℂ)*
          (dzConformal μ (fun q=>(A.q q:ℂ)) p*(-F.rawResidual μ₀ Λ J 0 (t,p):ℝ) -
            dzConformal μ (fun q=>(A.ρ q:ℂ)) p*(F.rawResidual μ₀ Λ J 3 (t,p):ℝ) +
            dzConformal μ (fun q=>((2*A.p q:ℝ):ℂ)) p*(F.rawResidual μ₀ Λ J 1 (t,p):ℝ) +
            dzConformal μ (fun q=>(A.Y q:ℂ)) p*
              (Real.exp (-2*A.p p)*F.rawResidual μ₀ Λ J 2 (t,p):ℝ)) := by
  dsimp only
  let A := (F.rawTarget Λ J).slice t
  let μ := μ₀/F.scale t
  have hμ : μ ≠ 0 := div_ne_zero hμ₀ hs
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨hρ,hP,hQ,hY⟩ := F.raw_slice_smoothOn Λ J t
  have Q : (fun q=>F.rawConstraint hrefl μ₀ J (t,q)) =ᶠ[𝓝 p]
      routhianQuadraticDiffQ μ A.ρ A.q (fun q=>2*A.p q) A.Y := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact F.rawConstraint_eq_Q hrefl μ₀ Λ J t hq
  rw [dbarConformal_congr Q,dbar_routhianQuadraticDiffQ_noether_identity
    (Λ:=Λ) hμ ho hp (hρ.of_le (by simp)) (hQ.of_le (by simp))
    ((contDiffOn_const.mul hP).of_le (by simp)) (hY.of_le (by simp))]
  have H (q : OrbitPlane) (hq : q ∈ Exterior) := routhian_residual_values μ A
    (hρ.contDiffAt (ho.mem_nhds hq)) (hP.contDiffAt (ho.mem_nhds hq))
    (hQ.contDiffAt (ho.mem_nhds hq)) (hY.contDiffAt (ho.mem_nhds hq))
  have D : (fun q=>(routhianELk μ Λ A.ρ A.q (fun w=>2*A.p w) q:ℂ)) =ᶠ[𝓝 p]
      fun q=>(-F.rawResidual μ₀ Λ J 0 (t,q):ℝ) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact_mod_cast (H q hq).1
  have hK : routhianELk μ Λ A.ρ A.q (fun w=>2*A.p w) p =
      -F.rawResidual μ₀ Λ J 0 (t,p) := (H p hp).1
  have hU : routhianELu μ Λ A.ρ A.q (fun w=>2*A.p w) A.Y p =
      F.rawResidual μ₀ Λ J 1 (t,p) := (H p hp).2.1
  have hW : routhianELY μ A.ρ (fun w=>2*A.p w) A.Y p =
      Real.exp (-2*A.p p)*F.rawResidual μ₀ Λ J 2 (t,p) := (H p hp).2.2.1
  have hC : routhianConstraintC μ Λ A.q (fun w=>2*A.p w) A.Y p =
      F.rawResidual μ₀ Λ J 3 (t,p) := (H p hp).2.2.2
  rw [dzConformal_congr D,hK,hU,hW,hC]

end JointRegularFamily
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
