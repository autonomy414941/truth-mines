/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularCornerForcingCutoff
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Tactic

/-! # The actual three-dimensional correction

Three of the four genuine corner cutoffs supply actual reflected
smooth forcing fields. For any solution of the augmented scalar
equations, the off-shell Noether identity eliminates all three
coefficients and the true quadratic differential. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

theorem constraintForcing_sum (μ:ℝ)(E G:Fin 3→OrbitPlane→ℝ)(β:Fin 3→ℝ)(p:OrbitPlane):
    F.constraintForcing μ (cornerPotential E β) (cornerPotential G β) p=
      ∑i,(β i:ℂ)*F.constraintForcing μ (E i) (G i) p:=by
  unfold constraintForcing cornerPotential
  simp only [Fin.sum_univ_three]
  push_cast
  ring

private theorem dbar_cornerPotential (μ:ℝ){f:Fin 3→OrbitPlane→ℝ}
    (fs:∀i,ContDiff ℝ ∞ (f i))(β:Fin 3→ℝ)(p:OrbitPlane):
    dbarConformal μ (fun q=>Complex.I*(cornerPotential f β q:ℂ)) p=
      ∑i,(β i:ℂ)*dbarConformal μ (fun q=>Complex.I*(f i q:ℂ)) p:=by
  let g:=fun i:Fin 3=>fun q=>Complex.I*(f i q:ℂ)
  let h:=fun i:Fin 3=>fun q=>(β i:ℂ)*g i q
  have gs(i:Fin 3):ContDiff ℝ ∞ (g i):=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (fs i))
  have hs(i:Fin 3):ContDiff ℝ ∞ (h i):=contDiff_const.mul (gs i)
  have gd(i:Fin 3):ComplexDiffAt (g i) p:=
    ⟨(Complex.reCLM.contDiff.comp (gs i)).differentiable (by simp) p,
      (Complex.imCLM.contDiff.comp (gs i)).differentiable (by simp) p⟩
  have hd(i:Fin 3):ComplexDiffAt (h i) p:=
    ⟨(Complex.reCLM.contDiff.comp (hs i)).differentiable (by simp) p,
      (Complex.imCLM.contDiff.comp (hs i)).differentiable (by simp) p⟩
  have D:(fun q=>Complex.I*(cornerPotential f β q:ℂ))=
      fun q=>(h 0 q+h 1 q)+h 2 q:=by
    funext q
    unfold cornerPotential
    simp only [Fin.sum_univ_three]
    dsimp [h,g]
    push_cast
    ring
  rw [D,dbarConformal_add μ ((hd 0).add (hd 1)) (hd 2),
    dbarConformal_add μ (hd 0) (hd 1)]
  have L(i:Fin 3):dbarConformal μ (h i) p=(β i:ℂ)*dbarConformal μ (g i) p:=
    dbarConformal_const_mul μ (β i:ℂ) (gd i)
  rw [L,L,L]
  simp only [Fin.sum_univ_three,g]

/-- The actual normalized augmentation has no spurious smooth solutions:
the genuine fixed rectangle constraints force its three parameters
and the quadratic differential itself to vanish. -/
theorem exists_actual_three_corner_augmentation {μ:ℝ}(hμ:0<μ):
    ∃ E G:Fin 3→OrbitPlane→ℝ,
      (∀i,ContDiff ℝ ∞ (E i)∧ContDiff ℝ ∞ (G i)∧
        IsReflectedEven2D (E i)∧IsReflectedEven2D (G i)) ∧
      ∀(Λ J:ℝ)(β:Fin 3→ℝ),
        (∀p∈Exterior,routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p=0) →
        (∀p∈Exterior,routhianELY μ F.rho F.routhianTargetLog (F.twist J) p=0) →
        (∀p∈Exterior,routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog
            (F.twist J) p=F.rho p*cornerPotential E β p) →
        (∀p∈Exterior,routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog
            (F.twist J) p=cornerPotential G β p) →
        (∀i,β i=0) ∧ ∀p∈closedOrbitRect2,F.regularConstraint μ J p=0:=by
  choose f E G fs Es Gs fr Er Gr fv ff using
    fun i:Fin 3=>F.exists_actualCornerForcing hμ.ne' i.succ
  refine ⟨E,G,fun i=>⟨Es i,Gs i,Er i,Gr i⟩,fun Λ J β hR hY hE hG=>?_⟩
  have f0(i:Fin 3):f i (cornerPoint 0)=0:=by rw [fv i 0];simp
  have fk(i j:Fin 3):f i (cornerPoint j.succ)=(if i=j then 1 else 0):=by
    rw [fv i j.succ]
    simp
  apply F.corner_compatibility hμ fs f0 fk β
  intro p hp
  rw [F.dbar_regularConstraint_eq_forcing (Λ:=Λ) hμ.ne' hR hY hE hG hp,
    F.constraintForcing_sum,dbar_cornerPotential μ fs β p]
  apply Finset.sum_congr rfl
  intro i _
  rw [ff i p hp]

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
