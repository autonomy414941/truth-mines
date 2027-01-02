/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLinearizedCornerAugmentation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBorderedKernelRates
import Mathlib.Tactic

/-! # Actual augmented infinitesimal injectivity

The verified corner directions are chosen at the actual background.
Their homogeneous linearized residual rows force the three auxiliary
rates to vanish and the true complex constraint rate to vanish.
The previously verified scalar boundary rows and native harmonic
gauge then remove every raw field rate and the modulus rate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F:JointRegularFamily)

theorem exists_augmented_kernel_rates (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily)(hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0):
    ∃E G:Fin 3→OrbitPlane→ℝ,
      (∀i,ContDiff ℝ ∞ (E i)∧ContDiff ℝ ∞ (G i)∧IsReflectedEven2D (E i)∧IsReflectedEven2D (G i))∧
      ∀β:Fin 3→ℝ,
      (∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ Q.J 0 (s,p)) 0 t)→
      (∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ Q.J 2 (s,p)) 0 t)→
      (∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ Q.J 1 (s,p))
        (((F.rawTarget S.Λ Q.J).slice t).ρ p*cornerPotential E β p) t)→
      (∀p∈Exterior,HasDerivAt (fun s=>F.rawResidual S.μ S.Λ Q.J 3 (s,p)) (cornerPotential G β p) t)→
      ∀x₀∈Icc (0:ℝ) Real.pi,
      (∀y,y=0∨y=Real.pi→HasDerivAt (F.rawAxisDefect x₀ y) 0 t)→
      HasDerivAt (F.rawArea 0) 0 t→
      HasDerivAt (F.rawNormalization (nativeRegularFields S Q).r) 0 t→
      (∀i,β i=0)∧deriv F.scale t=0∧∀p∈closedOrbitRect2,parameterRate F.r t p=0∧
        parameterRate F.a t p=0∧parameterRate F.b t p=0∧parameterRate F.W t p=0:=by
  obtain ⟨E,G,ES,H⟩:=F.exists_linearizedCornerAugmentation hrefl S.μ_pos
    S.Λ Q.J t h.scale_one (F.rawTarget_atNative_base S Q h)
  refine ⟨E,G,ES,fun β hR hY hE hG x₀ hx₀ hAxis hArea hNorm=>?_⟩
  obtain ⟨hb,hraw,hC⟩:=H β hR hY hE hG
  have hc:∀x∈Ioo (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→
      HasDerivAt (fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) Q.J (x,y)).im) 0 t:=by
    intro x hx y hy
    have Y:y∈Icc (0:ℝ) Real.pi:=by rcases hy with rfl|rfl <;> simp [Real.pi_pos.le]
    have H:=hC (x,y) ⟨Ioo_subset_Icc_self hx,Y⟩
    have D:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
    have E:((Complex.imCLM:ℂ→L[ℝ]ℝ)∘fun s=>F.rawConstraint hrefl S.μ Q.J (s,(x,y)))=
        fun s=>((F.rawTrial hrefl s).regularConstraint (S.μ/F.scale s) Q.J (x,y)).im:=rfl
    rw [E,map_zero] at D
    exact D
  exact ⟨hb,F.bordered_kernel_rates S Q h hrefl hn hidx hy0 hyπ hraw hc hx₀ hAxis hArea hNorm⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
