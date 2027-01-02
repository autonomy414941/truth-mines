/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAugmentedKernelRates
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistNoncritical
import Mathlib.Tactic

/-! # Native nonzero-spin augmented kernel without twist hypotheses -/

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

theorem exists_augmented_kernel_nonzero_spin (S:Space)(Q:GlobalTwist S){t:ℝ}(h:F.AtNative S Q t)
    (hrefl:F.ReflectedFamily)(hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    (hJ:Q.J≠0):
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
  have H:=RadialLift.nativeHorizonTwist_both_noncritical S Q hJ
  exact F.exists_augmented_kernel_rates S Q h hrefl hn hidx H.1 H.2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
