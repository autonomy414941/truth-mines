/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowUniform
import Mathlib.Tactic

/-! # The original polar normalization is uniformly bounded

The actual finite supremum used in the contradiction argument
is now bounded by the same uniform raw window bound. The original
normalization, not a replacement scale, can therefore be used
as a bounded factor in the local regularity estimates.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativePolarNormalization_le_of_uniform (S:Space)(T:GlobalTwist S){r0 δ B d C:ℝ}
    (hC:0≤C)(hW:∀w:NativePolarWindow,w.Valid S d→nativePolarWindowEnergy S T r0 δ B w≤C):
    1≤nativePolarNormalization S T r0 δ B d∧nativePolarNormalization S T r0 δ B d≤1+C:=by
  refine ⟨nativePolarNormalization_pos S T r0 δ B d,?_⟩
  have hne:(nativePolarWindowValues S T r0 δ B d).Nonempty:=
    ⟨nativePolarWindowEnergy S T r0 δ B (.corner true true 0),.corner true true 0,le_rfl,rfl⟩
  have hs:sSup (nativePolarWindowValues S T r0 δ B d)≤C:=by
    apply csSup_le hne
    rintro e ⟨w,hw,rfl⟩
    exact hW w hw
  unfold nativePolarNormalization
  exact add_le_add_right (max_le hC hs) _

theorem fixedSpin_polarNormalization_uniform {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃r0>0,∃B≥0,∃Mmax≥1,(5/4)*r0≤δ∧r0≤Real.pi/3∧
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        r0≤S.μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
        1≤nativePolarNormalization S T r0 δ B (r0/4)∧
        nativePolarNormalization S T r0 δ B (r0/4)≤Mmax:=by
  obtain ⟨r0,hr,B,hB,C,hC,hrδ,hry,H⟩:=fixedSpin_polarWindow_uniform (A:=A) hΛ hJ hδ hδ'
  refine ⟨r0,hr,B,hB,1+C,by linarith,hrδ,hry,?_⟩
  intro S T hS hT hLe hRi
  obtain ⟨hrx,hb,hW⟩:=H S T hS hT hLe hRi
  exact ⟨hrx,hb,nativePolarNormalization_le_of_uniform S T hC hW⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
