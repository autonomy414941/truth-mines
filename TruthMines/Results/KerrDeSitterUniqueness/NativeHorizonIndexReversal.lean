/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonReversalCharges
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonIndexTranslationComplement
public import TruthMines.Results.KerrDeSitterUniqueness.B1GlobalEndgame
import Mathlib.Tactic

/-! # Reversing the two actual horizon labels

The reflected frozen spacetime exchanges both horizon areas and their
weighted axisymmetric index forms. It changes the sign of the
oriented Komar charge, and preserves the actual model predicate. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal

theorem swap_twice (S:Space):swap (swap S)=S:=by
  have h:∀p:OrbitPlane,orbitRev (orbitRev p)=p:=by
    rintro ⟨x,y⟩
    simp [orbitRev]
  cases S
  simp [swap,Function.comp_def,h]

theorem swapped_model_forward (S:Space)(h:IsModel S):IsModel (swap S):=by
  rcases h with ⟨P,⟨A⟩⟩|⟨Q,⟨A⟩⟩
  · exact Or.inl ⟨P,⟨swappedIsometry A⟩⟩
  · exact Or.inr ⟨Q,⟨swappedIsometry A⟩⟩

theorem swapped_model_iff (S:Space):IsModel (swap S)↔IsModel S:=by
  refine ⟨fun h=>?_,swapped_model_forward S⟩
  simpa only [swap_twice S] using swapped_model_forward (swap S) h

theorem swapped_meridianDensity (S:Space):
    meridianDensity (swap S)=meridianDensity S∘orbitRev:=rfl

theorem orbD_reversal {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f):
    orbD 0 (f∘orbitRev)=fun p=>-orbD 0 f (orbitRev p):=by
  funext p
  rcases p with ⟨x,y⟩
  exact orbit_derivative_rev hf x y

theorem orbD_second_reversal {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f):
    orbD 0 (orbD 0 (f∘orbitRev))=(orbD 0 (orbD 0 f))∘orbitRev:=by
  rw [orbD_reversal hf]
  let g:=orbD 0 f
  have hg:ContDiff ℝ ∞ g:=orbD_smooth hf 0
  funext p
  change orbD 0 (fun q=>-(g∘orbitRev) q) p=orbD 0 g (orbitRev p)
  rw [orbD_neg (hg.comp orbitRev_smooth),orbD_reversal hg]
  simp

theorem swapped_horizonGraphIndex (S:Space)(x:ℝ)(d:ℝ→ℝ):
    horizonGraphIndex (swap S) x d=horizonGraphIndex S (Real.pi-x) d:=by
  unfold horizonGraphIndex
  rw [swapped_meridianDensity,orbD_second_reversal (meridianDensity_smooth S)]
  rfl

theorem swapped_weightedHorizonIndex (S:Space)(D0 Dπ:ℝ→ℝ):
    weightedHorizonIndex (swap S) D0 Dπ=weightedHorizonIndex S Dπ D0:=by
  unfold weightedHorizonIndex
  rw [swapped_gravityLeft,swapped_gravityRight,swapped_horizonGraphIndex,swapped_horizonGraphIndex,
    sub_zero,sub_self]
  ring

theorem swapped_horizonIndexAtMostOne (S:Space)(h:HorizonIndexAtMostOne S):
    HorizonIndexAtMostOne (swap S):=by
  intro D0 Dπ E0 Eπ hD0 hDπ hE0 hEπ
  obtain ⟨a,b,hab,hI⟩:=h Dπ D0 Eπ E0 hDπ hD0 hEπ hE0
  exact ⟨a,b,hab,by rw [swapped_weightedHorizonIndex]; exact hI⟩

end TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal
