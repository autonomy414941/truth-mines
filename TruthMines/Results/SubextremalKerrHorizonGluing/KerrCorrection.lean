module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FirstMomentEquiv
public import TruthMines.Results.SubextremalKerrHorizonGluing.SecondMomentEquiv
public import TruthMines.Results.SubextremalKerrHorizonGluing.BlockCorrection

/-!
# Small nonlinear corrections at every subextremal spin
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Expansion.Kerr

set_option backward.isDefEq.respectTransparency false

abbrev Potentials (s : ℕ) := SphereEvenL2H s × SphereEvenL2H s

abbrev FirstControl (s : ℕ) := Potentials (s+2+6) × SphereEvenH (s+2+4)
abbrev SecondControl (s : ℕ) := Potentials (s+8)
abbrev FirstError (s : ℕ) := Potentials (s+2) × SphereEvenH (s+2+2)
abbrev SecondError (s : ℕ) := Potentials s

abbrev Control (s : ℕ) := FirstControl s × SecondControl s
abbrev Error (s : ℕ) := FirstError s × SecondError s

scoped instance (s : ℕ) : NormedSpace ℝ (Potentials s) :=
  inferInstanceAs (NormedSpace ℝ (SphereEvenL2H s × SphereEvenL2H s))

variable (b : ℝ) (hb : |b| < 1) (s : ℕ)

/-- The two channels have matching input regularities, with two orders
of separation in their outputs. -/
def linear (b : ℝ) (hb : |b| < 1) (s : ℕ) (C : FirstControl s →L[ℝ] SecondError s) :
    Control s ≃L[ℝ] Error s :=
  blockLowerTriangularEquiv (firstMomentEquiv b hb (s+2)) (secondMomentEquiv b hb s) C

theorem small {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : X × Control s → Error s} (hr : ContDiffAt ℝ 1 R 0) (h₀ : R 0 = 0)
    (hA : ∀ u, (fderiv ℝ R 0 (0,u,0)).1 = subextremalQShearCLM b hb (s+2) u)
    (hB : ∀ v, fderiv ℝ R 0 (0,0,v) = (0,subextremalPSubCLM b hb s v))
    {S : Set (X × Control s)} (hS : S ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 (0 : X), ∃ q : Control s, (p,q) ∈ S ∧ R (p,q) = 0 :=
  solve (E := FirstControl s) (F := SecondControl s) (Y := FirstError s) (Z := SecondError s)
    (firstMomentEquiv b hb (s+2)) (secondMomentEquiv b hb s) hr h₀ hA hB hS

end TruthMines.SubextremalKerrHorizonGluing.Correction
