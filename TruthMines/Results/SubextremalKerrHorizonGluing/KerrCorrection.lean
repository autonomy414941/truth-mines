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

variable (b : ℝ) (hb : |b| < 1) (s : ℕ)

theorem small {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : X × Control s → Error s} (hr : ContDiffAt ℝ 1 R 0) (h₀ : R 0 = 0)
    (hA : ∀ u, (fderiv ℝ R 0 (0,u,0)).1 = subextremalQShearCLM b hb (s+2) u)
    (hB : ∀ v, fderiv ℝ R 0 (0,0,v) = (0,subextremalPSubCLM b hb s v))
    {S : Set (X × Control s)} (hS : S ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 (0 : X), ∃ q : Control s, (p,q) ∈ S ∧ R (p,q) = 0 := by
  let _ : NormedAddCommGroup (FirstControl s) := inferInstance
  let _ : NormedAddCommGroup (SecondControl s) := inferInstance
  let _ : NormedAddCommGroup (FirstError s) := inferInstance
  let _ : NormedAddCommGroup (SecondError s) := inferInstance
  exact solve (E := FirstControl s) (F := SecondControl s) (Y := FirstError s) (Z := SecondError s)
    (firstMomentEquiv b hb (s+2)) (secondMomentEquiv b hb s) hr h₀ hA hB hS

end TruthMines.SubextremalKerrHorizonGluing.Correction
