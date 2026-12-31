module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Definitions

/-!
# Statements for the greatest point of the infinite graph spectrum

The shared distinguishability graph model and spectral operations are defined in Core.
The two result claims below are unchanged.
-/

@[expose] public noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum

namespace TruthMines.Results.GraphSpectrum

/-- A right adjoint to restriction. In particular every finite point
has a pointwise greatest extension, given by a single formula. -/
def Claim.greatest_extension : Prop :=
  ∀ {f : Graph → ℝ}, Spectral Graph.Small f →
    Spectral Graph.Eligible (upper f) ∧
    (∀ G : Graph, G.Small → upper f G = f G) ∧
    ∀ F : Graph → ℝ, Spectral Graph.Eligible F →
      ((∀ G : Graph, G.Eligible → F G ≤ upper f G) ↔
       (∀ G : Graph, G.Small → F G ≤ f G))

/-- **Remark 4.6.** The pointwise maximum belongs to the spectrum.
The witness `upper frac` works simultaneously at every eligible graph. -/
def Claim.spectrum_maximum : Prop :=
  Spectral Graph.Eligible (upper frac) ∧
  ∀ G : Graph, G.Eligible → upper frac G = frac G ∧ IsGreatest (values G) (upper frac G)

end TruthMines.Results.GraphSpectrum
