module

public import TruthMines.Results.GraphSpectrum.Statement
import TruthMines.Core.Combinatorics.GraphSpectrum.Maximum

/-!
# Proofs for the greatest point of the infinite graph spectrum
-/

noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum

namespace TruthMines.Results.GraphSpectrum

/-- A right adjoint to restriction, including the existence of a greatest extension. -/
public theorem greatest_extension : Claim.greatest_extension := by
  intro f hf
  exact ⟨hf.upper_spectral, fun _ g => hf.upper_eq g, hf.upper_adjunction⟩

/-- Remark 4.6: the same point attains all maxima simultaneously. -/
public theorem spectrum_maximum : Claim.spectrum_maximum :=
  TruthMines.Core.Combinatorics.GraphSpectrum.spectrum_maximum

end TruthMines.Results.GraphSpectrum
