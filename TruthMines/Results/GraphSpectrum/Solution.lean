module

public import TruthMines.Results.GraphSpectrum.Statement
import TruthMines.Results.GraphSpectrum.Maximum

/-!
# Proofs for the greatest point of the infinite graph spectrum
-/

noncomputable section

namespace TruthMines.Results.GraphSpectrum

/-- A right adjoint to restriction. In particular every finite point
has a pointwise greatest extension, given by a single formula. -/
public theorem greatest_extension : Claim.greatest_extension := by
  intro f hf
  refine ⟨hf.upper_spectral, fun _ g => hf.upper_eq g, ?_⟩
  intro F hF
  constructor
  · exact fun h G g => (h G g.eligible).trans_eq (hf.upper_eq g)
  · intro h G g
    exact Spectral.le_upper g fun T t p => (hF.mono g t.eligible p).trans (h T t)

/-- **Remark 4.6.** The pointwise maximum belongs to the spectrum.
The witness `upper frac` works simultaneously at every eligible graph. -/
public theorem spectrum_maximum : Claim.spectrum_maximum := by
  obtain ⟨spec, _, adj⟩ := greatest_extension finite_spectral
  refine ⟨spec, fun G g => ⟨upper_frac_eq g, ⟨upper frac, spec, rfl⟩, ?_⟩⟩
  rintro _ ⟨F, hF, rfl⟩
  exact (adj F hF).mpr (fun _ s => hF.finite.le_frac s) G g

end TruthMines.Results.GraphSpectrum
