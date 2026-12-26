module

public import TruthMines.Results.ErgoregionCurrents.Statement.Perry

/-! A local divergence obstruction for smooth five-dimensional rigidity.
The pointwise sign is tested on formal stationary vacuum jets, with a
spacelike Killing value. Sharpness needs just one zero above each tested
Myers–Perry first jet. In particular no choice of its actual higher
derivatives could avoid the obstruction. -/
@[expose] public noncomputable section
namespace TruthMines.Results.ErgoregionCurrents

def Current.sharp (J : Current) (s : ℝ) (O : Set Two) : Prop :=
  ∀ F ∈ O, skew F → fromPerry s F → ∃ C Y, Jet s F C Y ∧ J.div s F C Y = 0

/-- No curvature dependence survives the local sign test. Sharpness
then forces zero divergence on a nonempty open patch of first jets.
If the flat value extends real analytically in the alternating data,
vanishing propagates across the connected test domain. Analyticity of
the spacetime is never required. -/
def Claim.ergoregionObstruction : Prop :=
  ∀ s : ℝ, 0 < s →
    (∃ F ∈ perryPatch s, skew F) ∧
    ∀ (J : Current) (O : Set Two), IsOpen O →
      (∀ F ∈ O, skew F → J.regular s F ∧ J.nonnegative s F) →
      (∀ F ∈ O, skew F → ∀ C Y, Jet s F C Y → J.div s F C Y = J.div s F 0 0) ∧
      (J.sharp s O →
        (∀ F ∈ O ∩ perryPatch s, skew F → ∀ C Y, Jet s F C Y → J.div s F C Y = 0) ∧
        (IsPreconnected O → (∃ F ∈ O ∩ perryPatch s, skew F) →
          AnalyticOnNhd ℝ (fun G => J.div s (altPart G) 0 0) O →
          ∀ F ∈ O, skew F → ∀ C Y, Jet s F C Y → J.div s F C Y = 0))

end TruthMines.Results.ErgoregionCurrents
