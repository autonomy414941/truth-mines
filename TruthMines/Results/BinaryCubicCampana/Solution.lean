module

public import TruthMines.Results.BinaryCubicCampana.Statement
import TruthMines.Results.BinaryCubicCampana.Asymptotic

/-!
# Proofs for Squareful Values of Separable Binary Cubic Forms
-/

namespace TruthMines.Results.BinaryCubicCampana

private lemma constant_eq (F : _root_.BinaryCubicCampana.BinaryCubic) :
    constant F = _root_.BinaryCubicCampana.constant F := by
  unfold constant
  by_cases hF : F.Separable
  · simp only [hF, ↓reduceIte]
    exact (_root_.BinaryCubicCampana.asymptotic hF).limUnder_eq
  · simp only [hF, ↓reduceIte]
    exact (_root_.BinaryCubicCampana.constant_eq_zero_of_not_separable hF).symm

/-- Nonnegativity of `constant F`. -/
public theorem constant_nonneg : Claim.constant_nonneg := by
  intro F
  rw [constant_eq F]
  exact _root_.BinaryCubicCampana.constant_nonneg F

/-- Power-saving counting formula for squareful values of separable binary cubic forms. -/
public theorem power_saving : Claim.power_saving := by
  intro F hF
  rw [constant_eq F]
  exact _root_.BinaryCubicCampana.power_saving hF

/-- Normalized limit for squareful values of separable binary cubic forms. -/
public theorem asymptotic : Claim.asymptotic := by
  intro F hF
  rw [constant_eq F]
  exact _root_.BinaryCubicCampana.asymptotic hF

/-- Positivity criterion for `constant F`. -/
public theorem constant_pos_iff : Claim.constant_pos_iff := by
  intro F hF
  rw [constant_eq F]
  exact _root_.BinaryCubicCampana.constant_pos_iff hF

end TruthMines.Results.BinaryCubicCampana
