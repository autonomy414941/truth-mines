/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Hankel
import TruthMines.Results.TripleProductFiberObstruction.Symbol
import TruthMines.Results.TripleProductFiberObstruction.Inversion
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The generator is realized unitarily

Use counting measure on the angular characters and Haar on the two
unramified coordinates. No conductor cutoff is used.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory

public theorem hankel_exists (D : InducingData) : HasHankel D := by
  intro I _ _ _ _ χ hχ μ hμ ν
  have hν : MeasurePreserving Inv.inv ν ν :=
    (Measure.measurePreserving_inv (Measure.count : Measure I)).prod
      (Measure.measurePreserving_inv (Measure.haar : Measure (Circle × Circle)))
  have hn (p : Label) (y : Mellin I) : ‖symbol D χ p y‖ = 1 :=
    multiplier_norm D _ _ _ _ _ (hχ y.1)
  obtain ⟨T,hT⟩ := hankel_isometry hμ hν (symbol D χ)
    (fun p => (symbol_measurable D χ p).aestronglyMeasurable) hn (symbol_continuous D χ)
  refine ⟨T,?_,hT⟩
  exact Generator.hankel _ (fun s y => unramChar ground (s.2.1 * y.2.2))
    (fun s y => unramChar ground (s.2.2 * y.2.2)) (fun _ y => χ y.1 * unramChar ground y.2.1)
    Inv.inv hν.quasiMeasurePreserving hT

end TruthMines.Results.TripleProductFiberObstruction
