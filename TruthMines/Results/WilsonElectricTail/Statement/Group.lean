module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- The Haar variable used on each oriented bond. -/
abbrev G := ↥(SUN 2)

abbrev dg := sunHaar 2

abbrev χ := spinCharacter

abbrev W := wilsonPlaquetteKernel

end TruthMines.Results.WilsonElectricTail
