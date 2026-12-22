module

public import TruthMines.Core.MeasureTheory.GaugeTheory.IrreducibleSpinNetworkBasis
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinNetworks

/-!
# The irreducible spin-network basis on a Wilson spatial slice

The Gauss-fixed Haar space and its projection are the established Wilson
ones. This is the exact special-unitary application of the finite-graph
Hilbert basis, including periodic links and loops.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

open WilsonTransfer

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

abbrev WilsonIrreducibleSpinIndex (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N : ℕ) :=
  IrreducibleSpinIndex (G := SUN N) (sliceGraphSource (S := S)) sliceGraphTarget

def wilsonIrreducibleSpinBasis :
    HilbertBasis (WilsonIrreducibleSpinIndex S N) ℂ (gaugeFixed (S := S) (N := N)) :=
  graphGaugeFixed_eq_WilsonGaugeFixed (S := S) (N := N) ▸
    irreducibleSpinNetworkHilbertBasis (sunHaar N) (sliceGraphSource (S := S)) (sliceGraphTarget (S := S))
      (sunUnitaryInclusion N) (continuous_sunUnitaryInclusion N) (injective_sunUnitaryInclusion N)

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
