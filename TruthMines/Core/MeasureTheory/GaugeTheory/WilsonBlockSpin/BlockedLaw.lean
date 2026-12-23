module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.FourAxis

/-!
# Periodic straight holonomy projections at every depth

Compose the actual aligned straight-link projections on refinements of
the native Wilson lattice. These continuous maps are shared by the
projective probability and chessboard constructions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

noncomputable section

/-- Fine torus after `n` equal four-axis refinements. -/
@[reducible] def straightBlockTowerDim (b : ℕ) (L : Fin 4 → ℕ) : ℕ → Fin 4 → ℕ
  | 0 => L
  | n+1 => straightBlockFineDim b (straightBlockTowerDim b L n)

instance straightBlockTowerDim_neZero (b : ℕ) (L : Fin 4 → ℕ)
    [NeZero b] [∀ i, NeZero (L i)] (n : ℕ) (i : Fin 4) :
    NeZero (straightBlockTowerDim b L n i) := by
  induction n with
  | zero => exact inferInstanceAs (NeZero (L i))
  | succ n ih => exact ⟨mul_ne_zero (NeZero.ne b) ih.out⟩

/-- Iterated aligned holonomy decimation. No regeneration of a Gibbs
equilibrium at the intermediate scales is performed. -/
def straightBlockTower (N b : ℕ) (L : Fin 4 → ℕ) :
    (n : ℕ) → GaugeConfig N (straightBlockTowerDim b L n) → GaugeConfig N L
  | 0 => id
  | n+1 => straightBlockTower N b L n ∘ straightBlockConfig (L := straightBlockTowerDim b L n) b 0

theorem continuous_straightBlockTower (N b : ℕ) (L : Fin 4 → ℕ) (n : ℕ) :
    Continuous (straightBlockTower N b L n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp (continuous_straightBlockConfig b 0)


end

end TruthMines.Core.MeasureTheory.GaugeTheory

end
