import Mathlib.Analysis.Normed.Module.FiniteDimension
import TruthMines.QuadraticKreissPowerBounds.Defs
import TruthMines.QuadraticKreissPowerBounds.FirstPower

/-!
# Definitions for Arbitrary-Norm Kreiss Matrix Constants

Core definitions for the optimal finite-dimensional arbitrary-norm Kreiss matrix constant problem
of LeVeque–Trefethen (*BIT* 24, 1984, 584–591) and Spijker (*BIT* 31, 1991, 551–555):

- `normKreissMultiplier E` (`C_{‖·‖}(E)`): the supremum `sup_{𝒦(A) < ∞} M(A) / 𝒦(A)` of the
  power-growth-to-Kreiss-constant ratio over all bounded linear operators with finite Kreiss
  constant on a complex normed space `E`.
- `arbitraryNormKreissConstant d` (`C(d)`): the universal `d`-dimensional arbitrary-norm Kreiss
  constant `sup_{dim_ℂ E = d} C_{‖·‖}(E)`, ranging over all `d`-dimensional complex normed spaces
  `(E, ‖·‖)` in `Type`.
-/

set_option autoImplicit false

open scoped ENNReal
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.ArbitraryNormQuadraticKreiss

/-- The operator-norm Kreiss multiplier `C_{‖·‖}(E) = sup_{𝒦(A) < ∞} M(A) / 𝒦(A)` on a complex
normed space `E`. -/
noncomputable def normKreissMultiplier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℝ≥0∞ :=
  ⨆ (A : E →L[ℂ] E) (_ : kreissConstant A ≠ ⊤), powerSup A / kreissConstant A

/-- The universal `d`-dimensional arbitrary-norm Kreiss constant
`C(d) = sup_{dim_ℂ E = d} C_{‖·‖}(E)`, ranging over all `d`-dimensional complex normed spaces
`E : Type`. Spijker (1991) proved `C(d) ≤ e · d` (`2e ≈ 5.436564` for `d = 2`). -/
noncomputable def arbitraryNormKreissConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ (E : Type) (ng : NormedAddCommGroup E)
    (ns : @NormedSpace ℂ E _ ng.toSeminormedAddCommGroup)
    (_ : @FiniteDimensional ℂ E _ ng.toAddCommGroup ns.toModule)
    (_ : @Module.finrank ℂ E _ ng.toAddCommGroup.toAddCommMonoid ns.toModule = d),
    @normKreissMultiplier E ng ns

end TruthMines.ArbitraryNormQuadraticKreiss
