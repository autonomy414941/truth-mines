import TruthMines.Frontier
import TruthMines.PlanarSignUncertainty.PlanarUpperBoundCertificate

/-!
# Planar positive sign uncertainty

The degree-120 radial Laguerre–Gaussian witness proves the upper bound registered below.
Cohn and Gonçalves proved an upper bound of `0.756207` by rational arithmetic
(*Invent. Math.* 217 (2019), Table 2). NeuralCert refined it to `0.756206237`
(arXiv:2609.30296, Section III.1).
-/

set_option autoImplicit false

namespace TruthMines.PlanarSignUncertainty

/-- The two-dimensional positive sign uncertainty constant is at most `0.75525`. -/
@[open_question, search_keys "Bourgain-Clozel-Kahane sign uncertainty" "planar sign uncertainty constant" "A_+(2)" "Cohn-Goncalves Laguerre eigenfunctions" "3021/4000"]
def PlanarSignUncertaintyUpperBound : Prop :=
  planarSignUncertaintyPlus ≤ (3021 / 4000 : ℝ)

/-- Proof of `PlanarSignUncertaintyUpperBound` from `planarSignUncertaintyPlus_le`. -/
theorem planarSignUncertaintyUpperBound_proved : PlanarSignUncertaintyUpperBound :=
  planarSignUncertaintyPlus_le

end TruthMines.PlanarSignUncertainty
