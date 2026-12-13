/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.OneDimDirichletSpectrum.RayRealization

/-!
# Registered Frontier Questions and Settled Theorems: The One-Dimensional Dirichlet Spectrum

Registers the settled lower bound `μ ≥ 6011 / 1000 = 6.011` on the ray-origin constant
`μ = inf { R : [R, +∞) ⊆ 𝒟 }` of the one-dimensional Dirichlet spectrum `𝒟`, proved via the
explicit open spectral gap `𝒟 ∩ (6008 / 1000, 6011 / 1000) = ∅` together with a supporting
nonemptiness proof for `{ R : ℝ | [R, +∞) ⊆ 𝒟 }` (improving the best-known lower bound
`μ ≥ (381780528649 + 35642709 √21) / 64088662090 ≈ 5.959656...` of Maksim Lavrov,
`arXiv:2610.03787v1`, October 2026), alongside the open frontier question on the existence of open
gaps in `𝒟` above `7`.
-/

set_option autoImplicit false

namespace TruthMines.OneDimDirichletSpectrum

/-! ## Settled questions -/

/-- **Open Spectral Gap `(6.008, 6.011)` and Improved Lower Bound `μ ≥ 6.011` on the Origin
of the Ray in the One-Dimensional Dirichlet Spectrum**
(improving Maksim Lavrov `arXiv:2610.03787v1`, October 2026, `μ ≥ 5.959656...`):
1. The open interval `(6008 / 1000, 6011 / 1000)` is disjoint from the one-dimensional Dirichlet
   spectrum `𝒟 = { d(α) ∈ ℝ | α ∈ ℝ \ ℚ }`;
2. The ray-origin defining set `{ R : ℝ | [R, +∞) ⊆ 𝒟 }` is nonempty (so `sInf` is non-vacuous);
3. Consequently, the ray-origin constant `μ = dirichletRayOrigin` satisfies `6011 / 1000 ≤ μ`. -/
@[open_question, search_keys "one-dimensional Dirichlet spectrum" "origin of the ray" "Lavrov 2610.03787" "6.011"]
def OneDimDirichletSpectrumGapAndRayOrigin6011 : Prop :=
  dirichletSpectrum ∩ Set.Ioo (6008 / 1000 : ℝ) (6011 / 1000 : ℝ) = ∅ ∧
    { R : ℝ | Set.Ici R ⊆ dirichletSpectrum }.Nonempty ∧
    (6011 / 1000 : ℝ) ≤ dirichletRayOrigin

theorem oneDimDirichletSpectrumGapAndRayOrigin6011_proved :
    OneDimDirichletSpectrumGapAndRayOrigin6011 :=
  ⟨dirichletSpectrum_inter_Ioo_empty,
    dirichletRaySet_nonempty,
    dirichletRayOrigin_ge_6011⟩

/-! ## Open frontier questions -/

/-- **Open Gaps Above `7` in the One-Dimensional Dirichlet Spectrum**
(motivated by Diviš–Novák, Ivanov, and Lavrov `arXiv:2610.03787v1`):
Does there exist a nonempty open interval `(a, b)` with `7 ≤ a < b` disjoint from the
one-dimensional Dirichlet spectrum `𝒟` (equivalently pushing the ray-origin constant `μ` strictly
above `7`, toward Lavrov's upper bound `(448875 + 1611 √67773) / 46982 ≈ 18.4809...`)? -/
@[open_question, search_keys "one-dimensional Dirichlet spectrum" "origin of the ray" "Lavrov 2610.03787" "gaps above 7"]
def OneDimDirichletSpectrumGapAboveSevenQuestion : Prop :=
  ∃ a b : ℝ, 7 ≤ a ∧ a < b ∧ dirichletSpectrum ∩ Set.Ioo a b = ∅

end TruthMines.OneDimDirichletSpectrum
