module

public import TruthMines.Results.MorreyAnisotropicDM.Statement

/-!
# Problem Statements: Morrey Quasiconvexity Equivalence for Right-`C₄`-Anisotropic
Dacorogna–Marcellini Energies on `ℝ^{2×2}`

Statement skeleton for early feedback (work in progress; the proofs in `Solution.lean` are not yet
written).

For real parameters `γ, α` let
`c4DM γ α X = ‖X‖_F⁴ - 2 γ ‖X‖_F² det X + α ((|X e₁|² - |X e₂|²)² - 4 (X e₁ · X e₂)²)`.
The energy is frame-indifferent (`c4DM γ α (Q X) = c4DM γ α X` for `Q ∈ SO(2)`) and invariant under
right multiplication by the rotation by `π / 2`; right multiplication by the rotation by `π / 4`
maps `α` to `-α`.  For `α ≠ 0` it breaks right `SO(2)` invariance down to `C₄`, so it is neither
`SO(2) × SO(2)`-invariant nor invariant under the simultaneous conjugation `X ↦ Q X Qᵀ` used in
`TruthMines.Results.MorreyAnisotropicDM`.  At `α = 0` it is the classical Dacorogna–Marcellini
energy, settled in [Bruno and Pasqualotto (`arXiv:2608.06367`, Theorem 1)](https://arxiv.org/abs/2608.06367).

The rank-one convexity region is `|γ| ≤ 2 / √3`, `|α| ≤ alphaPlus γ`.  With `s = √3 |γ|`, its
boundary consists of the conic arc `12 α² + 8 α + γ² = 4` for `s ≤ √7 - 1` and of the genus-one
arc `12 α² (s - 1) = (2 - s) (s² + 3 s - 6)` for `√7 - 1 ≤ s ≤ 2`.
-/

@[expose] public section

open Matrix

namespace TruthMines.Results.MorreyC4AnisotropicDM

open TruthMines.Results.MorreyAnisotropicDM

/-- The right-`C₄`-anisotropic quartic
`(|X e₁|² - |X e₂|²)² - 4 (X e₁ · X e₂)²`, where `X e₁ = (X₀₀, X₁₀)` and `X e₂ = (X₀₁, X₁₁)` are
the columns of `X`. -/
def c4Aniso (X : Mat2) : ℝ :=
  (X 0 0 ^ 2 + X 1 0 ^ 2 - X 0 1 ^ 2 - X 1 1 ^ 2) ^ 2 - 4 * (X 0 0 * X 0 1 + X 1 0 * X 1 1) ^ 2

/-- The two-parameter right-`C₄`-anisotropic Dacorogna–Marcellini quartic energy
`‖X‖_F⁴ - 2 γ ‖X‖_F² det X + α c4Aniso X`. -/
def c4DM (γ α : ℝ) (X : Mat2) : ℝ :=
  frobNormSq X ^ 2 - 2 * γ * frobNormSq X * X.det + α * c4Aniso X

/-- The upper boundary `α = alphaPlus γ` of the rank-one convexity region (meaningful for
`|γ| ≤ 2 / √3`): with `s = √3 |γ|`, `(√(16 - 3 γ²) - 2) / 6` for `s ≤ √7 - 1`, and
`√((2 - s) (s² + 3 s - 6) / (3 (s - 1))) / 2` for `√7 - 1 ≤ s ≤ 2`. -/
noncomputable def alphaPlus (γ : ℝ) : ℝ :=
  if Real.sqrt 3 * |γ| ≤ Real.sqrt 7 - 1 then (Real.sqrt (16 - 3 * γ ^ 2) - 2) / 6
  else
    Real.sqrt ((2 - Real.sqrt 3 * |γ|) * ((Real.sqrt 3 * |γ|) ^ 2 + 3 * (Real.sqrt 3 * |γ|) - 6) /
      (3 * (Real.sqrt 3 * |γ| - 1))) / 2

/-- The explicit parameter region `|γ| ≤ 2 / √3`, `|α| ≤ alphaPlus γ`. -/
def Region (γ α : ℝ) : Prop :=
  |γ| ≤ 2 / Real.sqrt 3 ∧ |α| ≤ alphaPlus γ

namespace Claim

/-- Sharp characterization of rank-one convexity for `c4DM γ α`. -/
def rankOneConvex_c4DM_iff : Prop :=
  ∀ γ α : ℝ, RankOneConvex (c4DM γ α) ↔ Region γ α

/-- Sharp characterization of Morrey quasiconvexity for `c4DM γ α`. -/
def quasiconvex_c4DM_iff : Prop :=
  ∀ γ α : ℝ, Quasiconvex (c4DM γ α) ↔ Region γ α

/-- Morrey quasiconvexity `↔` rank-one convexity for every `c4DM γ α`. -/
def quasiconvex_c4DM_iff_rankOneConvex : Prop :=
  ∀ γ α : ℝ, Quasiconvex (c4DM γ α) ↔ RankOneConvex (c4DM γ α)

/-- On the part `1 < γ < 2 / √3` of the genus-one boundary arc, the boundary energy is
quasiconvex and rank-one convex but not polyconvex. -/
def quasiconvex_not_polyconvex_on_genus_one_arc : Prop :=
  ∀ γ : ℝ, 1 < γ → γ < 2 / Real.sqrt 3 →
    Quasiconvex (c4DM γ (alphaPlus γ)) ∧ RankOneConvex (c4DM γ (alphaPlus γ)) ∧
      ¬ Polyconvex (c4DM γ (alphaPlus γ))

end Claim

end TruthMines.Results.MorreyC4AnisotropicDM
