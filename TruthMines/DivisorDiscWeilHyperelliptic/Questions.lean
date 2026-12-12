/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Squarefree.Basic
import TruthMines.Frontier
import TruthMines.DivisorDiscWeilHyperelliptic.DivisorDiscMordellAndHyperelliptic
import TruthMines.DivisorDiscWeilHyperelliptic.EllipticWeilOfDiscs

/-!
# Named Questions and Frontier for Divisor Formal-Disc Heights, All-Genus Hyperelliptic Gap Subalgebras, and `WeilOfDiscs`

This module registers the pure-kernel settled theorems, all-genus hyperelliptic Picard formal-disc
construction, smooth-point vs. singular-origin dichotomy, unconditional positive-genus
`WeilOfDiscs` point-height lower bound, and Northcott finiteness theorem for the marked/divisor
formal-disc height predicates (`MilnorWood.diffHeight`, `IsMarkedDisc`, `MarkedHeightLe`,
`IsDivisorDisc`, `DivisorHeightLe`, and `SmoothCurve.Pair.DiscLe` / `WeilOfDiscs`) in Levent
Alpöge's December 2026 release (`SharpMordellConjecture.lean`, lines 27, 144–198, and 638–651),
together with the higher-genus (`g ≥ 2`) smooth hyperelliptic `WeilOfDiscs` open frontier question.
-/

set_option autoImplicit false

namespace TruthMines.DivisorDiscWeilHyperelliptic

open scoped LaurentSeries Matrix NumberField Polynomial
open Height Module NumberField

/-! ## Settled questions -/

/-- **Tuple `diffHeight` Collapse (`d ≤ 1`) and `F`-Rational Character-Ideal Equivalence
(`SharpMordellConjecture.lean` lines 27, 144–193, 638–642)**:
(1) whenever `d ≤ 1`, `alpogeDiffHeight y = 0` identically (so in Clause 1 of
`SmoothCurve.Pair.DiscLe`, which is guarded by `P.IsPolynomial u f` — requiring genus `0` and
holding vacuously on positive-genus curves — the `diffHeight` bound reduces to `0 ≤ h` whenever
`P.IsPolynomial u f` is inhabited);
and
(2) for every `F`-algebra character `φ : A →ₐ[F] F` on a non-constant Laurent subalgebra
`A ⊂ F⸨X⸩`, `characterIdeal φ` is non-zero, radical, and of codimension `1` over `F`, and
`FormalDivisorHeightLe g (characterIdeal φ) h` is unconditionally equivalent to
`FormalMarkedHeightLe g ![φ] h`. -/
@[open_question, search_keys "MilnorWood.DivisorHeightLe" "MilnorWood.diffHeight" "SmoothCurve.Pair.DiscLe" "character ideal equivalence" "SharpMordellConjecture" "Alpoge"]
def MordellDiffHeightCollapseAndCharacterIdealEquivalence : Prop :=
  (∀ (F : Type) [Field F] [Height.AdmissibleAbsValues F] (d : ℕ),
    d ≤ 1 → ∀ y : Fin d → F, alpogeDiffHeight y = 0) ∧
  (∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (φ : A →ₐ[F] F),
    (∃ u ∈ A, u.order < 0) →
      characterIdeal φ ≠ ⊥ ∧
        (characterIdeal φ).IsRadical ∧
        Module.finrank F (A ⧸ characterIdeal φ) = 1 ∧
        ∀ h : ℝ,
          (FormalDivisorHeightLe g (characterIdeal φ) h ↔ FormalMarkedHeightLe g ![φ] h))

/-- Unconditional proof of `MordellDiffHeightCollapseAndCharacterIdealEquivalence`. -/
theorem mordellDiffHeightCollapseAndCharacterIdealEquivalence_proved :
    MordellDiffHeightCollapseAndCharacterIdealEquivalence := by
  refine ⟨fun _ _ _ _ hd y => alpogeDiffHeight_eq_zero_of_le_one hd y, ?_⟩
  intro _ _ g _ φ hnc
  obtain ⟨hne, hrad, hdim⟩ := characterIdeal_ne_bot_isRadical_finrank_one φ hnc
  exact ⟨hne, hrad, hdim,
    formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe g φ hnc⟩

/-- **All-Genus Odd-Degree Hyperelliptic Picard Formal-Disc Subalgebras and Singular-Origin vs.
Smooth-Point Dichotomy on `DivisorHeightLe`**:
(1) for every field `F`, genus `g : ℕ`, and coefficient tuple `a : Fin (2 * g + 1) → F`, Picard
iteration constructs `hyperellipticSubalgebra g a ⊂ F⸨X⸩` solving
`y_hyp^2 = x_hyp^(2g+1) + ∑_{j < 2g+1} a_j x_hyp^j` with exact hyperelliptic Weierstrass gap set
`{1, 3, ..., 2g - 1}` (`IsWeierstrassPointedSubalgebra g`);
(2) for every `g ≥ 1` and number field `F`, at the singular origin `(0, 0)` of `y^2 = x^(2g+1)`,
`FormalDivisorHeightLe g` holds for every real `h : ℝ` (`¬ BddBelow`); whereas
(3) on the **same** singular cuspidal cubic `y^2 = x^3` (`g = 1, a = 0`), at **every** non-singular
affine point `(x₀, y₀)` (`x₀ ≠ 0`), `{h : ℝ | FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h}`
is bounded below (`BddBelow`). -/
@[open_question, search_keys "hyperelliptic Weierstrass gap set" "Picard formal disc" "cuspidal cubic smooth point dichotomy" "MilnorWood.DivisorHeightLe" "singular origin lower bound failure" "Alpoge"]
def AllGenusHyperellipticPicardAndSingularDivisorDichotomy : Prop :=
  (∀ (F : Type) [Field F] (g : ℕ) (a : Fin (2 * g + 1) → F),
    (hyperellipticY g a) ^ 2 =
        Polynomial.aeval (hyperellipticX g a) (hyperellipticPoly g a) ∧
      weierstrassGapSet (hyperellipticSubalgebra g a) =
        (fun i : Fin g => 2 * (i : ℕ) + 1) '' Set.univ ∧
      IsWeierstrassPointedSubalgebra g (hyperellipticSubalgebra g a)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 1 ≤ g →
    ¬ BddBelow {h : ℝ |
      FormalDivisorHeightLe g
        (characterIdeal
          (hyperellipticPointAlgHom (hyperellipticZero_origin_isPoint (F := F) g))) h}) ∧
  (∀ (F : Type) [Field F] [NumberField F] (x₀ y₀ : F)
    (hpt : y₀ ^ 2 = x₀ ^ 3 + (0 : F) * x₀ + (0 : F)),
    x₀ ≠ 0 → BddBelow {h : ℝ | FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h})

/-- Unconditional proof of `AllGenusHyperellipticPicardAndSingularDivisorDichotomy`. -/
theorem allGenusHyperellipticPicardAndSingularDivisorDichotomy_proved :
    AllGenusHyperellipticPicardAndSingularDivisorDichotomy :=
  ⟨fun _ _ g a =>
    ⟨hyperellipticY_sq_eq g a,
      weierstrassGapSet_hyperellipticSubalgebra g a,
      hyperellipticSubalgebra_isWeierstrassPointedSubalgebra g a⟩,
   fun F _ _ _ hg => hyperellipticZero_singularOrigin_not_bddBelow F hg,
   fun _ _ _ _ _ hpt hx₀ => cuspElliptic_smoothPoint_bddBelow hpt hx₀⟩

/-- **Positive-Genus `WeilOfDiscs` Point-Height Inequality and Northcott Finiteness of Rational
Points of Bounded Divisor Formal-Disc Height (`SharpMordellConjecture.lean` lines 638–651)**:
for every smooth rational elliptic curve `y^2 = x^3 + a₄ x + a₆` (`shortDisc a₄ a₆ ≠ 0`):
(1) every rational affine point `(x₀, y₀)` and every `h : ℝ` satisfying
`FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h` (across **all** finite number-field extensions
`E / ℚ` and **all** place-by-place formal-disc embeddings `ι_v`) satisfies the explicit
`WeilOfDiscs` bound
`(1 / 2) * Height.logHeight₁ x₀ ≤ h + Height.logHeight₁ (shortDisc a₄ a₆) / 12 + Real.log (10^24) / 12 + Real.log 12 / 2`;
and
(2) for every height budget `H : ℝ`, the set of rational affine points `(x₀, y₀) ∈ ℚ × ℚ` on the
curve satisfying `FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) H` is finite. -/
@[open_question, search_keys "WeilOfDiscs" "divisor formal disc height" "Weil height lower bound" "Northcott finiteness" "effective Mordell conjecture" "Alpoge"]
def PositiveGenusEllipticWeilOfDiscsAndNorthcottFiniteness : Prop :=
  (∀ (a₄ a₆ x₀ y₀ : ℚ), shortDisc a₄ a₆ ≠ 0 →
    ∀ (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) (h : ℝ),
      FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h →
        (1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤
          h + Height.logHeight₁ (shortDisc a₄ a₆) / 12 +
            Real.log ellipticArchCap / 12 + Real.log 12 / 2) ∧
  (∀ (a₄ a₆ : ℚ), shortDisc a₄ a₆ ≠ 0 →
    ∀ H : ℝ,
      {p : ℚ × ℚ | ∃ hpt : p.2 ^ 2 = p.1 ^ 3 + a₄ * p.1 + a₆,
        FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) H}.Finite)

/-- Unconditional proof of `PositiveGenusEllipticWeilOfDiscsAndNorthcottFiniteness`. -/
theorem positiveGenusEllipticWeilOfDiscsAndNorthcottFiniteness_proved :
    PositiveGenusEllipticWeilOfDiscsAndNorthcottFiniteness :=
  ⟨fun _ _ _ _ hΔ hpt _ hD => elliptic_rat_formalDivisorHeightLe_one_weilOfDiscs hΔ hpt hD,
   fun _ _ hΔ H => elliptic_rat_finite_points_of_formalDivisorHeightLe_le hΔ H⟩

/-! ## Open frontier questions -/

/-- **Open Frontier Question — Higher-Genus (`g ≥ 2`) Smooth Hyperelliptic `WeilOfDiscs` Bound**:
for every genus `g ≥ 2` and every coefficient tuple `a : Fin (2 * g + 1) → ℚ` such that
`hyperellipticPoly g a` is squarefree (`Squarefree (hyperellipticPoly g a)`), does there exist an
effective curve-dependent constant `c : ℝ` such that every rational affine point `(x₀, y₀) ∈ ℚ × ℚ`
satisfying `hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)` and every `h : ℝ` obey
`FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h → (1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤ h + c`
(thereby yielding Northcott finiteness of rational points of bounded `FormalDivisorHeightLe g` on
all smooth odd-degree hyperelliptic curves of genus `g ≥ 2`)? -/
@[open_question, search_keys "higher genus WeilOfDiscs" "hyperelliptic discriminant" "Faltings Mordell finiteness" "MilnorWood.DivisorHeightLe" "SharpMordellConjecture" "Alpoge"]
def HigherGenusHyperellipticWeilOfDiscsBound : Prop :=
  ∀ (g : ℕ), 2 ≤ g →
    ∀ (a : Fin (2 * g + 1) → ℚ), Squarefree (hyperellipticPoly g a) →
      ∃ c : ℝ, ∀ (x₀ y₀ : ℚ)
        (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)) (h : ℝ),
        FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h →
          (1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤ h + c

end TruthMines.DivisorDiscWeilHyperelliptic
