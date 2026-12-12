/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.WeierstrassGapFormalDiscHeights.WeierstrassSemigroupFiltration
import TruthMines.WeierstrassGapFormalDiscHeights.EllipticFormalDiscHeightBounds

/-!
# Named Questions and Frontier for Positive-Genus Weierstrass-Gap Formal-Disc Heights

This module registers the pure-kernel settled theorems, all-genus singular-cusp obstruction,
coordinate-free smooth elliptic height lower bounds, and Frey–Hellegouarch $abc$ reduction for
the positive-genus (`g ≥ 1`) formal-disc subalgebra height predicates (`MilnorWood.IsPointedCurve`,
`MilnorWood.IsDisc`, `MilnorWood.HeightLe`) in Levent Alpöge's December 2026 release
(`SharpMordellConjecture.lean`, lines 44–65), together with the remaining higher-genus (`g ≥ 2`)
smooth pointed-curve open frontier questions.
-/

set_option autoImplicit false

namespace TruthMines.WeierstrassGapFormalDiscHeights

open scoped LaurentSeries NumberField
open Height Module NumberField

/-! ## Settled questions -/

/-- **Weierstrass Numerical-Semigroup Non-Gap Bound, Algebraic Riemann–Roch Filtration, and
Nonarchimedean `[2g, 4g] → [2g, ∞)` Propagation (`SharpMordellConjecture.lean` lines 44–51)**:
(1) for every field `F`, genus `g : ℕ`, and `A : Subalgebra F F⸨X⸩` satisfying
`IsWeierstrassPointedSubalgebra g A`, every `k ≥ 2g` is a Weierstrass non-gap and the pole
filtration satisfies `Module.finrank F (poleFiltration A k) = k + 1 - g` for all `k ≥ 2g` without
geometric Riemann–Roch; and
(2) for every `g ≥ 1` and every nonarchimedean absolute value `v` on `E / F`, Alpöge's finite test
window `Set.Icc (2 * g) (4 * g)` in `FormalIsDisc g v ι μ` propagates monic unit-coefficient polar
witnesses automatically to all pole orders `k ≥ 2g`. -/
@[open_question, search_keys "Weierstrass semigroup" "algebraic Riemann-Roch" "formal disc height" "SharpMordellConjecture" "numerical semigroup largest gap" "Alpoge"]
def WeierstrassFiltrationAndNonarchimedeanPropagation : Prop :=
  (∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩),
    IsWeierstrassPointedSubalgebra g A →
      ∀ k : ℕ, 2 * g ≤ k →
        k ∉ weierstrassGapSet A ∧
          Module.finrank F (poleFiltration A k) = k + 1 - g) ∧
  (∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ), 1 ≤ g →
    ∀ (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue E ℝ),
      IsNonarchimedean v →
        ∀ (ι : A →ₐ[F] E⸨X⸩) (μ : E),
          FormalIsDisc g v ι μ →
            ∀ k : ℕ, 2 * g ≤ k →
              ∃ f ∈ Submodule.span E (Set.range ι),
                f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n : ℤ, v (f.coeff n) ≤ 1)

/-- Unconditional proof of `WeierstrassFiltrationAndNonarchimedeanPropagation`. -/
theorem weierstrassFiltrationAndNonarchimedeanPropagation_proved :
    WeierstrassFiltrationAndNonarchimedeanPropagation := by
  refine ⟨fun F _ g A hA k hk =>
    ⟨weierstrass_nongap_of_two_mul_genus_le hA.2 hk, finrank_poleFiltration_eq hA hk⟩, ?_⟩
  intro F E _ _ _ g hg A v hna ι μ hdisc k hk
  exact formalIsDisc_nonarchimedean_all_poles_ge hg hna hdisc hk

/-- **All-Genus Singular $g$-Cusp Obstruction on `MilnorWood.HeightLe` (`g ≥ 1`)**:
at every positive genus `g ≥ 1` and over every number field `F`, the singular `g`-cusp subalgebra
`cuspSubalgebra F g = F[X^{-(g+1)}, X^{-(g+2)}, ...]` satisfies pole nonpositivity and exact gap
count `g` (`IsWeierstrassPointedSubalgebra g`), yet satisfies `FormalHeightLe g (cuspSubalgebra F g) h`
(`MilnorWood.HeightLe g`) for every real `h : ℝ` (`¬ BddBelow`), proving `Algebra.Smooth F A`
cannot be dropped from `MilnorWood.IsPointedCurve g A` if `MilnorWood.HeightLe g A` is to admit any
finite lower bound. -/
@[open_question, search_keys "MilnorWood.HeightLe" "MilnorWood.IsPointedCurve" "singular cusp obstruction" "Algebra.Smooth necessity" "Weierstrass gap formal disc" "Alpoge"]
def AllGenusSingularCuspFormalHeightCollapse : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 1 ≤ g →
    IsWeierstrassPointedSubalgebra g (cuspSubalgebra F g) ∧
      (∀ h : ℝ, FormalHeightLe g (cuspSubalgebra F g) h) ∧
      ¬ BddBelow {h : ℝ | FormalHeightLe g (cuspSubalgebra F g) h}

/-- Unconditional proof of `AllGenusSingularCuspFormalHeightCollapse`. -/
theorem allGenusSingularCuspFormalHeightCollapse_proved :
    AllGenusSingularCuspFormalHeightCollapse :=
  fun F _ _ g hg =>
    ⟨cuspSubalgebra_isWeierstrassPointedSubalgebra F g,
      cuspSubalgebra_formalHeightLe_all hg,
      cuspSubalgebra_not_bddBelow_formalHeightLe F hg⟩

/-- **Curve-Uniform & Rational $j$-Invariant Smooth Elliptic Formal-Disc Lower Bounds across All
`MilnorWood.HeightLe 1` Witnesses, and Non-Weakening Frey–Hellegouarch $abc$ Reduction**:
(1) for every number field `F` and every smooth Weierstrass elliptic subalgebra
`ellipticSubalgebra a₄ a₆ ⊂ F⸨X⸩` (`shortDisc a₄ a₆ ≠ 0`), across **every** witness allowed by
`FormalHeightLe 1` (`MilnorWood.HeightLe 1`) — arbitrary finite extensions `E / F` and
independently chosen `F`-algebra formal-disc embeddings `ι_v` at each infinite and finite place —
`h` satisfies the curve-uniform lower bound `-(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12) ≤ h`
(hence `BddBelow`);
(2) over `ℚ`, Bézout-ultrametric base-change cancellation eliminates `[E : ℚ]` to give
`Height.logHeight₁ (shortJInvariant a₄ a₆) / 12 - Real.log ellipticArchCap / 12 ≤ h`; and
(3) instantiating on the Frey–Hellegouarch curve of any coprime nonzero triple `a, b, a + b ∈ ℤ`
yields `(1 / 2) * Real.log (max |a| (max |b| |a + b|)) - (Real.log ellipticArchCap + Real.log 27) / 12 ≤ h`. -/
@[open_question, search_keys "elliptic formal disc height" "j-invariant Weil height lower bound" "Frey-Hellegouarch curve" "MilnorWood.HeightLe" "abc conjecture reduction" "Alpoge"]
def SmoothEllipticFormalDiscHeightAndFreyReduction : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (a₄ a₆ : F),
    shortDisc a₄ a₆ ≠ 0 →
      BddBelow {h : ℝ | FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h} ∧
        ∀ h : ℝ, FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h →
          -(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12) ≤ h) ∧
  (∀ (a₄ a₆ : ℚ), shortDisc a₄ a₆ ≠ 0 →
    ∀ h : ℝ, FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h →
      Height.logHeight₁ (shortJInvariant a₄ a₆) / 12 - Real.log ellipticArchCap / 12 ≤ h) ∧
  (∀ (a b : ℤ), a ≠ 0 → b ≠ 0 → a + b ≠ 0 → Int.gcd a b = 1 →
    ∀ h : ℝ, FormalHeightLe 1 (ellipticSubalgebra (freyA₄ a b) (freyA₆ a b)) h →
      (1 / 2 : ℝ) * Real.log (max a.natAbs (max b.natAbs (a + b).natAbs) : ℕ) -
        (Real.log ellipticArchCap + Real.log 27) / 12 ≤ h)

/-- Unconditional proof of `SmoothEllipticFormalDiscHeightAndFreyReduction`. -/
theorem smoothEllipticFormalDiscHeightAndFreyReduction_proved :
    SmoothEllipticFormalDiscHeightAndFreyReduction :=
  ⟨fun _ _ _ _ _ hΔ =>
    ⟨elliptic_bddBelow_formalHeightLe_one hΔ,
      fun _ hH => (elliptic_formalHeightLe_one_lower_bound hΔ hH).2⟩,
   fun _ _ hΔ _ hH => elliptic_rat_formalHeightLe_one_ge_jInvariant_height hΔ hH,
   fun _ _ ha hb hab hcop _ hH =>
    freyElliptic_formalHeightLe_one_ge_abc_height ha hb hab hcop hH⟩

/-! ## Open frontier questions -/

/-- **Open Frontier Question — Higher-Genus (`g ≥ 2`) Smooth Pointed-Curve Formal-Disc Lower Bound**:
for every genus `g ≥ 2`, every number field `F`, and every smooth pointed curve subalgebra
`A : Subalgebra F F⸨X⸩` satisfying `Algebra.Smooth F A` and `IsWeierstrassPointedSubalgebra g A`
(i.e. `MilnorWood.IsPointedCurve g A`), is `{h : ℝ | FormalHeightLe g A h}` bounded below uniformly
across all finite extensions `E / F` and independently chosen place-by-place embeddings `ι_v`? -/
@[open_question, search_keys "higher genus formal disc height" "MilnorWood.IsPointedCurve" "Arakelov Weierstrass point height" "hyperelliptic formal disc" "effective Mordell conjecture" "Alpoge"]
def HigherGenusSmoothFormalDiscHeightLowerBound : Prop :=
  ∀ (g : ℕ), 2 ≤ g →
    ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩),
      Algebra.Smooth F A → IsWeierstrassPointedSubalgebra g A →
        BddBelow {h : ℝ | FormalHeightLe g A h}

end TruthMines.WeierstrassGapFormalDiscHeights
