# `TruthMines.PlaneGenusValuativeAndSchemeComparison`

Pure-kernel Lean 4 formalization advancing the `SmoothCurve.PlaneGenus` comparison clause in
Levent Alpöge's December 7, 2026 `EffectiveMordell.lean` (lines 1–123), directly addressing the
open target highlighted in PR #88: bridging the valuative Riemann–Roch plane-model predicate
`PlaneModel.HasLargeHeight G` and the `Scheme.{0}` Kähler-differential smooth-model predicate
`EffectiveMordell.HasModel G`, and proving `PlaneGenus` unconditionally across five infinite
families of plane curves over `AlgebraicNumbers`.

## Mathematical Overview & Architecture

In `EffectiveMordell.lean`, `EffectiveMordell.Statement` is the conjunction
`CurveHeights.Plane ∧ SmoothCurve.PlaneGenus`, where `SmoothCurve.PlaneGenus` asserts for every
`G : MvPolynomial (Fin 2) AlgebraicNumbers` (`PlaneGenusAt G`):

$$\operatorname{HasLargeHeight}(G) \iff \operatorname{HasModel}(G).$$

Here the two sides define genus through completely different mathematical mechanisms:

- **Valuative Riemann–Roch side (`PlaneModel.HasLargeHeight G`)**: `G` is irreducible and there
  exists a function-field realization `Ω` (`Algebra AlgebraicNumbers Ω`, `x, y ∈ Ω`, `x`
  transcendental, `AlgebraicNumbers⟮x, y⟯ = ⊤`, `G(x, y) = 0`) and `g ≥ 2` satisfying
  `PlaneModel.Genus Ω g`: there exists `N : ℤ` such that for every divisor `D : Place Ω →₀ ℤ` with
  `N ≤ D.degree`,
  `(finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1`.
- **`Scheme.{0}` Kähler-differential side (`EffectiveMordell.HasModel G`)**: `G` is irreducible
  and there exists a proper smooth geometrically integral `Scheme.{0}` curve `C : SmoothCurve AlgebraicNumbers`
  whose function field `C.field = C.X.functionField` realizes `G(x, y) = 0` (`x` transcendental,
  `AlgebraicNumbers⟮x, y⟯ = ⊤`) with `2 ≤ C.genus`, where
  `C.forms = ⨅ x : C.X, formsOn AlgebraicNumbers (localRing x) ≤ Ω[C.field⁄AlgebraicNumbers]` and
  `C.genus = finrank AlgebraicNumbers C.forms`.

### Module Summary

1. **`ValuativeRiemannRochAndUnicursalPlaneGenus.lean`** (1,093 lines):
   - Embeds the verbatim `EffectiveMordell.Arithmetic.PlaneModel` definitions (`AlgebraicNumbers`,
     `Place`, `Genus`, `HasLargeHeight`), proves `genus_unique_of_nonempty_place` (`g₁ = g₂`
     whenever `Nonempty (Place K)`), and establishes `AlgebraicNumbers`-algebra isomorphism
     invariance (`placeEquivOfAlgEquiv`, `genus_iff_of_algEquiv`).
   - Proves `eq_of_isEquiv_of_surjective_zpow`: two normalized `WithZero (Multiplicative ℤ)`
     valuations with `exp(1)` in the value group are literally equal iff they are `Valuation.IsEquiv`,
     and combines it with `RatFunc.valuation_isEquiv_infty_or_adic` (`Mathlib.NumberTheory.RatFunc.Ostrowski`)
     over algebraically closed `AlgebraicNumbers` to obtain the exact place bijection
     `ratFuncPlaceEquiv : AlgebraicNumbers ⊕ Unit ≃ Place (RatFunc AlgebraicNumbers)`.
   - Proves valuative Riemann–Roch on `RatFunc AlgebraicNumbers` (`genus_ratFunc_zero : Genus (RatFunc AlgebraicNumbers) 0`
     and `genus_ratFunc_iff : Genus (RatFunc AlgebraicNumbers) g ↔ g = 0`) via explicit clearing
     factors `clearingRatFunc D` and `Polynomial.degreeLT.basis`.
   - Applies Gauss's lemma (`Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map`) and
     Lüroth's theorem (`RatFunc.Luroth.algEquiv`, `Mathlib.FieldTheory.RatFunc.Luroth`) to prove
     that any plane curve `G` admitting a non-constant `(f₀, g₀) ∈ (RatFunc AlgebraicNumbers)²`
     forces every realization field `K` of `G` (if `Irreducible G`) to satisfy
     `Nonempty (K ≃ₐ[AlgebraicNumbers] RatFunc AlgebraicNumbers)`
     (`realization_algEquiv_ratFunc_of_nonconst_ratFunc_point`), and therefore
     `¬ HasLargeHeight G` (`not_hasLargeHeight_of_exists_nonconst_ratFunc_point`).

2. **`ProperCurveValuativeCenterAndUnicursalForms.lean`** (919 lines):
   - Embeds the verbatim `EffectiveMordell.lean` `Scheme.{0}` and top-level definitions
     (`SmoothCurve`, `formsOn`, `forms`, `genus`, `PlaneGenus`, `HasModel`, `CurveHeights.Plane`,
     `Statement`, `JointStatement`) and proves `effectiveMordell_statement_iff_joint_and_planeGenus`.
   - Proves the **Valuative Center Theorem** (`smoothCurve_exists_center_localRing_le`,
     `smoothCurve_forms_le_iInf_valuationSubring`) over arbitrary fields `F`: applying
     `AlgebraicGeometry.IsProper.eq_valuativeCriterion` (`@[stacks 0BX5]`) to `C.hom : C.X ⟶ Spec (.of F)`
     and cancelling the monomorphism `C.X.fromSpecStalk p` (`cancel_mono`), every `F`-valuation
     subring `O : ValuationSubring C.field` admits a center `p : C.X` with
     `SmoothCurve.localRing p ≤ O.toSubring`, so
     `C.forms ≤ ⨅ (O : ValuationSubring C.field) (_ : ∀ a : F, algebraMap F C.field a ∈ O), formsOn F O`.
   - Constructs the explicit quotient-rule derivation `ratFuncDeriv k : Derivation k (RatFunc k) (RatFunc k)`
     and the `X ↦ X⁻¹` algebra automorphism `invRatFuncEquiv k : RatFunc k ≃ₐ[k] RatFunc k` over
     **arbitrary** fields `k` (arbitrary characteristic), proves finite-place
     `HeightOneSpectrum k[X]` integrality of global regular 1-forms (`smoothCurve_forms_coeff_is_polynomial`),
     and compares the local expansions at `X` and `X⁻¹` (`d(X⁻¹) = -X⁻² dX`, forcing
     `X^(d + 2) Q(X) = -∑_{i=0}^d c_i X^(d - i)`) to prove `smoothCurve_forms_eq_bot_of_algEquiv_ratFunc`
     (`C.forms = ⊥`) and `smoothCurve_genus_eq_zero_of_algEquiv_ratFunc` (`C.genus = 0`).
   - Combines `¬ HasLargeHeight G` and `¬ HasModel G` into the master criterion
     `planeGenusAt_of_exists_nonconst_ratFunc_point`.

3. **`PlaneGenusRationalCurveFamilies.lean`** (1,065 lines):
   - Applies the master criterion to settle `PlaneGenusAt G` unconditionally across five infinite
     plane-curve families (`planeGenusAt_five_infinite_families`):
     1. **`Y`-linear and `X`-linear rational-graph curves of arbitrary degree**
        (`planeGenusAt_of_degreeOf_Y_le_one`, `planeGenusAt_of_degreeOf_X_le_one`).
     2. **All weighted-binomial and cuspidal plane curves**
        `C c₁ * X 1 ^ p + C c₂ * X 0 ^ q` for arbitrary `c₁, c₂ : AlgebraicNumbers` and arbitrary
        `p, q : ℕ` (`planeGenusAt_of_weighted_binomial`).
     3. **All monoid plane curves of arbitrary degree `d ≥ 1`** possessing a point `(x₀, y₀)` whose
        Taylor shift `G(x₀ + X₀, y₀ + X₁)` is supported in total degrees `{d - 1, d}`
        (`planeGenusAt_of_monoid_at_point`).
     4. **All plane curves of total degree `≤ 2`** — constants, lines, reducible quadrics, and all
        smooth conics (`planeGenusAt_of_totalDegree_le_two`).
     5. **All singular cubic plane curves** (`G.totalDegree ≤ 3`, `G(x₀, y₀) = ∂₀G(x₀, y₀) = ∂₁G(x₀, y₀) = 0`)
        — nodal, cuspidal, and reducible cubics (`planeGenusAt_of_singular_cubic`).

4. **`Questions.lean`**:
   - Registers 2 open frontier propositions (`AlpogeEffectiveMordellPlaneGenus`,
     `AlpogeEffectiveMordellStatement`) and 3 settled `@[open_question]` suites verified solely on
     `[propext, Classical.choice, Quot.sound]`.
