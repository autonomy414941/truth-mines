import TruthMines.Frontier
import TruthMines.VeroneseSubspaceSplittingAndUniformAbc.VeroneseSubspaceSplittingObstruction
import TruthMines.VeroneseSubspaceSplittingAndUniformAbc.VeroneseRationalRootHeightAndBaseFieldAttainment
import TruthMines.VeroneseSubspaceSplittingAndUniformAbc.LogarithmicVarSiegelEscapeAndUniformAbcDiscriminant

/-!
# Named Questions and Frontier for Veronese Subspace Splitting, Logarithmic-Variable Siegel Escape, and Uniform `abc`

This module registers the verified structural theorems, universal obstructions, and conditional
`EffectiveSubspaceStatement` implications connecting `EffectiveSubspace.lean`,
`EffectiveRoth.lean`, and `AbcInequalityFields.lean`:

## Settled Structural Theorems, Obstructions & Conditional Reductions

1. **`VeroneseGaloisSplittingNecessityAndNonSplittingBarrier`**:
   Over any algebraic number field `K` (`[Field K] [NumberField K]`) and for any real algebraic
   `α ∈ ℝ` (`IsAlgebraic ℚ α`), all infinite places `w` of `K` have local minimal-polynomial degree
   `localResidualDeg K α w = 1` **if and only if** `((minpoly ℚ α).map (algebraMap ℚ K)).Splits`
   (which forces `[SplittingField(minpoly ℚ α) : ℚ] ∣ [K : ℚ]`). Whenever `minpoly ℚ α` does not
   split completely over `K`, **every** single-point Veronese `EffectiveSubspaceStatement` decay
   hypothesis (`T = ∅`) of **any** dimension `N ≥ 2`, **any** form count `R`, **any** accuracy `n`,
   **any** form list `L : Fin R → Fin N → K`, and **any** valid frame `fI` (`Frames L ∅ fI fF`)
   along `veronesePoint K N p q` forces `|α - p / q| ≤ C_low * (max |p| q) ^ (-(2 + 1 / ([K : ℚ] - 1 / 2)))`.
2. **`VeroneseZeroLossRationalRootHeightAndBaseFieldAttainment`**:
   Unconditionally, for every number field `K`, every `N ≥ 1`, every nonzero hyperplane vector
   `y : Fin N → K`, and every coprime `(p : ℤ, q : ℕ)` (`0 < q`) with
   `y ⬝ᵥ veronesePoint K N p q = 0`, `Real.log (max |p| q) ≤ affineHeight y` holds with zero
   dimensional loss. Conditionally on `EffectiveSubspaceStatement`, over the degree-`d` base number
   field `K = AdjoinRoot (f.map (Int.castRingHom ℚ))` (`[K : ℚ] = d`, avoiding any splitting-field
   `d!` blowup), the `g(X)`-adic Veronese frames at dimension `N = m * (d - 1)` (`1 ≤ m`, `2 ≤ N`)
   yield an effective approximation lower bound at exponent
   `2 * d * (N + 1 / (n + 1)) * (N - 1) / (N * (2 * N - d))` (converging to `d` as `(m, n) → ∞`).
3. **`LogarithmicVariableSiegelAuxiliaryIndexEscape`**:
   Unconditionally, for every nonzero `f ∈ ℤ[X]` (`2 ≤ f.natDegree`) with real root `α ∈ ℝ`, every
   `D ≥ 1`, `0 < ε ≤ 3 / 4`, and `(4 / (3 * ε ^ 2)) * Real.log (2 * f.natDegree) ≤ m` (only
   `O(ε⁻² log d)` variables over `ℚ`, `[ℚ : ℚ] = 1`), explicit integer box pigeonhole constructs a
   nonzero `c : (Fin m → Fin D) → ℤ` satisfying `(c J).natAbs ≤ 2 * D^m * (2 * polyIntL1Norm f)^(m * D)`
   and `multiHasseEval c α I = 0` for all `I ∈ subHalfSimplex m D ε`.
4. **`DegreeUniformAbcFullDiscriminantWeightNecessityAndWeakBridge`**:
   Unconditionally, for **every** degree `d ≥ 2`, **every** radical multiplier `C_rad : ℝ`,
   **every** discriminant weight `κ_disc < 1` (including `κ_disc = 0`), and **every** `C_add : ℝ`,
   the degree-uniform inequality
   `absoluteLogHeight x ≤ C_rad * logarithmicRadical x + κ_disc * (log |discr F| / d) + C_add`
   fails on the degree-`d` two-unit family `P_{d, k}(X) = X (X - 2^k)^{d - 1} - 1` (certifying
   sharpness `inf κ_disc = 1` in `AlpogeSharpAbcInequalityAt d ε C`). Conditionally on
   `EffectiveSubspaceStatement`, every number field `F` of degree `d ≥ 1` satisfies the
   class-number-free and regulator-free degree-uniform linear weak `abc` bound with slope
   `d * singleBound 2 3 d 0` on `logarithmicRadical x + log |discr F| / d`, while unconditionally
   every non-constant characteristic-zero polynomial `B` over an algebraically closed field obeys
   the three-fiber Riemann–Hurwitz bound `B.natDegree + 1 ≤ #(roots(B) ∪ roots(B - 1))`.

## Open Frontier Question

* **`AlpogeDegreeUniformSharpAbcConjecture`**:
  The `(1 + ε)` degree-uniform number-field `abc` conjecture (`AbcInequalityFields.lean`,
  Vojta 1987, Elkies 1991).
-/

set_option autoImplicit false

namespace TruthMines.VeroneseSubspaceSplittingAndUniformAbc

open scoped Classical Finset BigOperators NumberField Matrix Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.MultiCenterPadeDeterminantBarriers

/-! ## Settled questions -/

/-- **Galois Splitting-Field Necessity and Universal Non-Splitting Veronese Subspace Obstruction**:
For every algebraic number field `K` and every real algebraic `α ∈ ℝ` (`IsAlgebraic ℚ α`),
`(∀ w : InfinitePlace K, localResidualDeg K α w = 1)` holds if and only if
`((minpoly ℚ α).map (algebraMap ℚ K)).Splits` (forcing `[SplittingField(minpoly ℚ α) : ℚ] ∣ [K : ℚ]`),
and whenever `minpoly ℚ α` fails to split over `K`, every Veronese dimension `N ≥ 2`, form count
`R`, accuracy `n`, form list `L : Fin R → Fin N → K`, and valid frame `(fI, fF)` (`Frames L ∅ fI fF`)
cannot satisfy the `EffectiveSubspaceStatement` decay inequality near `α` outside exponent
`2 + 1 / ([K : ℚ] - 1 / 2) > 2`. -/
@[open_question, search_keys "EffectiveSubspace" "EffectiveRoth" "Veronese curve" "Galois splitting field" "Diophantine obstruction"]
def VeroneseGaloisSplittingNecessityAndNonSplittingBarrier : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] {α : ℝ} (hα : IsAlgebraic ℚ α),
    ((∀ w : NumberField.InfinitePlace K, localResidualDeg K α w = 1) ↔
      ((minpoly ℚ α).map (algebraMap ℚ K)).Splits) ∧
    ((∀ w : NumberField.InfinitePlace K, localResidualDeg K α w = 1) →
      Module.finrank ℚ (minpoly ℚ α).SplittingField ∣ Module.finrank ℚ K)) ∧
  (∀ (K : Type) [Field K] [NumberField K] {N : ℕ}, 2 ≤ N → ∀ (R n : ℕ) {α : ℝ},
    IsAlgebraic ℚ α → ¬ ((minpoly ℚ α).map (algebraMap ℚ K)).Splits →
    ∀ (L : Fin R → Fin N → K),
      ∃ δ₀ C_low : ℝ, 0 < δ₀ ∧ 0 < C_low ∧
        ∀ (fI : NumberField.InfinitePlace K → Fin N → Fin R)
          (fF : NumberField.FinitePlace K → Fin N → Fin R),
          Frames L ∅ fI fF →
          ∀ {p : ℤ} {q : ℕ}, 0 < q → Nat.Coprime p.natAbs q →
            |α - (p : ℝ) / (q : ℝ)| ≤ δ₀ →
            leftHandSide L ∅ fI fF (veronesePoint K N p q) ≤
              Real.exp (-((N : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) *
                affineHeight (veronesePoint K N p q)) →
            |α - (p : ℝ) / (q : ℝ)| ≤
              C_low * (max (p.natAbs : ℝ) (q : ℝ)) ^
                (-(2 + 1 / ((Module.finrank ℚ K : ℝ) - 1 / 2))))

theorem veroneseGaloisSplittingNecessityAndNonSplittingBarrier_proved :
    VeroneseGaloisSplittingNecessityAndNonSplittingBarrier :=
  ⟨fun K _ _ {_} hα =>
    ⟨all_localResidualDeg_eq_one_iff_splits K hα,
     fun hall => (splittingField_finrank_dvd_of_all_localResidualDeg_eq_one K hα hall).1⟩,
   fun K _ _ {_} hN R n {_} hα hnot L =>
    veronese_subspace_non_splitting_exponent_obstruction K hN R n hα hnot L⟩

/-- **Zero-Loss Veronese Rational-Root Height Bound and Conditional Base-Field `g(X)`-Adic
Attainment**:
Unconditionally, every nonzero hyperplane `y : Fin N → K` (`1 ≤ N`) orthogonal to
`veronesePoint K N p q` for coprime `(p, q)` (`0 < q`) satisfies `Real.log (max |p| q) ≤ affineHeight y`.
Conditionally on `EffectiveSubspaceStatement`, over the degree-`d` base field `K = ℚ[X]/(f)`
(avoiding `SplittingField(f)`), the `g(X)`-adic Veronese system at dimension `N = m * (d - 1)`
(`1 ≤ m`, `2 ≤ N`) attains exponent `2 * d * (N + 1 / (n + 1)) * (N - 1) / (N * (2 * N - d))`. -/
@[open_question, search_keys "Veronese rational normal curve" "projective height" "EffectiveSubspace" "Liouville threshold"]
def VeroneseZeroLossRationalRootHeightAndBaseFieldAttainment : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] {N : ℕ}, 1 ≤ N →
    ∀ {y : Fin N → K}, y ≠ 0 → ∀ {p : ℤ} {q : ℕ}, 0 < q → Nat.Coprime p.natAbs q →
      y ⬝ᵥ veronesePoint K N p q = 0 →
      Real.log (max (p.natAbs : ℝ) (q : ℝ)) ≤ affineHeight y) ∧
  (EffectiveSubspaceStatement →
    ∀ (f : ℤ[X]), 2 ≤ f.natDegree → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ (α : ℝ), Polynomial.aeval α f = 0 →
        ∀ (m n : ℕ), 1 ≤ m → 2 ≤ m * (f.natDegree - 1) →
          let d : ℕ := f.natDegree
          let N : ℕ := m * (d - 1)
          ∃ C_height c_approx : ℝ, 0 < C_height ∧ 0 < c_approx ∧
            ∀ {p : ℤ} {q : ℕ}, 0 < q → Nat.Coprime p.natAbs q →
              C_height < Real.log (max (p.natAbs : ℝ) (q : ℝ)) →
              c_approx *
                (max (p.natAbs : ℝ) (q : ℝ)) ^
                  (-(2 * (d : ℝ) * ((N : ℝ) + 1 / ((n : ℝ) + 1)) * ((N : ℝ) - 1)) /
                    ((N : ℝ) * (2 * (N : ℝ) - (d : ℝ)))) <
                |α - (p : ℝ) / (q : ℝ)|)

theorem veroneseZeroLossRationalRootHeightAndBaseFieldAttainment_proved :
    VeroneseZeroLossRationalRootHeightAndBaseFieldAttainment :=
  ⟨fun _ _ _ {_} hN {_} hy {_ _} hq hcop horth =>
    veronese_hyperplane_rational_root_height_le hN hy hq hcop horth,
   effectiveSubspace_baseField_veronese_liouville_attainment⟩

/-- **Logarithmic-Variable (`m ≥ (4 / (3 ε²)) log (2 d)`) `ℚ`-Siegel Auxiliary Index-Escape Theorem**:
For every nonzero `f ∈ ℤ[X]` (`2 ≤ f.natDegree`) with real root `α ∈ ℝ`, every `D ≥ 1`,
`0 < ε ≤ 3 / 4`, and `(4 / (3 * ε ^ 2)) * Real.log (2 * f.natDegree) ≤ m`, there exists a nonzero
integer coefficient array `c : (Fin m → Fin D) → ℤ` over `ℚ` with
`(c J).natAbs ≤ 2 * D^m * (2 * polyIntL1Norm f)^(m * D)` whose Hasse derivatives
`multiHasseEval c α I` vanish for all `I ∈ subHalfSimplex m D ε`. -/
@[open_question, search_keys "EffectiveRoth" "Siegel lemma" "index theorem" "polylogarithmic degree" "Hasse derivative"]
def LogarithmicVariableSiegelAuxiliaryIndexEscape : Prop :=
  ∀ (f : ℤ[X]), 2 ≤ f.natDegree → f ≠ 0 →
    ∀ (α : ℝ), Polynomial.aeval α f = 0 →
      ∀ {D m : ℕ}, 1 ≤ D → ∀ {ε : ℝ}, 0 < ε → ε ≤ 3 / 4 →
        (4 / (3 * ε ^ 2)) * Real.log (2 * (f.natDegree : ℝ)) ≤ (m : ℝ) →
        ∃ c : (Fin m → Fin D) → ℤ,
          c ≠ 0 ∧
          (∀ J : Fin m → Fin D,
            (c J).natAbs ≤ 2 * D ^ m * (2 * polyIntL1Norm f) ^ (m * D)) ∧
          (∀ I ∈ subHalfSimplex m D ε, multiHasseEval c α I = 0)

theorem logarithmicVariableSiegelAuxiliaryIndexEscape_proved :
    LogarithmicVariableSiegelAuxiliaryIndexEscape :=
  fun f hd hf α hα {_ _} hD {_} hε_pos hε_le hm_log =>
    exists_logarithmic_var_int_auxiliary_jet_vanishing f hd hf α hα hD hε_pos hε_le hm_log

/-- **All-Degree Sharpness of Discriminant Weight `1` in Uniform Number-Field `abc`, Conditional
`EffectiveSubspace` Linear Weak-`abc` Bridge, and Three-Fiber Riemann–Hurwitz Barrier**:
(1) Unconditionally, for every degree `d ≥ 2`, every `C_rad : ℝ`, every `κ_disc < 1`, and every
`C_add : ℝ`, `absoluteLogHeight x ≤ C_rad * logarithmicRadical x + κ_disc * (log |discr F| / d) + C_add`
fails on a degree-`d` number field `F`;
(2) Conditionally on `EffectiveSubspaceStatement`, every number field `F` of degree `d ≥ 1` obeys
the class-number-free and regulator-free degree-uniform linear weak `abc` bound with slope
`d * singleBound 2 3 d 0` on `logarithmicRadical x + log |discr F| / d`; and
(3) Unconditionally, every non-constant characteristic-zero polynomial `B` over an algebraically
closed field `Ω` satisfies `B.natDegree + 1 ≤ (B.roots.toFinset ∪ (B - 1).roots.toFinset).card`. -/
@[open_question, search_keys "number field abc" "discriminant weight" "degree uniform" "EffectiveSubspace" "Riemann Hurwitz"]
def DegreeUniformAbcFullDiscriminantWeightNecessityAndWeakBridge : Prop :=
  (∀ {d : ℕ}, 2 ≤ d → ∀ (C_rad κ_disc C_add : ℝ), κ_disc < 1 →
    ¬ (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            C_rad * logarithmicRadical x +
              κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C_add)) ∧
  (EffectiveSubspaceStatement →
    ∀ {d : ℕ}, 1 ≤ d →
      ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            ((d : ℝ) * (singleBound 2 3 d 0 : ℝ)) *
              (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) +
            (singleBound 2 3 d 0 : ℝ)) ∧
  (∀ {B : ℂ[X]}, 1 ≤ B.natDegree →
    B.natDegree + 1 ≤ (B.roots.toFinset ∪ (B - 1).roots.toFinset).card ∧
      (B.roots.toFinset ∪ (B - 1).roots.toFinset ⊆ ({0, 1} : Finset ℂ) →
        B.natDegree = 1))

theorem degreeUniformAbcFullDiscriminantWeightNecessityAndWeakBridge_proved :
    DegreeUniformAbcFullDiscriminantWeightNecessityAndWeakBridge :=
  ⟨fun {_} hd C_rad κ_disc C_add hκ =>
    not_degree_uniform_abc_without_full_discriminant_weight hd C_rad κ_disc C_add hκ,
   fun hSub {_} hd => effectiveSubspace_implies_degree_uniform_linear_weak_abc hSub hd,
   fun {_} hB => polynomial_p1_3fiber_riemann_hurwitz_barrier hB⟩

/-! ## Open frontier question -/

/-- **Degree-Uniform `(1 + ε)` Number-Field `abc` Conjecture (`AbcInequalityFields.lean`,
Vojta 1987, Elkies 1991)**:
For every field degree `d ≥ 1` and every `ε > 0`, does there exist an additive constant `C : ℝ`
depending only on `(d, ε)` such that `AlpogeSharpAbcInequalityAt d ε C` holds across all algebraic
number fields `F` of degree `[F : ℚ] = d` and all `x ∈ F \ {0, 1}`? -/
@[open_question, search_keys "number field abc conjecture" "Vojta abc" "Elkies abc" "AbcInequalityFields" "Alpoge"]
def AlpogeDegreeUniformSharpAbcConjecture : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, AlpogeSharpAbcInequalityAt d ε C

end TruthMines.VeroneseSubspaceSplittingAndUniformAbc
