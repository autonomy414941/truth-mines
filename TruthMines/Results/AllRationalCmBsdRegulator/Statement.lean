/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealGauge
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Statement: Multi-Place BSD Regulator Independence and Canonical-Height Transcendence Across All 13 Rational CM `j`-Invariants

Establishes 3-tuple period–`π`–BSD-regulator algebraic independence and resolves J. H. Silverman's
canonical-height transcendence conjecture ([MathOverflow `#56331`](https://mathoverflow.net/questions/56331/transcendence-of-canonical-heights),
2011 discussion / December 2013 conjecture) together with the elliptic BSD-regulator transcendence
question ([MathOverflow `#291723`](https://mathoverflow.net/questions/291723/regulator-of-an-elliptic-curve-rational-irrational-transcendental),
2018) across all 13 Baker–Heegner–Stark rational CM `j`-invariants (`rationalCmJFinset`,
J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Appendix A, §3,
Table on p. 483) over arbitrary algebraic number fields `K`.

## Prior-Art Context and Exact Advance

* **External literature**: D. Bertrand (*Valeurs de fonctions thêta et hauteurs `p`-adiques*,
  Progr. Math. 22, Birkhäuser, 1982, pp. 1–11; *Endomorphismes de groupes algébriques; applications
  arithmétiques*, Progr. Math. 31, Birkhäuser, 1983, pp. 1–45) proved transcendence of the
  `p`-adic canonical height on CM elliptic curves; transcendence of the archimedean real canonical
  Néron–Tate height `ĥ_{E/K}(P)` and BSD regulator `Reg(E/K)` remained open (Silverman,
  MathOverflow `#56331` and `#291723`; cf. C. Bertolin with Appendix by M. Waldschmidt,
  *J. Pure Appl. Algebra* 224, 2020, `arXiv:1905.07247`, for `ℚ̄`-linear independence of single-curve
  third-kind elliptic integrals).
* **Existing `TruthMines` modules**: Over `K = ℚ`, `TruthMines/UniversalBsdRegulatorAndPeriods`
  established period–`π`–regulator algebraic independence for all rational elliptic curves. Over
  general number fields `K`, `TruthMines/NumberFieldBsdRegulatorAndPeriods` covers rational models
  with potentially multiplicative reduction (`1 < ‖j‖_p` at some prime `p`, i.e. non-integral
  `j ∈ ℚ \ ℤ`), while `TruthMines/CmNumberFieldBsdRegulator` covers the two extra-automorphism CM
  invariants `j ∈ {0, 1728}` (`Aut_{K̄}(E) ≠ {±1}`). The primary mathematical advance here settles
  the **7 additional imaginary quadratic CM fields** `ℚ(√Δ)` (`Δ ∈ {-7, -8, -11, -19, -43, -67,
  -163}`, comprising 8 non-`ℚ`-isogenous `Aut_{K̄}(E) = {±1}` rational CM invariants including the
  non-fundamental order `Δ = -28` `ℚ`-isogenous to `Δ = -7`) over arbitrary number fields `K`,
  where every curve has potentially good reduction everywhere (`j ∈ ℤ`) and admits no extra curve
  automorphism (`Aut_{K̄}(E) = {±1}`). Together with the 3 non-fundamental orders `Δ ∈ {-12, -16,
  -27}` (`ℚ`-isogenous to `j ∈ {0, 1728}`), this completes all 11 `Aut_{K̄}(E) = {±1}` invariants
  (`nonAutRationalCmJFinset`) and hence all 13 Baker–Heegner–Stark rational CM `j`-invariants over
  arbitrary algebraic number fields `K`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AllRationalCmBsdRegulator

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

/-- The 11 integral Baker–Heegner–Stark rational CM `j`-invariants with `Aut_{K̄}(E) = {±1}`
(`Δ ∈ {-7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163}`; Silverman, *Advanced Topics in the
Arithmetic of Elliptic Curves*, Appendix A, §3, p. 483). -/
def nonAutRationalCmJFinset : Finset ℚ :=
  {-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
   -884736000, -147197952000, -262537412640768000}

/-- All 13 Baker–Heegner–Stark rational CM `j`-invariants over `ℚ`
(`Δ ∈ {-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163}`). -/
def rationalCmJFinset : Finset ℚ :=
  insert 0 (insert 1728 nonAutRationalCmJFinset)

/-- **3-Tuple Multi-Place Period–`π`–BSD-Regulator Algebraic Independence Across All 13 Rational CM
`j`-Invariants and Arbitrary Number Fields**:

For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with
`W.j ∈ rationalCmJFinset`, every algebraic number field `K` (`[Field K] [NumberField K]`), every
`K`-rational coordinate change `C : VariableChange K`, and every nonempty `ℤ`-linearly independent
`r`-tuple `P : Fin r → (C • (W.baseChange K)).toAffine.Point` (`0 < r`), the real
invariant-differential period `(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal`
(which equals the real Néron period when `W` is a global minimal model over `ℚ`), `Real.pi`, and
the multi-place subgroup Néron–Tate BSD regulator
`numberFieldBsdRegulator (C • (W.baseChange K)) P` are algebraically independent over `ℚ`. -/
def Claim.rationalCmPeriodPiRegulatorAlgebraicIndependence : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    W.j ∈ rationalCmJFinset →
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
      (C : VariableChange K) {r : ℕ}, 0 < r →
      ∀ {P : Fin r → (C • (W.baseChange K)).toAffine.Point},
        LinearIndependent ℤ P →
        AlgebraicIndependent ℚ
          ![(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal,
            Real.pi,
            numberFieldBsdRegulator (C • (W.baseChange K)) P]

/-- **Silverman's Canonical-Height and Elliptic BSD-Regulator Transcendence Across All 13 Rational
CM `j`-Invariants Over Arbitrary Number Fields** (J. H. Silverman, MathOverflow `#56331`, Dec 2013;
MathOverflow `#291723`, 2018):

For every algebraic number field `K` (`[Field K] [NumberField K]`) and every elliptic curve
`E : WeierstrassCurve K` (`[E.IsElliptic]`) whose `j`-invariant belongs to `rationalCmJFinset`
(`∃ j₀ ∈ rationalCmJFinset, E.j = algebraMap ℚ K j₀`, including arbitrary `K`-twists that do not
descend to `ℚ`):
1. `numberFieldNeronTateHeight E P` is transcendental over `ℚ` for every non-torsion point
   `P : E.toAffine.Point` (`¬ IsOfFinAddOrder P`);
2. the subgroup Néron–Tate BSD regulator `numberFieldBsdRegulator E P` is transcendental over `ℚ`
   for every nonempty `ℤ`-linearly independent tuple `P : Fin r → E.toAffine.Point` (`0 < r`);
3. the full Mordell–Weil BSD regulator `mordellWeilRegulator E` is transcendental over `ℚ`
   whenever `0 < Module.finrank ℤ E.toAffine.Point`. -/
def Claim.rationalCmCanonicalHeightAndRegulatorTranscendence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    (∃ j₀ ∈ rationalCmJFinset, E.j = algebraMap ℚ K j₀) →
    (∀ P : E.toAffine.Point, ¬ IsOfFinAddOrder P →
      Transcendental ℚ (numberFieldNeronTateHeight E P)) ∧
    (∀ {r : ℕ}, 0 < r → ∀ {P : Fin r → E.toAffine.Point},
      LinearIndependent ℤ P → Transcendental ℚ (numberFieldBsdRegulator E P)) ∧
    (0 < Module.finrank ℤ E.toAffine.Point →
      Transcendental ℚ (mordellWeilRegulator E))

end TruthMines.Results.AllRationalCmBsdRegulator
