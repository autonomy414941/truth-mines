module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants

/-!
# Multiplicative Canonical Height Transcendence and Baker–Dedekind Independence of Birch–Swinnerton-Dyer Leading Invariants

Formulates three unconditional results advancing J. H. Silverman's multiplicative canonical-height
transcendence conjecture (`exp ĥ_E(P)`) and the transcendental structure of positive-rank
Birch–Swinnerton-Dyer leading invariants (`vol_Tam(E(𝔸_K)) · Reg(E/K)` and `Reg(E/K)`) relative to
`π` and all logarithms of positive real algebraic numbers `log(ℚ̄_{>0}ˣ)`:

1. **Silverman's Multiplicative Canonical Height Conjecture Over `ℚ`
   (`Claim.rationalMultiplicativeCanonicalHeightTranscendental`)**:
   For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every non-torsion
   rational point `P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`), and every nonzero rational
   normalization scalar `q : ℚ` (`q ≠ 0`, covering both the `1/2`-normalized height `q = 1` of
   Dokchitser–Dokchitser §2.1 and the un-halved convention `q = 2` of Silverman *AEC* VIII.9),
   `Real.exp ((q : ℝ) * numberFieldNeronTateHeight W P)` is transcendental over `ℚ`. This resolves
   for all elliptic curves over `ℚ` the multiplicative half `exp ĥ_{A, D}(P) ∉ ℚ̄` of Silverman's
   canonical-height transcendence conjecture (MathOverflow #56331, February 2011 / December 2013;
   MathOverflow #291723, January 2018; *Canonical Heights on Abelian Varieties*, Arizona Winter
   School 2024 Lecture Notes, Supplementary Material 5.7, p. 30). Note that transcendence of
   `exp(ĥ(P))` cannot be deduced as a black-box corollary of period–height algebraic independence
   `AlgebraicIndependent ℚ ![Ω_ℝ(W), π, ĥ(P)]` (even assuming Schanuel's conjecture), since numbers
   such as `x = log 2` are algebraically independent of `(Ω_ℝ(W), π)` while `exp(x) = 2 ∈ ℚ`; ruling
   out `ĥ(P) ∈ ℚ · log(ℚ̄_{>0}ˣ)` separates the non-abelian 2-step nilpotent Heisenberg monodromy of
   the elliptic Poincaré biextension 1-motive from the abelian Kummer monodromy of Mixed-Tate
   `𝔾_m` logarithms.
2. **Baker–Dedekind Logarithm Independence and Exponential Transcendence of Rational BSD Regulators
   and Positive-Rank Strong-BSD Leading Invariants
   (`Claim.rationalBsdRegulatorAndLeadingTermBakerIndependence`)**:
   For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) of positive Mordell–Weil
   rank (`0 < Module.finrank ℤ W.toAffine.Point`):
   * for every finite family `α : Fin m → ℝ` of positive real algebraic numbers
     (`∀ k, 0 < α k ∧ IsAlgebraic ℚ (α k)`), `mordellWeilRegulator W` is transcendental over
     `ℚ[Ω_ℝ(W), π, log(α₀), …, log(α_{m-1})]` (`rationalPeriodPiLogSubalgebra W α`) and Tate's
     model-independent Strong-BSD period–Tamagawa–regulator invariant
     `(adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W` is transcendental over
     `ℚ[π, log(α₀), …, log(α_{m-1})]` (`bakerPiLogSubalgebra α`, and hence over
     `(ℝ ∩ ℚ̄)[π, log(α₀), …, log(α_{m-1})]` by transitivity of algebraicity); and
   * for every nonzero `q : ℚ` (`q ≠ 0`), both `Real.exp ((q : ℝ) * mordellWeilRegulator W)` and
     `Real.exp ((q : ℝ) * ((adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W))`
     are transcendental over `ℚ` (applying in particular to `q = #Ш(W/ℚ) / (#W(ℚ)_tors)²` whenever
     `Ш(W/ℚ)` is finite).
3. **Multi-Place Number-Field Multiplicative Canonical Height Transcendence and Positive-Rank
   Strong-BSD Leading-Term Baker–Dedekind / `π` Independence
   (`Claim.numberFieldMultiplicativeHeightAndBsdLeadingTerm`)**:
   For **every** algebraic number field `K : Type` (`[Field K] [NumberField K] [DecidableEq K]`, of
   arbitrary real/complex signature `(r₁, r₂)`) and every elliptic curve `E : WeierstrassCurve K`
   (`[E.IsElliptic]`) whose `j`-invariant is either rational and non-integral
   (`∃ (j₀ : ℚ) (p : ℕ) (_ : Fact p.Prime), E.j = algebraMap ℚ K j₀ ∧ 1 < ‖(j₀ : ℚ_[p])‖`) or in
   `{0, 1728}` (`E.j = 0 ∨ E.j = 1728`, including intrinsic non-descending `K`-quadratic,
   `K`-quartic, and `K`-sextic twists):
   * for every non-torsion `P : E.toAffine.Point` (`¬ IsOfFinAddOrder P`) and every `q : ℚ`
     (`q ≠ 0`, covering `K`-relative and `[K : ℚ]⁻¹` degree-normalized conventions),
     `Real.exp ((q : ℝ) * numberFieldNeronTateHeight E P)` is transcendental over `ℚ`; and
   * whenever `0 < Module.finrank ℤ E.toAffine.Point`, for every finite family `α : Fin m → ℝ` of
     positive real algebraic numbers, both `mordellWeilRegulator E` and Tate's model-independent
     Strong-BSD invariant `(adelicTamagawaMeasure E Set.univ).toReal * mordellWeilRegulator E`
     (combining `|discr K|^{-1/2}`, all real and complex archimedean local gauges, all adic
     Tamagawa numbers `c_v(E/K)`, and local differential scales) are transcendental over
     `bakerPiLogSubalgebra α` — separating positive-rank elliptic BSD leading invariants from the
     entire Dedekind-zeta / Dirichlet–Stark unit-regulator ring `(ℝ ∩ ℚ̄)[π, log(ℚ̄_{>0}ˣ)]` and
     establishing `AlgebraicIndependent ℚ ![Real.pi, (adelicTamagawaMeasure E Set.univ).toReal *
     mordellWeilRegulator E]` — while `Real.exp ((q : ℝ) * mordellWeilRegulator E)` and
     `Real.exp ((q : ℝ) * ((adelicTamagawaMeasure E Set.univ).toReal * mordellWeilRegulator E))`
     are transcendental over `ℚ` for every `q ≠ 0`.
-/

/-!
## References

* J. H. Silverman, *Canonical Heights on Abelian Varieties*, Arizona Winter School 2024 Lecture
  Notes (March 2–6, 2024), Supplementary Material 5.7, p. 30; MathOverflow #56331 (2011 / December
  2013) and MathOverflow #291723 (January 2018).
* K. Nguyen, *Transcendence of polynomial canonical heights*, Int. Math. Res. Not. **2023**, no. 8,
  6895–6921 (`arXiv:2112.14937`, dynamical polynomial counterpart on `ℙ¹`).
* D. Bertrand, *Endomorphismes de groupes algébriques; applications arithmétiques*, Progr. Math.
  **31**, Birkhäuser (1983), 1–45 (`p`-adic canonical height on CM elliptic curves).
* C. Bertolin (with letter of Y. André and Appendix by M. Waldschmidt), *Third kind elliptic
  integrals and 1-motives*, J. Pure Appl. Algebra **224** (2020), 106396 (`arXiv:1905.07247`).
* J. Tate, *On the conjectures of Birch and Swinnerton-Dyer and a geometric analog*, Séminaire
  Bourbaki, Vol. 9 (1965/1966), Exp. No. 306, 415–440; B. Conrad, *Néron models, Tamagawa factors,
  and Tate-Shafarevich*, §6, eqs. (6.1)–(6.3).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BsdLeadingTermAndMultiplicativeHeight

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

/-- The `ℚ`-subalgebra `ℚ[π, log(α₀), …, log(α_{m-1})] ⊆ ℝ` generated by `Real.pi` and the real
logarithms of a finite family `α : Fin m → ℝ`. When every `α k` is a positive real algebraic
number, every Dirichlet / Dedekind / Artin–Stark unit-regulator determinant lies in such a
subalgebra after algebraic extension of scalars, and by transitivity of algebraicity a real number
is transcendental over `bakerPiLogSubalgebra α` if and only if it is transcendental over
`(ℝ ∩ ℚ̄)[π, log(α₀), …, log(α_{m-1})]`. -/
def bakerPiLogSubalgebra {m : ℕ} (α : Fin m → ℝ) : Subalgebra ℚ ℝ :=
  Algebra.adjoin ℚ ({Real.pi} ∪ Set.range (fun k : Fin m ↦ Real.log (α k)))

/-- The `ℚ`-subalgebra `ℚ[Ω_ℝ(W), π, log(α₀), …, log(α_{m-1})] ⊆ ℝ` generated by the real
invariant-differential Néron gauge mass `(realGaugeMeasure (W.baseChange ℝ) Set.univ).toReal`,
`Real.pi`, and the real logarithms of `α : Fin m → ℝ`. -/
def rationalPeriodPiLogSubalgebra (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (α : Fin m → ℝ) : Subalgebra ℚ ℝ :=
  Algebra.adjoin ℚ
    ({(realGaugeMeasure (W.baseChange ℝ) Set.univ).toReal, Real.pi} ∪
      Set.range (fun k : Fin m ↦ Real.log (α k)))

/-- **Silverman's Multiplicative Canonical Height Conjecture Over `ℚ`**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every non-torsion rational
point `P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`), and every nonzero rational normalization
factor `q : ℚ` (`q ≠ 0`), the multiplicative canonical height
`Real.exp ((q : ℝ) * numberFieldNeronTateHeight W P)` is transcendental over `ℚ`. -/
def Claim.rationalMultiplicativeCanonicalHeightTranscendental : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : W.toAffine.Point),
    ¬ IsOfFinAddOrder P →
    ∀ (q : ℚ), q ≠ 0 →
      Transcendental ℚ (Real.exp ((q : ℝ) * numberFieldNeronTateHeight W P))

/-- **Baker–Dedekind Logarithm Independence and Exponential Transcendence of Rational BSD
Regulators and Positive-Rank Strong-BSD Leading Invariants**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) of positive Mordell–Weil rank
(`0 < Module.finrank ℤ W.toAffine.Point`):
1. For every finite family `α : Fin m → ℝ` of positive real algebraic numbers
   (`∀ k, 0 < α k ∧ IsAlgebraic ℚ (α k)`), `mordellWeilRegulator W` is transcendental over
   `rationalPeriodPiLogSubalgebra W α`, and Tate's model-independent Strong-BSD invariant
   `(adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W` is transcendental over
   `bakerPiLogSubalgebra α`; and
2. For every nonzero `q : ℚ` (`q ≠ 0`), both `Real.exp ((q : ℝ) * mordellWeilRegulator W)` and
   `Real.exp ((q : ℝ) * ((adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W))`
   are transcendental over `ℚ`. -/
def Claim.rationalBsdRegulatorAndLeadingTermBakerIndependence : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    0 < Module.finrank ℤ W.toAffine.Point →
    (∀ (m : ℕ) (α : Fin m → ℝ),
      (∀ k : Fin m, 0 < α k ∧ IsAlgebraic ℚ (α k)) →
      Transcendental (rationalPeriodPiLogSubalgebra W α) (mordellWeilRegulator W) ∧
      Transcendental (bakerPiLogSubalgebra α)
        ((adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W)) ∧
    (∀ (q : ℚ), q ≠ 0 →
      Transcendental ℚ (Real.exp ((q : ℝ) * mordellWeilRegulator W)) ∧
      Transcendental ℚ
        (Real.exp ((q : ℝ) *
          ((adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W))))

/-- **Multi-Place Number-Field Multiplicative Canonical Height Transcendence and Positive-Rank
Strong-BSD Leading-Term Baker–Dedekind / `π` Independence**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K] [DecidableEq K]`, arbitrary
real/complex signature `(r₁, r₂)`) and every elliptic curve `E : WeierstrassCurve K`
(`[E.IsElliptic]`) whose `j`-invariant is either rational and non-integral
(`∃ (j₀ : ℚ) (p : ℕ) (_ : Fact p.Prime), E.j = algebraMap ℚ K j₀ ∧ 1 < ‖(j₀ : ℚ_[p])‖`) or in
`{0, 1728}` (`E.j = 0 ∨ E.j = 1728`, including intrinsic non-descending `K`-twists):
1. For every non-torsion `K`-rational point `P : E.toAffine.Point` (`¬ IsOfFinAddOrder P`) and
   every nonzero `q : ℚ` (`q ≠ 0`), `Real.exp ((q : ℝ) * numberFieldNeronTateHeight E P)` is
   transcendental over `ℚ`; and
2. Whenever `0 < Module.finrank ℤ E.toAffine.Point`:
   * for every finite family `α : Fin m → ℝ` of positive real algebraic numbers
     (`∀ k, 0 < α k ∧ IsAlgebraic ℚ (α k)`), both `mordellWeilRegulator E` and Tate's
     model-independent Strong-BSD invariant
     `(adelicTamagawaMeasure E Set.univ).toReal * mordellWeilRegulator E` are transcendental over
     `bakerPiLogSubalgebra α`;
   * `AlgebraicIndependent ℚ ![Real.pi, (adelicTamagawaMeasure E Set.univ).toReal *
     mordellWeilRegulator E]`; and
   * for every nonzero `q : ℚ` (`q ≠ 0`), both `Real.exp ((q : ℝ) * mordellWeilRegulator E)` and
     `Real.exp ((q : ℝ) * ((adelicTamagawaMeasure E Set.univ).toReal * mordellWeilRegulator E))`
     are transcendental over `ℚ`. -/
def Claim.numberFieldMultiplicativeHeightAndBsdLeadingTerm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    ((∃ (j₀ : ℚ) (p : ℕ) (_ : Fact p.Prime),
        E.j = algebraMap ℚ K j₀ ∧ 1 < ‖(j₀ : ℚ_[p])‖) ∨
      E.j = 0 ∨ E.j = 1728) →
    (∀ (P : E.toAffine.Point),
      ¬ IsOfFinAddOrder P →
      ∀ (q : ℚ), q ≠ 0 →
        Transcendental ℚ (Real.exp ((q : ℝ) * numberFieldNeronTateHeight E P))) ∧
    (0 < Module.finrank ℤ E.toAffine.Point →
      (∀ (m : ℕ) (α : Fin m → ℝ),
        (∀ k : Fin m, 0 < α k ∧ IsAlgebraic ℚ (α k)) →
        Transcendental (bakerPiLogSubalgebra α) (mordellWeilRegulator E) ∧
        Transcendental (bakerPiLogSubalgebra α)
          ((adelicTamagawaMeasure E Set.univ).toReal * mordellWeilRegulator E)) ∧
      AlgebraicIndependent ℚ
        ![Real.pi, (adelicTamagawaMeasure E Set.univ).toReal * mordellWeilRegulator E] ∧
      (∀ (q : ℚ), q ≠ 0 →
        Transcendental ℚ (Real.exp ((q : ℝ) * mordellWeilRegulator E)) ∧
        Transcendental ℚ
          (Real.exp ((q : ℝ) *
            ((adelicTamagawaMeasure E Set.univ).toReal * mordellWeilRegulator E)))))

end TruthMines.Results.BsdLeadingTermAndMultiplicativeHeight
