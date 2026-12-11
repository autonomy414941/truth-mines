import TruthMines.Frontier
import TruthMines.PiPlusEAndHermiteLindemann.MethodBarriers

/-!
# Named Questions and Frontier for `π + e`, `π · e`, Hermite–Lindemann, and Schanuel's Conjecture

Registers in `#frontier`:
1. The complete pure-kernel **Hermite–Lindemann Theorem** (`hermite_lindemann_complex`:
   `∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → Transcendental ℚ (Complex.exp α)`),
2. **Hermite's Theorem (1873)** and **Lindemann's Theorem (1882)** (`Transcendental ℚ eulerNumber`,
   `Transcendental ℚ Real.pi`, `Transcendental ℤ (Real.exp 1)`, `Transcendental ℤ Real.pi`),
3. **Unconditional Rank-One Schanuel's Conjecture** (`SchanuelRankClause 1`),
4. **Unconditional Elementary Symmetric Disjunctions** (`Transcendental ℚ (π + e) ∨ Transcendental ℚ (π · e)`
   and `Irrational (π + e) ∨ Irrational (π · e)`),
5. **At-Most-One-Exception Algebraic Pencils** (`subsingleton_algebraic_linear_pencil` for `π + α · e`
   and `subsingleton_algebraic_exp_scaled_pi` for `π · exp(α)` across all real algebraic `α`),
6. **Exact Non-Weakening Rank-Two Schanuel Equivalence**
   (`SchanuelEulerPiClause ↔ AlgebraicIndependentEulerPi`),
together with the open landmark frontier targets (`Irrational (π + e)`, `Irrational (π · e)`,
`Transcendental ℚ (π + e)`, `AlgebraicIndependentEulerPi`, `Irrational (π ^ e)`, and
`SchanuelConjecture`).
-/

set_option autoImplicit false

namespace TruthMines.PiPlusEAndHermiteLindemann

/-! ## Settled questions -/

/-- **Hermite–Lindemann Theorem (F. Lindemann, 1882)**:
For every nonzero complex number `α ∈ ℂ` algebraic over `ℚ`, `Complex.exp α` is transcendental
over `ℚ`. -/
@[open_question, search_keys "Hermite-Lindemann theorem" "Lindemann theorem exp algebraic" "transcendence of exp(alpha)"]
def HermiteLindemannTheorem : Prop :=
  ∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → Transcendental ℚ (Complex.exp α)

theorem hermiteLindemannTheorem_proved : HermiteLindemannTheorem :=
  hermite_lindemann_complex

/-- **Hermite's Theorem (1873) and Lindemann's Theorem (1882) on `e` and `π`**:
Both Euler's number `e = Real.exp 1` and Archimedes' constant `π = Real.pi` are transcendental over
`ℚ` and over `ℤ`. -/
@[open_question, search_keys "transcendence of e" "transcendence of pi" "Hermite 1873 Lindemann 1882"]
def HermiteAndLindemannTranscendenceOfEulerAndPi : Prop :=
  Transcendental ℚ eulerNumber ∧
  Transcendental ℚ Real.pi ∧
  Transcendental ℤ (Real.exp 1) ∧
  Transcendental ℤ Real.pi

theorem hermiteAndLindemannTranscendenceOfEulerAndPi_proved :
    HermiteAndLindemannTranscendenceOfEulerAndPi :=
  ⟨transcendental_eulerNumber, transcendental_pi, transcendental_eulerNumber_int, transcendental_pi_int⟩

/-- **Unconditional Rank-One Schanuel's Conjecture (`SchanuelRankClause 1`)**:
For every `ℚ`-linearly independent `z : Fin 1 → ℂ`, `ℚ[z₀, exp(z₀)]` has transcendence degree at
least `1` over `ℚ`. -/
@[open_question, search_keys "Schanuel's conjecture rank one" "Schanuel n=1" "SchanuelRankClause"]
def SchanuelRankOneTheorem : Prop :=
  SchanuelRankClause 1

theorem schanuelRankOneTheorem_proved : SchanuelRankOneTheorem :=
  schanuelRankClause_one

/-- **Unconditional Transcendence and Irrationality Disjunction for `π + e` and `π · e`**:
At least one of `π + e` and `π · e` is transcendental over `ℚ`, and consequently at least one of
`π + e` and `π · e` is irrational. -/
@[open_question, search_keys "pi + e or pi * e transcendental" "pi + e or pi * e irrational" "elementary symmetric disjunction pi e"]
def PiPlusEOrPiTimesETranscendentalAndIrrational : Prop :=
  (Transcendental ℚ piPlusE ∨ Transcendental ℚ piTimesE) ∧
  (Irrational piPlusE ∨ Irrational piTimesE)

theorem piPlusEOrPiTimesETranscendentalAndIrrational_proved :
    PiPlusEOrPiTimesETranscendentalAndIrrational :=
  ⟨transcendental_piPlusE_or_piTimesE, irrational_piPlusE_or_piTimesE⟩

/-- **Unconditional At-Most-One-Exception Linear & Exponential Pencil Bounds (`π + α · e` and `π · e^α`)**:
Across all real algebraic numbers `α ∈ ℝ`, at most one slope makes `π + α · e` algebraic over `ℚ`,
and at most one exponent makes `π · exp(α)` algebraic over `ℚ` (`Subsingleton` permits an empty
exceptional set). -/
@[open_question, search_keys "pi + alpha * e transcendental pencil" "pi * exp(alpha) transcendental" "at most one algebraic combination of pi and e"]
def SingleExceptionAlgebraicPencilsForPiAndE : Prop :=
  {α : ℝ | IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (Real.pi + α * eulerNumber)}.Subsingleton ∧
  {α : ℝ | IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (Real.pi * Real.exp α)}.Subsingleton

theorem singleExceptionAlgebraicPencilsForPiAndE_proved :
    SingleExceptionAlgebraicPencilsForPiAndE :=
  ⟨subsingleton_algebraic_linear_pencil, subsingleton_algebraic_exp_scaled_pi⟩

/-- **Exact Non-Weakening Rank-Two Schanuel Equivalence at `(1, i · π)`**:
Schanuel's Conjecture specialized to `eulerPiTuple = (1, i · π)` holds **if and only if** `e` and
`π` are algebraically independent over `ℚ`. -/
@[open_question, search_keys "Schanuel conjecture (1, i*pi) equivalence" "Schanuel implies algebraic independence of e and pi" "SchanuelEulerPiClause"]
def SchanuelEulerPiExactEquivalence : Prop :=
  SchanuelEulerPiClause ↔ AlgebraicIndependentEulerPi

theorem schanuelEulerPiExactEquivalence_proved : SchanuelEulerPiExactEquivalence :=
  schanuelEulerPiClause_iff_algebraicIndependentEulerPi

/-! ## Open next questions in the vein -/

/-- **Irrationality of `π + e` (`Irrational (Real.pi + Real.exp 1)`)**:
Is `π + e` irrational? For arbitrary real pairs `(u, v)`, `additive_transcendence_degree_one_curve_barrier`
(`(u, v) = (e, q - e)`) shows that the abstract hypotheses `Transcendental ℚ u`, `Transcendental ℚ v`,
`LinearIndependent ℚ ![u, v]`, transcendence of `u * v`, `u - v`, and `u / v`, and
`Algebra.trdeg ℚ ℚ[u, v] = 1` do not force `Irrational (u + v)`; likewise
`rank_one_schanuel_exponential_model_barrier` replaces `π` by `ϖ = q - e` and `Complex.exp` by
`shearedExponentialHom ϖ`, satisfying the rank-one condition on the rational span
`{a + b · (i · ϖ) | a, b ∈ ℚ}` while `ϖ + e = q ∈ ℚ` (these witnesses do not exclude rank-one
exponential/logarithm methods for the actual `Complex.exp` and `π`). -/
@[open_question, search_keys "irrationality of pi + e" "pi + e irrational" "Irrational.irrational_e_plus_pi"]
def PiPlusEIrrational : Prop :=
  Irrational piPlusE

/-- **Irrationality of `π · e` (`Irrational (Real.pi * Real.exp 1)`)**:
Is `π · e` irrational? For arbitrary real pairs `(u, v)`,
`multiplicative_transcendence_degree_one_curve_barrier` (`(u, v) = (e, q / e)`, replacing `π` by
`q / e`) shows that the abstract hypotheses `Transcendental ℚ u`, `Transcendental ℚ v`,
`LinearIndependent ℚ ![(1 : ℝ), u, v]`, transcendence of `u + v`, `u - v`, and `u / v`, and
`Algebra.trdeg ℚ ℚ[u, v] = 1` do not force `Irrational (u * v)` (without excluding methods
specific to the actual constants `e` and `π`). -/
@[open_question, search_keys "irrationality of pi * e" "pi * e irrational" "Irrational.irrational_e_times_pi"]
def PiTimesEIrrational : Prop :=
  Irrational piTimesE

/-- **Transcendence of `π + e` (`Transcendental ℚ (Real.pi + Real.exp 1)`)**:
Is `π + e` transcendental over `ℚ`? By `piPlusE_transcendental_or_all_other_algebraic_slopes_transcendental`,
if `PiPlusETranscendental` failed, then `π + α · e` would be transcendental for every real algebraic
`α ≠ 1` (in particular `π - e` and `π · e` would both be transcendental). -/
@[open_question, search_keys "transcendence of pi + e" "pi + e transcendental" "Transcendental.exp_add_pi_transcendental"]
def PiPlusETranscendental : Prop :=
  Transcendental ℚ piPlusE

/-- **Algebraic Independence of `e` and `π` over `ℚ` (`AlgebraicIndependentEulerPi`)**:
Are Euler's number `e = Real.exp 1` and Archimedes' constant `π = Real.pi` algebraically independent
over `ℚ`? By `schanuelEulerPiClause_iff_algebraicIndependentEulerPi`, this is equivalent to
Schanuel's Conjecture at the rank-two tuple `(1, i · π)`, and by
`transcendental_aeval_of_algebraicIndependentEulerPi` it implies transcendence of `P(e, π)` for
every bivariate polynomial `P ∈ ℚ[X, Y]` with `1 ≤ P.totalDegree`. -/
@[open_question, search_keys "algebraic independence of e and pi" "Irrational.algebraicIndependent_e_pi" "e and pi algebraically independent"]
def EulerAndPiAlgebraicallyIndependent : Prop :=
  AlgebraicIndependentEulerPi

/-- **Irrationality of `π^e` (`Irrational (Real.pi ^ Real.exp 1)`)**:
Whereas Gelfond–Schneider (1934) and Nesterenko (1996) establish transcendence of `e^π` and
algebraic independence of `(π, e^π, Γ(1/4))`, the irrationality of `π^e = exp(e · log π)` remains
open (following from Schanuel's Conjecture at `(1, i · π, log π, e · log π)`). -/
@[open_question, search_keys "irrationality of pi^e" "pi^e irrational" "Irrational.irrational_pi_to_e"]
def PiToTheEIrrational : Prop :=
  Irrational piToTheE

/-- **Schanuel's Conjecture (S. Schanuel, 1960s; S. Lang, 1966)**:
For every `n : ℕ` and every `ℚ`-linearly independent tuple `z : Fin n → ℂ`, does the subalgebra
`ℚ[z₁, …, zₙ, exp(z₁), …, exp(zₙ)]` have transcendence degree at least `n` over `ℚ`? -/
@[open_question, search_keys "Schanuel's conjecture" "Schanuel conjecture transcendence degree" "Lang 1966 Schanuel"]
def FullSchanuelConjecture : Prop :=
  SchanuelConjecture

end TruthMines.PiPlusEAndHermiteLindemann
