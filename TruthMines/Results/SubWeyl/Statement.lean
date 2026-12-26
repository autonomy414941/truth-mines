module

public import TruthMines.Results.SubWeyl.Statement.Exponents
public import TruthMines.Results.SubWeyl.Statement.Integers
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Sub-Weyl bounds with arbitrary periodic coefficients over the field of discriminant eight

The series is indexed by all nonzero integral ideals of ℤ[√2]. The
unramified unitary Hecke character is specified on every nonzero
principal ideal. Two ideals of the same norm distinguish every positive
power, hence this is an infinite-order character even modulo norm twists.

Compare P. Söhne, J. Number Theory 66 (1997), p. 227, as stated in
H. Wu, arXiv:1604.08551v6, p. 3, immediately before Theorem 1.1.
For the classical numerical pairs see D. Milićević, arXiv:1407.4100v1,
§6, after (60). The Phillips word gives 229/1392, a saving of 1/464
over the Weyl exponent at fixed modulus, uniformly in power and height.
The bound uses the whole residue norm even when the modulus varies.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real

/-- The angular frequency at the first embedding. -/
def angleFreq (u : ℝ) (j : ℤ) : ℝ := π*j / log u

def beta (u : ℝ) (j : ℤ) : ℂ := ↑(angleFreq u j) * Complex.I

/-- The complex power of the absolute value off zero. -/
def absPower (ρ : ℂ) (x : ℝ) := Complex.exp (ρ * ↑(log |x|))

/-- The normalized analytic conductor up to constants depending on the field. -/
def height (u : ℝ) (j : ℤ) (t : ℝ) :=
  (2 + |angleFreq u j-t|) * (2 + |-angleFreq u j-t|)

open DiscEight

/-- The ordinary, finite-part L-series summand. -/
def idealTerm (ψ : Ideal R →*₀ ℂ) (j : ℤ) (s : ℂ) (I : NonzeroIdeal) : ℂ :=
  ψ I.val ^ j * absPower (-s) (index I.val : ℝ)

abbrev Coefficients (q : NonzeroIdeal) := R ⧸ q.val → ℂ

def Invariant (q : NonzeroIdeal) (a : Coefficients q) : Prop :=
  ∀ (v : Rˣ) (z : R),
    a (Ideal.Quotient.mk q.val ((v:R)*z)) = a (Ideal.Quotient.mk q.val z)

/-- Root mean square on the complete residue ring, including nonunits. -/
def residueNorm (q : NonzeroIdeal) (a : Coefficients q) : ℝ :=
  √((∑' r, ‖a r‖^2) / (index q.val : ℝ))

def rayTerm (ψ : Ideal R →*₀ ℂ) (g : NonzeroIdeal → R)
    (q : NonzeroIdeal) (a : Coefficients q) (j : ℤ) (s : ℂ) (I : NonzeroIdeal) : ℂ :=
  a (Ideal.Quotient.mk q.val (g I)) * idealTerm ψ j s I

abbrev Values := (q : NonzeroIdeal) → Coefficients q → ℤ → ℂ → ℂ

def Continues (ψ : Ideal R →*₀ ℂ) (g : NonzeroIdeal → R) (L : Values) : Prop :=
  ∀ q a, Invariant q a → ∀ j, j ≠ 0 → Differentiable ℂ (L q a j) ∧
    ∀ s : ℂ, 1 < s.re → HasSum (rayTerm ψ g q a j s) (L q a j s)

/-- Simultaneous conductor bound. The first term has no factor depending
on the archimedean parameters apart from the arbitrarily small loss. -/
def rayBound (δ ε : ℝ) (q : NonzeroIdeal) (j : ℤ) (t : ℝ) : ℝ :=
  let Q := (index q.val : ℝ)
  let C := Q * height u₀ j t
  (√Q + C^δ) * C^ε

open scoped ComplexConjugate in
def OrthogonalRows (q : NonzeroIdeal) {N : ℕ} (a : Fin N → Coefficients q) : Prop :=
  (∀ i, Invariant q (a i)) ∧
  (∀ i, residueNorm q (a i) ≤ 1) ∧
  ∀ i k, i ≠ k → (∑' r, a i r * conj (a k r)) = 0

/-- Uniformity in every period ideal, angular power and height, also
for every orthogonal list of residue functions of RMS at most one. -/
def Estimates (L : Values) (δ ε D : ℝ) : Prop :=
  ∀ (q : NonzeroIdeal) (j : ℤ), j ≠ 0 → ∀ t : ℝ,
    (∀ a, Invariant q a →
      ‖L q a j (1/2 + t*Complex.I)‖ ≤ residueNorm q a * (D * rayBound δ ε q j t)) ∧
    (∀ (N : ℕ) (a : Fin N → Coefficients q), OrthogonalRows q a →
      (∑ i, ‖L q (a i) j (1/2 + t*Complex.I)‖^2) ≤ (D * rayBound δ ε q j t)^2)

/-- The same ideal character, generators and analytic continuations
work for all exponent pairs, losses, periods and orthogonal lists. -/
def Claim.raySubWeyl : Prop :=
  ∃ ψ : Ideal R →*₀ ℂ,
    (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
      absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
    (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
    (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
      ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n) ∧
    (∀ I : NonzeroIdeal, 0 < index I.val) ∧
    (∀ z : R, (index (Ideal.span {z}) : ℝ) = |x₁ z| * |x₂ z|) ∧
    ∃ g : NonzeroIdeal → R, (∀ I, Ideal.span {g I} = I.val) ∧
    ∃ L : Values, Continues ψ g L ∧
      ∀ (w : Word) (ε : ℝ), 0 < ε → ∃ D : ℝ, 0 < D ∧ Estimates L w.pair.central ε D

end TruthMines.Results.SubWeyl
