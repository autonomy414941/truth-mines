import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.Integral

/-!
# Foundational Definitions for `π + e`, `π · e`, Hermite–Lindemann, and Schanuel's Conjecture

Formalizes the real and complex constants surrounding Euler's number `e = exp 1` and Archimedes'
constant `π`, the classical open irrationality and algebraic-independence statements for `π + e`,
`π · e`, `π - e`, `π / e`, `π^e`, and `(e, π)`, the rank-stratified formulation of Schanuel's
Conjecture over `ℚ`, and foundational field-closure and base-ring (`ℤ` vs. `ℚ`) equivalences for
algebraicity and transcendence.
-/

set_option autoImplicit false

noncomputable section

open scoped Polynomial

namespace TruthMines.PiPlusEAndHermiteLindemann

/-! ## Classical Constants Built from `π` and `e` -/

/-- Euler's number `e = exp(1) ∈ ℝ`. -/
def eulerNumber : ℝ := Real.exp 1

/-- Complex Euler's number `e = exp(1) ∈ ℂ`. -/
def complexEulerNumber : ℂ := Complex.exp 1

/-- The sum `π + e ∈ ℝ`, whose irrationality is one of the oldest open problems in
transcendental number theory. -/
def piPlusE : ℝ := Real.pi + Real.exp 1

/-- The product `π · e ∈ ℝ`, whose irrationality is open in tandem with `π + e`. -/
def piTimesE : ℝ := Real.pi * Real.exp 1

/-- The difference `π - e ∈ ℝ`. -/
def piMinusE : ℝ := Real.pi - Real.exp 1

/-- The quotient `π / e ∈ ℝ`. -/
def piDivE : ℝ := Real.pi / Real.exp 1

/-- Gelfond's constant `e^π = exp(π) ∈ ℝ`. -/
def eToThePi : ℝ := Real.exp Real.pi

/-- The exponential `π^e ∈ ℝ`. -/
def piToTheE : ℝ := Real.pi ^ Real.exp 1

/-- The self-exponential `π^π ∈ ℝ`. -/
def piToThePi : ℝ := Real.pi ^ Real.pi

@[simp]
theorem complexEulerNumber_eq_ofReal : complexEulerNumber = (eulerNumber : ℂ) := by
  unfold complexEulerNumber eulerNumber
  exact (Complex.ofReal_exp 1).symm

theorem eulerNumber_pos : 0 < eulerNumber := Real.exp_pos 1

theorem eulerNumber_ne_zero : eulerNumber ≠ 0 := eulerNumber_pos.ne'

/-! ## Base-Ring (`ℤ` vs. `ℚ`) and Complex-Cast Equivalences -/

/-- Over a `ℚ`-algebra `A`, algebraicity over `ℤ` coincides with algebraicity over `ℚ`. -/
theorem isAlgebraic_int_iff_rat {A : Type*} [CommRing A] [Algebra ℚ A] {x : A} :
    IsAlgebraic ℤ x ↔ IsAlgebraic ℚ x :=
  IsFractionRing.isAlgebraic_iff ℤ ℚ A

/-- Over a `ℚ`-algebra `A`, transcendence over `ℤ` coincides with transcendence over `ℚ`. -/
theorem transcendental_int_iff_rat {A : Type*} [CommRing A] [Algebra ℚ A] {x : A} :
    Transcendental ℤ x ↔ Transcendental ℚ x := by
  unfold Transcendental
  rw [isAlgebraic_int_iff_rat]

/-- Real-to-complex algebraicity invariance over `ℚ`. -/
theorem isAlgebraic_complex_ofReal_iff (x : ℝ) :
    IsAlgebraic ℚ (x : ℂ) ↔ IsAlgebraic ℚ x := by
  simpa using (isAlgebraic_algebraMap_iff (S := ℝ) (A := ℂ) Complex.ofReal_injective (a := x))

/-- Real-to-complex transcendence invariance over `ℚ`. -/
theorem transcendental_complex_ofReal_iff (x : ℝ) :
    Transcendental ℚ (x : ℂ) ↔ Transcendental ℚ x := by
  unfold Transcendental
  rw [isAlgebraic_complex_ofReal_iff]

/-! ## Subfield Closure of Algebraic Numbers over a Field -/

/-- Membership in `algebraicClosure K E` characterizes `IsAlgebraic K x`. -/
theorem mem_algebraicClosure_iff_isAlgebraic {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) : x ∈ algebraicClosure K E ↔ IsAlgebraic K x :=
  isAlgebraic_iff_isIntegral.symm

theorem isAlgebraic_add {K E : Type*} [Field K] [Field E] [Algebra K E] {x y : E}
    (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) : IsAlgebraic K (x + y) := by
  rw [← mem_algebraicClosure_iff_isAlgebraic] at hx hy ⊢
  exact (algebraicClosure K E).add_mem hx hy

theorem isAlgebraic_sub {K E : Type*} [Field K] [Field E] [Algebra K E] {x y : E}
    (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) : IsAlgebraic K (x - y) := by
  rw [← mem_algebraicClosure_iff_isAlgebraic] at hx hy ⊢
  exact (algebraicClosure K E).sub_mem hx hy

theorem isAlgebraic_neg {K E : Type*} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : IsAlgebraic K x) : IsAlgebraic K (-x) := by
  rw [← mem_algebraicClosure_iff_isAlgebraic] at hx ⊢
  exact (algebraicClosure K E).neg_mem hx

theorem isAlgebraic_mul {K E : Type*} [Field K] [Field E] [Algebra K E] {x y : E}
    (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) : IsAlgebraic K (x * y) := by
  rw [← mem_algebraicClosure_iff_isAlgebraic] at hx hy ⊢
  exact (algebraicClosure K E).mul_mem hx hy

theorem isAlgebraic_inv {K E : Type*} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : IsAlgebraic K x) : IsAlgebraic K x⁻¹ := by
  rw [← mem_algebraicClosure_iff_isAlgebraic] at hx ⊢
  exact (algebraicClosure K E).inv_mem hx

theorem isAlgebraic_div {K E : Type*} [Field K] [Field E] [Algebra K E] {x y : E}
    (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) : IsAlgebraic K (x / y) := by
  rw [← mem_algebraicClosure_iff_isAlgebraic] at hx hy ⊢
  exact (algebraicClosure K E).div_mem hx hy

/-- The imaginary unit `Complex.I` is algebraic over `ℚ`. -/
theorem isAlgebraic_complex_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have hc : (Polynomial.X ^ 2 + 1 : ℚ[X]).coeff 0 = 0 := by rw [h]; simp
    norm_num at hc
  · simp [Complex.I_sq]

/-! ## Schanuel's Conjecture and Algebraic Independence of `(e, π)` -/

/-- The combined generator set `{z₁, …, zₙ, exp(z₁), …, exp(zₙ)} ⊆ ℂ` of a complex `n`-tuple `z`. -/
def schanuelGenerators {n : ℕ} (z : Fin n → ℂ) : Set ℂ :=
  Set.range z ∪ Set.range (fun i => Complex.exp (z i))

/-- The `ℚ`-subalgebra `ℚ[z₁, …, zₙ, exp(z₁), …, exp(zₙ)] ≤ ℂ` attached to `z : Fin n → ℂ`. -/
def schanuelSubalgebra {n : ℕ} (z : Fin n → ℂ) : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ (schanuelGenerators z)

/-- **Schanuel's Clause at a Specific Tuple `z : Fin n → ℂ`**:
If `z₁, …, zₙ` are `ℚ`-linearly independent over `ℚ`, then `ℚ[z₁, …, zₙ, e^{z₁}, …, e^{zₙ}]`
has transcendence degree at least `n` over `ℚ`. -/
def SchanuelClauseAt {n : ℕ} (z : Fin n → ℂ) : Prop :=
  LinearIndependent ℚ z → (n : Cardinal) ≤ Algebra.trdeg ℚ (schanuelSubalgebra z)

/-- **Rank-`n` Schanuel Clause**: Schanuel's inequality holds for all `ℚ`-linearly independent
`n`-tuples in `ℂ`. -/
def SchanuelRankClause (n : ℕ) : Prop :=
  ∀ z : Fin n → ℂ, SchanuelClauseAt z

/-- **Schanuel's Conjecture** (S. Schanuel, 1960s, recorded in S. Lang, *Introduction to
Transcendental Numbers*, 1966, pp. 30–31): for every `n : ℕ` and every `ℚ`-linearly independent
tuple `z : Fin n → ℂ`, `trdeg_ℚ ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ}) ≥ n`. -/
def SchanuelConjecture : Prop :=
  ∀ n : ℕ, SchanuelRankClause n

/-- The canonical Euler–Archimedes rank-two tuple `(1, i · π) : Fin 2 → ℂ`, whose exponentials
are `(e, -1)`. -/
def eulerPiTuple : Fin 2 → ℂ :=
  ![(1 : ℂ), Complex.I * (Real.pi : ℂ)]

/-- Schanuel's Conjecture specialized to the rank-two tuple `(1, i · π)`. -/
def SchanuelEulerPiClause : Prop :=
  SchanuelClauseAt eulerPiTuple

/-- Algebraic independence over `ℚ` of `(e, π)` in `ℝ`. -/
def AlgebraicIndependentEulerPi : Prop :=
  AlgebraicIndependent ℚ ![(Real.exp 1 : ℝ), Real.pi]

/-- Algebraic independence over `ℚ` of `(e, π)` viewed in `ℂ`. -/
def AlgebraicIndependentComplexEulerPi : Prop :=
  AlgebraicIndependent ℚ ![(Complex.exp 1 : ℂ), (Real.pi : ℂ)]

/-- The real pair `(e, π)` is algebraically independent over `ℚ` if and only if its complex cast
is algebraically independent over `ℚ`. -/
theorem algebraicIndependentEulerPi_iff_complex :
    AlgebraicIndependentEulerPi ↔ AlgebraicIndependentComplexEulerPi := by
  unfold AlgebraicIndependentEulerPi AlgebraicIndependentComplexEulerPi AlgebraicIndependent
  let f : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hf : Function.Injective f := Complex.ofReal_injective
  have haeval :
      (MvPolynomial.aeval ![(Complex.exp 1 : ℂ), (Real.pi : ℂ)] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ) =
      f.comp (MvPolynomial.aeval ![(Real.exp 1 : ℝ), Real.pi]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, Complex.ofReal_exp]
  rw [haeval, AlgHom.coe_comp]
  exact (Function.Injective.of_comp_iff hf _).symm

end TruthMines.PiPlusEAndHermiteLindemann

end
