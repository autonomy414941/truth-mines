import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Frobenius-Bidegree First-Order Jet Collapse and Univariate Stepanov Closure Bounds

Characteristic-`p` structural obstructions for Frobenius-twisted auxiliary polynomial systems on
projective subsets and arcs:
- Partial derivatives annihilate `p`-th powers (`pderiv_pow_charP_eq_zero`), collapsing first-order
  Hasse-jet vanishing of Frobenius-bidegree `(1, d₁)` forms `∑ j, X_j Q_j^p` on any subset `G` to
  simultaneous degree-`d₁` vanishing `Q_j|_G = 0` (`frobeniusBidegreeLinear_jet_vanish_iff`).
- Along the Frobenius-twisted rational curve `(1, t, …, t^{k+1}, t^p)`, the bidegree-`(2, 2)` form
  `(X_{k+2} X_0^p - X_0 X_1^p)^2` vanishes together with all first partial derivatives
  (`frobeniusCurveBidegreeTwo_jet_vanish`).
- Repeated binary linear factors lie in the span of squarefree binary quadratic products
  (`binary_quadratic_repeated_in_squarefree_span`), and curve-free univariate Frobenius-bidegree
  dimension counts satisfy `(d₀ + 1)(d₁ + 1) ≤ d₀ + q₀ d₁ + 1` whenever `d₀ < q₀`
  (`stepanov_univariate_bidegree_closure_obstruction`).
-/

namespace TruthMines.CatalecticantCubicArcRigidity

open MvPolynomial

section FrobeniusTensorCollapse

variable {R : Type*} [CommRing R] {σ : Type*}

/-- Helper: Leibniz power rule for `Q ^ (n + 1)` under any `R`-derivation `D`. -/
lemma derivation_pow_succ_eq (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (Q : MvPolynomial σ R) :
    ∀ n : ℕ, D (Q ^ (n + 1)) = C ((n + 1 : ℕ) : R) * Q ^ n * D Q
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ Q (n + 1), D.leibniz (Q ^ (n + 1)) Q, smul_eq_mul, smul_eq_mul,
          derivation_pow_succ_eq D Q n]
      simp only [Nat.cast_add, Nat.cast_one, C_add, C_1]
      ring

/-- Over any commutative ring of characteristic `p`, `∂_i (Q^p) = 0`. -/
theorem pderiv_pow_charP_eq_zero (p : ℕ) [CharP R p] (i : σ) (Q : MvPolynomial σ R) :
    pderiv i (Q ^ p) = 0 := by
  rcases p with _ | m
  · simp
  · rw [derivation_pow_succ_eq (pderiv i) Q m]
    have hcast : ((m + 1 : ℕ) : R) = 0 := CharP.cast_eq_zero R (m + 1)
    rw [hcast, C_0, zero_mul, zero_mul]

/-- Definition of a Frobenius-bidegree `(1, d₁)` polynomial `∑ j, X_j * (Q_j)^p`. -/
noncomputable def frobeniusBidegreeLinearForm [Fintype σ] (p : ℕ) (Q : σ → MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ j : σ, X j * (Q j) ^ p

/-- The `i`-th partial derivative of `∑ j, X_j * (Q_j)^p` in char `p` is `(Q_i)^p`. -/
theorem pderiv_frobeniusBidegreeLinearForm [Fintype σ] [DecidableEq σ] (p : ℕ) [CharP R p]
    (Q : σ → MvPolynomial σ R) (i : σ) :
    pderiv i (frobeniusBidegreeLinearForm p Q) = (Q i) ^ p := by
  classical
  unfold frobeniusBidegreeLinearForm
  rw [map_sum]
  have hterm : ∀ j : σ,
      pderiv i (X j * (Q j) ^ p) = (if j = i then (Q j) ^ p else 0) := by
    intro j
    rw [(pderiv i).leibniz (X j) ((Q j) ^ p), smul_eq_mul, smul_eq_mul,
        pderiv_pow_charP_eq_zero p i (Q j), mul_zero, zero_add, pderiv_X]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hterm]
  simp

/-- Every second partial derivative of `∑ j, X_j * (Q_j)^p` vanishes identically. -/
theorem pderiv_pderiv_frobeniusBidegreeLinearForm_eq_zero [Fintype σ] [DecidableEq σ] (p : ℕ) [CharP R p]
    (Q : σ → MvPolynomial σ R) (i₁ i₂ : σ) :
    pderiv i₁ (pderiv i₂ (frobeniusBidegreeLinearForm p Q)) = 0 := by
  rw [pderiv_frobeniusBidegreeLinearForm p Q i₂]
  exact pderiv_pow_charP_eq_zero p i₁ (Q i₂)

/-- Over a field of characteristic `p > 0`, order-2 jet vanishing of
`P = ∑ j, X_j * (Q_j)^p` on a subset `G` holds iff every `Q_i` vanishes on `G`. -/
theorem frobeniusBidegreeLinear_jet_vanish_iff {F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (p : ℕ) [CharP F p] (hp : 0 < p) (Q : σ → MvPolynomial σ F) (G : Set (σ → F)) :
    (∀ v ∈ G, eval v (frobeniusBidegreeLinearForm p Q) = 0 ∧
      ∀ i : σ, eval v (pderiv i (frobeniusBidegreeLinearForm p Q)) = 0) ↔
    (∀ i : σ, ∀ v ∈ G, eval v (Q i) = 0) := by
  constructor
  · intro h i v hv
    have hi := (h v hv).2 i
    rw [pderiv_frobeniusBidegreeLinearForm p Q i, map_pow] at hi
    by_contra hnz
    exact pow_ne_zero p hnz hi
  · intro h v hv
    refine ⟨?_, ?_⟩
    · unfold frobeniusBidegreeLinearForm
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_mul, map_pow, h j v hv, zero_pow (Nat.ne_of_gt hp), mul_zero]
    · intro i
      rw [pderiv_frobeniusBidegreeLinearForm p Q i, map_pow, h i v hv, zero_pow (Nat.ne_of_gt hp)]

end FrobeniusTensorCollapse

section FrobeniusCurveNullity

/-- Point `(1, t, t^2, …, t^{k+1}, t^p)` on the Frobenius-twisted curve in `R^(k + 3)`. -/
def frobeniusCurvePoint {R : Type*} [CommRing R] (p k : ℕ) (t : R) (i : Fin (k + 3)) : R :=
  if i.1 = k + 2 then t ^ p else t ^ i.1

/-- Explicit Frobenius-bidegree `(2, 2)` form `(X_{k+2} X_0^p - X_0 X_1^p)^2`. -/
noncomputable def frobeniusCurveBidegreeTwoForm {R : Type*} [CommRing R] (p k : ℕ) :
    MvPolynomial (Fin (k + 3)) R :=
  (X ⟨k + 2, Nat.lt_succ_self (k + 2)⟩ * (X ⟨0, Nat.zero_lt_succ (k + 2)⟩) ^ p -
   X ⟨0, Nat.zero_lt_succ (k + 2)⟩ * (X ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (k + 1))⟩) ^ p) ^ 2

/-- `frobeniusCurveBidegreeTwoForm` vanishes with all first partial derivatives along
the Frobenius curve `frobeniusCurvePoint` over every commutative ring `R`. -/
theorem frobeniusCurveBidegreeTwo_jet_vanish {R : Type*} [CommRing R] (p k : ℕ) (t : R) :
    eval (frobeniusCurvePoint p k t) (frobeniusCurveBidegreeTwoForm (R := R) p k) = 0 ∧
    ∀ j : Fin (k + 3),
      eval (frobeniusCurvePoint p k t) (pderiv j (frobeniusCurveBidegreeTwoForm (R := R) p k)) = 0 := by
  set L : MvPolynomial (Fin (k + 3)) R :=
    X ⟨k + 2, Nat.lt_succ_self (k + 2)⟩ * (X ⟨0, Nat.zero_lt_succ (k + 2)⟩) ^ p -
    X ⟨0, Nat.zero_lt_succ (k + 2)⟩ * (X ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (k + 1))⟩) ^ p
  have hL : eval (frobeniusCurvePoint p k t) L = 0 := by
    have h0 : ¬ ((0 : ℕ) = k + 2) := by omega
    have h1 : ¬ ((1 : ℕ) = k + 2) := by omega
    simp only [L, map_sub, map_mul, map_pow, eval_X, frobeniusCurvePoint, ↓reduceIte, h0, h1,
               pow_zero, pow_one, one_pow, mul_one, one_mul, sub_self]
  refine ⟨?_, ?_⟩
  · change eval (frobeniusCurvePoint p k t) (L ^ 2) = 0
    rw [map_pow, hL]
    ring
  · intro j
    change eval (frobeniusCurvePoint p k t) (pderiv j (L ^ 2)) = 0
    have hsq : L ^ 2 = L * L := sq L
    rw [hsq, (pderiv j).leibniz L L, smul_eq_mul, map_add, map_mul, hL]
    ring

end FrobeniusCurveNullity

section UnivariateStepanovClosure

/-- Repeated-factor Hasse-multiplicity-2 binary quadratic `(a₁ x + b₁ y)^2` lies
in the `F`-linear span of two squarefree Chowdhury products `(a₁ x + b₁ y)(a₂ x + b₂ y)`
and `(a₁ x + b₁ y)(a₃ x + b₃ y)` whenever `a₂ b₃ - a₃ b₂ ≠ 0`. -/
theorem binary_quadratic_repeated_in_squarefree_span {F : Type*} [Field F]
    (a₁ b₁ a₂ b₂ a₃ b₃ : F) (h23 : a₂ * b₃ - a₃ * b₂ ≠ 0) :
    ∃ c₁₂ c₁₃ : F, ∀ x y : F,
      (a₁ * x + b₁ * y) ^ 2 =
        c₁₂ * ((a₁ * x + b₁ * y) * (a₂ * x + b₂ * y)) +
        c₁₃ * ((a₁ * x + b₁ * y) * (a₃ * x + b₃ * y)) := by
  let Δ := a₂ * b₃ - a₃ * b₂
  refine ⟨-(a₃ * b₁ - a₁ * b₃) * Δ⁻¹, -(a₁ * b₂ - a₂ * b₁) * Δ⁻¹, ?_⟩
  intro x y
  have hlin : Δ * (a₁ * x + b₁ * y) ^ 2 =
      -(a₃ * b₁ - a₁ * b₃) * ((a₁ * x + b₁ * y) * (a₂ * x + b₂ * y)) +
      -(a₁ * b₂ - a₂ * b₁) * ((a₁ * x + b₁ * y) * (a₃ * x + b₃ * y)) := by
    dsimp [Δ]
    ring
  calc
    (a₁ * x + b₁ * y) ^ 2 = Δ⁻¹ * (Δ * (a₁ * x + b₁ * y) ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ h23, one_mul]
    _ = -(a₃ * b₁ - a₁ * b₃) * Δ⁻¹ * ((a₁ * x + b₁ * y) * (a₂ * x + b₂ * y)) +
        -(a₁ * b₂ - a₂ * b₁) * Δ⁻¹ * ((a₁ * x + b₁ * y) * (a₃ * x + b₃ * y)) := by
      rw [hlin]
      ring

/-- Curve-free 1D Stepanov Frobenius-bidegree closure inequality:
for all `d₀ < q₀` and `d₁`, `(d₀ + 1)(d₁ + 1) ≤ d₀ + q₀ d₁ + 1`. -/
theorem stepanov_univariate_bidegree_closure_obstruction (q₀ d₀ d₁ : ℕ) (hd₀ : d₀ < q₀) :
    (d₀ + 1) * (d₁ + 1) ≤ d₀ + q₀ * d₁ + 1 := by
  have h1 : d₀ + 1 ≤ q₀ := Nat.succ_le_of_lt hd₀
  have h2 : (d₀ + 1) * d₁ ≤ q₀ * d₁ := Nat.mul_le_mul_right d₁ h1
  linarith

/-- Equality in `(d₀ + 1)(d₁ + 1) ≤ d₀ + q₀ d₁ + 1` (under `d₀ < q₀`) holds iff
`d₁ = 0` or `d₀ + 1 = q₀`. -/
theorem stepanov_univariate_bidegree_closure_eq_iff (q₀ d₀ d₁ : ℕ) (_hd₀ : d₀ < q₀) :
    (d₀ + 1) * (d₁ + 1) = d₀ + q₀ * d₁ + 1 ↔ d₁ = 0 ∨ d₀ + 1 = q₀ := by
  constructor
  · intro heq
    have hmul : (d₀ + 1) * d₁ = q₀ * d₁ := by linarith
    rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
    · exact Or.inl rfl
    · exact Or.inr (Nat.eq_of_mul_eq_mul_right hd₁ hmul)
  · rintro (rfl | hq)
    · ring
    · rw [← hq]; ring

end UnivariateStepanovClosure

end TruthMines.CatalecticantCubicArcRigidity
