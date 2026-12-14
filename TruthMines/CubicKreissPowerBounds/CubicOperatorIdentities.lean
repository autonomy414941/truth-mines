import TruthMines.CubicKreissPowerBounds.Defs
import TruthMines.CubicKreissPowerBounds.HigherPowerCauchy
import TruthMines.CubicKreissPowerBounds.QuadraticSharpBanach

/-!
# Algebraic Operator Identities and Reductions for Cubic-Annihilated Operators

Exact Newton-basis resolvent and power decompositions, quadratic cancellation of exterior roots,
small-disk (`max ‖aⱼ‖ ≤ 1 / 4`) Cayley–Hamilton power bounds, and three-point / two-point-plus-one
exterior resolvent norm inequalities for operators annihilated by a cubic polynomial on an
arbitrary complex Banach space.
-/

set_option autoImplicit false

open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section NewtonBasis

/-- Second-order divided difference `[a₁, a₂, a₃](X ^ k)` defined recursively so that
`dividedDiff2 a₁ a₂ a₃ (k + 1) = a₃ * dividedDiff2 a₁ a₂ a₃ k + dividedDiff a₂ a₁ k`. -/
def dividedDiff2 (a₁ a₂ a₃ : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => a₃ * dividedDiff2 a₁ a₂ a₃ k + dividedDiff a₂ a₁ k

@[simp]
theorem dividedDiff2_zero (a₁ a₂ a₃ : ℂ) : dividedDiff2 a₁ a₂ a₃ 0 = 0 := rfl

@[simp]
theorem dividedDiff2_one (a₁ a₂ a₃ : ℂ) : dividedDiff2 a₁ a₂ a₃ 1 = 0 := by
  simp [dividedDiff2]

@[simp]
theorem dividedDiff2_two (a₁ a₂ a₃ : ℂ) : dividedDiff2 a₁ a₂ a₃ 2 = 1 := by
  simp [dividedDiff2]

theorem dividedDiff2_succ (a₁ a₂ a₃ : ℂ) (k : ℕ) :
    dividedDiff2 a₁ a₂ a₃ (k + 1) = a₃ * dividedDiff2 a₁ a₂ a₃ k + dividedDiff a₂ a₁ k := rfl

/-- Pairwise moment coefficient `M_{bc}` appearing in the three-point and two-point-plus-identity
resolvent decompositions of `A ^ k`. -/
def cubicPairMoment (a₁ a₂ a₃ : ℂ) (k : ℕ) (wb wc : ℂ) : ℂ :=
  a₁ ^ k - dividedDiff a₂ a₁ k * (wb + wc - a₂ - a₃) +
    dividedDiff2 a₁ a₂ a₃ k * ((wb - a₃) * (wc - a₃))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Linear shifts `A - u • 1` and `A - v • 1` commute in `E →L[ℂ] E`. -/
theorem linear_sub_smul_comm (A : E →L[ℂ] E) (u v : ℂ) :
    (A - u • (1 : E →L[ℂ] E)) * (A - v • (1 : E →L[ℂ] E)) =
      (A - v • (1 : E →L[ℂ] E)) * (A - u • (1 : E →L[ℂ] E)) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
    smul_smul, mul_comm u v]
  abel

/-- Transposition of the first two linear factors of a cubic operator annihilation relation. -/
theorem cubic_factors_perm₁₂ {A : E →L[ℂ] E} {a₁ a₂ a₃ : ℂ}
    (h : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0) :
    (A - a₂ • (1 : E →L[ℂ] E)) * (A - a₁ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0 := by
  rwa [linear_sub_smul_comm A a₂ a₁]

/-- Transposition of the last two linear factors of a cubic operator annihilation relation. -/
theorem cubic_factors_perm₂₃ {A : E →L[ℂ] E} {a₁ a₂ a₃ : ℂ}
    (h : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0) :
    (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₃ • (1 : E →L[ℂ] E)) *
      (A - a₂ • (1 : E →L[ℂ] E)) = 0 := by
  rw [mul_assoc, linear_sub_smul_comm A a₃ a₂, ← mul_assoc]
  exact h

/-- Exact Newton-basis expansion of `A ^ k` for an operator satisfying
`(A - a₁ • 1) * (A - a₂ • 1) * (A - a₃ • 1) = 0`. -/
theorem pow_eq_newton_cubic {A : E →L[ℂ] E} {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0) (k : ℕ) :
    A ^ k =
      a₁ ^ k • (1 : E →L[ℂ] E) +
        dividedDiff a₂ a₁ k • (A - a₁ • (1 : E →L[ℂ] E)) +
        dividedDiff2 a₁ a₂ a₃ k •
          ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
  have hA1 : A = a₁ • (1 : E →L[ℂ] E) + (A - a₁ • (1 : E →L[ℂ] E)) := by abel
  have hAN₁ : A * (A - a₁ • (1 : E →L[ℂ] E)) =
      a₂ • (A - a₁ • (1 : E →L[ℂ] E)) +
        (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) := by
    calc A * (A - a₁ • (1 : E →L[ℂ] E))
        = (a₂ • (1 : E →L[ℂ] E) + (A - a₂ • (1 : E →L[ℂ] E))) *
            (A - a₁ • (1 : E →L[ℂ] E)) := by congr 1; abel
      _ = a₂ • (A - a₁ • (1 : E →L[ℂ] E)) +
            (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) := by
          rw [add_mul, smul_mul_assoc, one_mul, linear_sub_smul_comm A a₂ a₁]
  have hAN₂ : A * ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) =
      a₃ • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
    have hzero : (A - a₃ • (1 : E →L[ℂ] E)) *
        ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) = 0 := by
      rw [← mul_assoc, linear_sub_smul_comm A a₃ a₁, mul_assoc,
        linear_sub_smul_comm A a₃ a₂, ← mul_assoc]
      exact hfac
    calc A * ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)))
        = (a₃ • (1 : E →L[ℂ] E) + (A - a₃ • (1 : E →L[ℂ] E))) *
            ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
          congr 1; abel
      _ = a₃ • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
          rw [add_mul, smul_mul_assoc, one_mul, hzero, add_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, mul_add, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hAN₁,
      mul_smul_comm, hAN₂]
    nth_rw 1 [hA1]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, pow_succ',
      mul_comm (a₁ ^ k) a₁, dividedDiff_succ, dividedDiff2_succ, add_smul, add_smul,
      mul_comm (dividedDiff a₂ a₁ k) a₂, mul_comm (dividedDiff2 a₁ a₂ a₃ k) a₃]
    abel

/-- Exact Newton-basis expansion of `((w - a₁)(w - a₂)(w - a₃)) • resolvent A w`. -/
theorem cubic_resolvent_newton_eq {A : E →L[ℂ] E} {a₁ a₂ a₃ w : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hw : w ∈ resolventSet ℂ A) :
    ((w - a₁) * (w - a₂) * (w - a₃)) • resolvent A w =
      (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) +
        (w - a₃) • (A - a₁ • (1 : E →L[ℂ] E)) +
        ((w - a₂) * (w - a₃)) • (1 : E →L[ℂ] E) := by
  let Q : E →L[ℂ] E :=
    (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) +
      (w - a₃) • (A - a₁ • (1 : E →L[ℂ] E)) +
      ((w - a₂) * (w - a₃)) • (1 : E →L[ℂ] E)
  have hmul : (algebraMap ℂ (E →L[ℂ] E) w - A) * Q =
      ((w - a₁) * (w - a₂) * (w - a₃)) • (1 : E →L[ℂ] E) := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hw1 : w • (1 : E →L[ℂ] E) - A =
        (w - a₁) • (1 : E →L[ℂ] E) - (A - a₁ • (1 : E →L[ℂ] E)) := by
      rw [sub_smul]; abel
    have hw2 : (w • (1 : E →L[ℂ] E) - A) * (A - a₁ • (1 : E →L[ℂ] E)) =
        (w - a₂) • (A - a₁ • (1 : E →L[ℂ] E)) -
          (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) := by
      have hsub : w • (1 : E →L[ℂ] E) - A =
          (w - a₂) • (1 : E →L[ℂ] E) - (A - a₂ • (1 : E →L[ℂ] E)) := by
        rw [sub_smul]; abel
      rw [hsub, sub_mul, smul_mul_assoc, one_mul, linear_sub_smul_comm A a₂ a₁]
    have hw3 : (w • (1 : E →L[ℂ] E) - A) *
        ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) =
        (w - a₃) • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
      have hsub : w • (1 : E →L[ℂ] E) - A =
          (w - a₃) • (1 : E →L[ℂ] E) - (A - a₃ • (1 : E →L[ℂ] E)) := by
        rw [sub_smul]; abel
      have hzero : (A - a₃ • (1 : E →L[ℂ] E)) *
          ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) = 0 := by
        rw [← mul_assoc, linear_sub_smul_comm A a₃ a₁, mul_assoc,
          linear_sub_smul_comm A a₃ a₂, ← mul_assoc]
        exact hfac
      rw [hsub, sub_mul, smul_mul_assoc, one_mul, hzero, sub_zero]
    dsimp only [Q]
    rw [mul_add, mul_add, hw3, mul_smul_comm, hw2, mul_smul_comm, mul_one]
    nth_rw 1 [hw1]
    have h1 : (w - a₃) • ((w - a₂) • (A - a₁ • (1 : E →L[ℂ] E)) -
        (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) =
        ((w - a₂) * (w - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) -
          (w - a₃) • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
      rw [smul_sub, smul_smul, mul_comm (w - a₃) (w - a₂)]
    have h2 : ((w - a₂) * (w - a₃)) • ((w - a₁) • (1 : E →L[ℂ] E) -
        (A - a₁ • (1 : E →L[ℂ] E))) =
        ((w - a₁) * (w - a₂) * (w - a₃)) • (1 : E →L[ℂ] E) -
          ((w - a₂) * (w - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) := by
      rw [smul_sub, smul_smul]
      have hsc : (w - a₂) * (w - a₃) * (w - a₁) = (w - a₁) * (w - a₂) * (w - a₃) := by ring
      rw [hsc]
    rw [h1, h2]
    abel
  calc ((w - a₁) * (w - a₂) * (w - a₃)) • resolvent A w
      = resolvent A w * (((w - a₁) * (w - a₂) * (w - a₃)) • (1 : E →L[ℂ] E)) := by
          rw [mul_smul_comm, mul_one]
    _ = resolvent A w * ((algebraMap ℂ (E →L[ℂ] E) w - A) * Q) := by rw [hmul]
    _ = (resolvent A w * (algebraMap ℂ (E →L[ℂ] E) w - A)) * Q := by rw [mul_assoc]
    _ = Q := by rw [TruthMines.Core.resolvent_mul_eq_one hw, one_mul]

/-- Exact three-point exterior resolvent representation of `A ^ k`. -/
theorem pow_eq_three_point_resolvent {A : E →L[ℂ] E} {a₁ a₂ a₃ w₁ w₂ w₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hw₁ : w₁ ∈ resolventSet ℂ A) (hw₂ : w₂ ∈ resolventSet ℂ A)
    (hw₃ : w₃ ∈ resolventSet ℂ A)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) (k : ℕ) :
    A ^ k =
      ((cubicPairMoment a₁ a₂ a₃ k w₂ w₃ * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) /
          ((w₁ - w₂) * (w₁ - w₃))) • resolvent A w₁ +
      ((cubicPairMoment a₁ a₂ a₃ k w₁ w₃ * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) /
          ((w₂ - w₁) * (w₂ - w₃))) • resolvent A w₂ +
      ((cubicPairMoment a₁ a₂ a₃ k w₁ w₂ * ((w₃ - a₁) * (w₃ - a₂) * (w₃ - a₃))) /
          ((w₃ - w₁) * (w₃ - w₂))) • resolvent A w₃ := by
  have hd12 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd13 : w₁ - w₃ ≠ 0 := sub_ne_zero.mpr h13
  have hd23 : w₂ - w₃ ≠ 0 := sub_ne_zero.mpr h23
  have hd21 : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd31 : w₃ - w₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have hd32 : w₃ - w₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  let c₀ : ℂ := a₁ ^ k
  let c₁ : ℂ := dividedDiff a₂ a₁ k
  let c₂ : ℂ := dividedDiff2 a₁ a₂ a₃ k
  let lam₁ : ℂ := cubicPairMoment a₁ a₂ a₃ k w₂ w₃ / ((w₁ - w₂) * (w₁ - w₃))
  let lam₂ : ℂ := cubicPairMoment a₁ a₂ a₃ k w₁ w₃ / ((w₂ - w₁) * (w₂ - w₃))
  let lam₃ : ℂ := cubicPairMoment a₁ a₂ a₃ k w₁ w₂ / ((w₃ - w₁) * (w₃ - w₂))
  have hr1 : ((cubicPairMoment a₁ a₂ a₃ k w₂ w₃ * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) /
      ((w₁ - w₂) * (w₁ - w₃))) • resolvent A w₁ =
      lam₁ • (((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃)) • resolvent A w₁) := by
    rw [smul_smul]; dsimp [lam₁]; ring_nf
  have hr2 : ((cubicPairMoment a₁ a₂ a₃ k w₁ w₃ * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) /
      ((w₂ - w₁) * (w₂ - w₃))) • resolvent A w₂ =
      lam₂ • (((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃)) • resolvent A w₂) := by
    rw [smul_smul]; dsimp [lam₂]; ring_nf
  have hr3 : ((cubicPairMoment a₁ a₂ a₃ k w₁ w₂ * ((w₃ - a₁) * (w₃ - a₂) * (w₃ - a₃))) /
      ((w₃ - w₁) * (w₃ - w₂))) • resolvent A w₃ =
      lam₃ • (((w₃ - a₁) * (w₃ - a₂) * (w₃ - a₃)) • resolvent A w₃) := by
    rw [smul_smul]; dsimp [lam₃]; ring_nf
  rw [hr1, hr2, hr3, cubic_resolvent_newton_eq hfac hw₁, cubic_resolvent_newton_eq hfac hw₂,
    cubic_resolvent_newton_eq hfac hw₃, pow_eq_newton_cubic hfac k]
  have hs2 : lam₁ + lam₂ + lam₃ = c₂ := by
    dsimp [lam₁, lam₂, lam₃, cubicPairMoment, c₀, c₁, c₂]
    field_simp [hd12, hd13, hd23, hd21, hd31, hd32]
    ring
  have hs1 : lam₁ * (w₁ - a₃) + lam₂ * (w₂ - a₃) + lam₃ * (w₃ - a₃) = c₁ := by
    dsimp [lam₁, lam₂, lam₃, cubicPairMoment, c₀, c₁, c₂]
    field_simp [hd12, hd13, hd23, hd21, hd31, hd32]
    ring
  have hs0 : lam₁ * ((w₁ - a₂) * (w₁ - a₃)) + lam₂ * ((w₂ - a₂) * (w₂ - a₃)) +
      lam₃ * ((w₃ - a₂) * (w₃ - a₃)) = c₀ := by
    dsimp [lam₁, lam₂, lam₃, cubicPairMoment, c₀, c₁, c₂]
    field_simp [hd12, hd13, hd23, hd21, hd31, hd32]
    ring
  simp only [smul_add, smul_smul]
  have hcomb :
      (lam₁ • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) +
        (lam₁ * (w₁ - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) +
        (lam₁ * ((w₁ - a₂) * (w₁ - a₃))) • (1 : E →L[ℂ] E)) +
      (lam₂ • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) +
        (lam₂ * (w₂ - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) +
        (lam₂ * ((w₂ - a₂) * (w₂ - a₃))) • (1 : E →L[ℂ] E)) +
      (lam₃ • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) +
        (lam₃ * (w₃ - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) +
        (lam₃ * ((w₃ - a₂) * (w₃ - a₃))) • (1 : E →L[ℂ] E)) =
      (lam₁ * ((w₁ - a₂) * (w₁ - a₃)) + lam₂ * ((w₂ - a₂) * (w₂ - a₃)) +
        lam₃ * ((w₃ - a₂) * (w₃ - a₃))) • (1 : E →L[ℂ] E) +
      (lam₁ * (w₁ - a₃) + lam₂ * (w₂ - a₃) + lam₃ * (w₃ - a₃)) •
        (A - a₁ • (1 : E →L[ℂ] E)) +
      (lam₁ + lam₂ + lam₃) •
        ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
    simp only [add_smul]
    abel
  rw [hcomb, hs0, hs1, hs2]

/-- Exact two-point-plus-identity exterior resolvent representation of `A ^ k`. -/
theorem pow_eq_two_point_id_resolvent {A : E →L[ℂ] E} {a₁ a₂ a₃ w₁ w₂ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hw₁ : w₁ ∈ resolventSet ℂ A) (hw₂ : w₂ ∈ resolventSet ℂ A)
    (h12 : w₁ ≠ w₂) (k : ℕ) :
    A ^ k =
      (((dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₂ - a₃)) *
          ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) / (w₁ - w₂)) • resolvent A w₁ +
      (((dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₁ - a₃)) *
          ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) / (w₂ - w₁)) • resolvent A w₂ +
      cubicPairMoment a₁ a₂ a₃ k w₁ w₂ • (1 : E →L[ℂ] E) := by
  have hd12 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd21 : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  let c₀ : ℂ := a₁ ^ k
  let c₁ : ℂ := dividedDiff a₂ a₁ k
  let c₂ : ℂ := dividedDiff2 a₁ a₂ a₃ k
  let μ₁ : ℂ := (c₁ - c₂ * (w₂ - a₃)) / (w₁ - w₂)
  let μ₂ : ℂ := (c₁ - c₂ * (w₁ - a₃)) / (w₂ - w₁)
  have hr1 : (((c₁ - c₂ * (w₂ - a₃)) * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) / (w₁ - w₂)) •
      resolvent A w₁ =
      μ₁ • (((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃)) • resolvent A w₁) := by
    rw [smul_smul]; dsimp [μ₁]; ring_nf
  have hr2 : (((c₁ - c₂ * (w₁ - a₃)) * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) / (w₂ - w₁)) •
      resolvent A w₂ =
      μ₂ • (((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃)) • resolvent A w₂) := by
    rw [smul_smul]; dsimp [μ₂]; ring_nf
  change A ^ k =
    (((c₁ - c₂ * (w₂ - a₃)) * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) / (w₁ - w₂)) •
      resolvent A w₁ +
    (((c₁ - c₂ * (w₁ - a₃)) * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) / (w₂ - w₁)) •
      resolvent A w₂ +
    cubicPairMoment a₁ a₂ a₃ k w₁ w₂ • (1 : E →L[ℂ] E)
  rw [hr1, hr2, cubic_resolvent_newton_eq hfac hw₁, cubic_resolvent_newton_eq hfac hw₂,
    pow_eq_newton_cubic hfac k]
  have hs2 : μ₁ + μ₂ = c₂ := by
    dsimp [μ₁, μ₂]; field_simp [hd12, hd21]; ring
  have hs1 : μ₁ * (w₁ - a₃) + μ₂ * (w₂ - a₃) = c₁ := by
    dsimp [μ₁, μ₂]; field_simp [hd12, hd21]; ring
  have hs0 : μ₁ * ((w₁ - a₂) * (w₁ - a₃)) + μ₂ * ((w₂ - a₂) * (w₂ - a₃)) +
      cubicPairMoment a₁ a₂ a₃ k w₁ w₂ = c₀ := by
    dsimp [μ₁, μ₂, cubicPairMoment, c₀, c₁, c₂]; field_simp [hd12, hd21]; ring
  simp only [smul_add, smul_smul]
  have hcomb :
      (μ₁ • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) +
        (μ₁ * (w₁ - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) +
        (μ₁ * ((w₁ - a₂) * (w₁ - a₃))) • (1 : E →L[ℂ] E)) +
      (μ₂ • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) +
        (μ₂ * (w₂ - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) +
        (μ₂ * ((w₂ - a₂) * (w₂ - a₃))) • (1 : E →L[ℂ] E)) +
      cubicPairMoment a₁ a₂ a₃ k w₁ w₂ • (1 : E →L[ℂ] E) =
      (μ₁ * ((w₁ - a₂) * (w₁ - a₃)) + μ₂ * ((w₂ - a₂) * (w₂ - a₃)) +
        cubicPairMoment a₁ a₂ a₃ k w₁ w₂) • (1 : E →L[ℂ] E) +
      (μ₁ * (w₁ - a₃) + μ₂ * (w₂ - a₃)) • (A - a₁ • (1 : E →L[ℂ] E)) +
      (μ₁ + μ₂) • ((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))) := by
    simp only [add_smul]
    abel
  rw [hcomb, hs0, hs1, hs2]

/-- Three-point Banach norm inequality for any Kreiss-bounded operator satisfying
`(A - a₁ • 1) * (A - a₂ • 1) * (A - a₃ • 1) = 0`. -/
theorem norm_pow_le_three_point_banach {A : E →L[ℂ] E} {K : ℝ}
    (hA : IsKreissBounded A K) {a₁ a₂ a₃ w₁ w₂ w₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hw₁ : 1 < ‖w₁‖) (hw₂ : 1 < ‖w₂‖) (hw₃ : 1 < ‖w₃‖)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) (k : ℕ) :
    ‖A ^ k‖ ≤
      (‖cubicPairMoment a₁ a₂ a₃ k w₂ w₃ * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))‖ /
          (‖(w₁ - w₂) * (w₁ - w₃)‖ * (‖w₁‖ - 1)) +
        ‖cubicPairMoment a₁ a₂ a₃ k w₁ w₃ * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))‖ /
          (‖(w₂ - w₁) * (w₂ - w₃)‖ * (‖w₂‖ - 1)) +
        ‖cubicPairMoment a₁ a₂ a₃ k w₁ w₂ * ((w₃ - a₁) * (w₃ - a₂) * (w₃ - a₃))‖ /
          (‖(w₃ - w₁) * (w₃ - w₂)‖ * (‖w₃‖ - 1))) * K := by
  obtain ⟨hr1, hb1⟩ := hA w₁ hw₁
  obtain ⟨hr2, hb2⟩ := hA w₂ hw₂
  obtain ⟨hr3, hb3⟩ := hA w₃ hw₃
  rw [pow_eq_three_point_resolvent hfac hr1 hr2 hr3 h12 h13 h23 k]
  have hr1_le : ‖resolvent A w₁‖ ≤ K / (‖w₁‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb1
  have hr2_le : ‖resolvent A w₂‖ ≤ K / (‖w₂‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb2
  have hr3_le : ‖resolvent A w₃‖ ≤ K / (‖w₃‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb3
  calc ‖((cubicPairMoment a₁ a₂ a₃ k w₂ w₃ * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) /
          ((w₁ - w₂) * (w₁ - w₃))) • resolvent A w₁ +
        ((cubicPairMoment a₁ a₂ a₃ k w₁ w₃ * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) /
          ((w₂ - w₁) * (w₂ - w₃))) • resolvent A w₂ +
        ((cubicPairMoment a₁ a₂ a₃ k w₁ w₂ * ((w₃ - a₁) * (w₃ - a₂) * (w₃ - a₃))) /
          ((w₃ - w₁) * (w₃ - w₂))) • resolvent A w₃‖
      ≤ ‖((cubicPairMoment a₁ a₂ a₃ k w₂ w₃ * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) /
          ((w₁ - w₂) * (w₁ - w₃))) • resolvent A w₁‖ +
        ‖((cubicPairMoment a₁ a₂ a₃ k w₁ w₃ * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) /
          ((w₂ - w₁) * (w₂ - w₃))) • resolvent A w₂‖ +
        ‖((cubicPairMoment a₁ a₂ a₃ k w₁ w₂ * ((w₃ - a₁) * (w₃ - a₂) * (w₃ - a₃))) /
          ((w₃ - w₁) * (w₃ - w₂))) • resolvent A w₃‖ := norm_add₃_le
    _ ≤ (‖cubicPairMoment a₁ a₂ a₃ k w₂ w₃ * ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))‖ /
          ‖(w₁ - w₂) * (w₁ - w₃)‖) * (K / (‖w₁‖ - 1)) +
        (‖cubicPairMoment a₁ a₂ a₃ k w₁ w₃ * ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))‖ /
          ‖(w₂ - w₁) * (w₂ - w₃)‖) * (K / (‖w₂‖ - 1)) +
        (‖cubicPairMoment a₁ a₂ a₃ k w₁ w₂ * ((w₃ - a₁) * (w₃ - a₂) * (w₃ - a₃))‖ /
          ‖(w₃ - w₁) * (w₃ - w₂)‖) * (K / (‖w₃‖ - 1)) := by
          simp only [norm_smul, norm_div]
          gcongr
    _ = _ := by
          rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
          ring

/-- Two-point-plus-identity Banach norm inequality for any Kreiss-bounded operator satisfying
`(A - a₁ • 1) * (A - a₂ • 1) * (A - a₃ • 1) = 0`. -/
theorem norm_pow_le_two_point_id_banach {A : E →L[ℂ] E} {K : ℝ}
    (hK : 1 ≤ K) (hA : IsKreissBounded A K) {a₁ a₂ a₃ w₁ w₂ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hw₁ : 1 < ‖w₁‖) (hw₂ : 1 < ‖w₂‖) (h12 : w₁ ≠ w₂) (k : ℕ) :
    ‖A ^ k‖ ≤
      (‖(dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₂ - a₃)) *
          ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))‖ / (‖w₁ - w₂‖ * (‖w₁‖ - 1)) +
        ‖(dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₁ - a₃)) *
          ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))‖ / (‖w₂ - w₁‖ * (‖w₂‖ - 1)) +
        ‖cubicPairMoment a₁ a₂ a₃ k w₁ w₂‖) * K := by
  obtain ⟨hr1, hb1⟩ := hA w₁ hw₁
  obtain ⟨hr2, hb2⟩ := hA w₂ hw₂
  rw [pow_eq_two_point_id_resolvent hfac hr1 hr2 h12 k]
  have hr1_le : ‖resolvent A w₁‖ ≤ K / (‖w₁‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb1
  have hr2_le : ‖resolvent A w₂‖ ≤ K / (‖w₂‖ - 1) :=
    (le_div_iff₀' (by linarith)).mpr hb2
  have hone_le : ‖(1 : E →L[ℂ] E)‖ ≤ K := by
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    linarith
  calc ‖(((dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₂ - a₃)) *
          ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) / (w₁ - w₂)) • resolvent A w₁ +
        (((dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₁ - a₃)) *
          ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) / (w₂ - w₁)) • resolvent A w₂ +
        cubicPairMoment a₁ a₂ a₃ k w₁ w₂ • (1 : E →L[ℂ] E)‖
      ≤ ‖(((dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₂ - a₃)) *
          ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))) / (w₁ - w₂)) • resolvent A w₁‖ +
        ‖(((dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₁ - a₃)) *
          ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))) / (w₂ - w₁)) • resolvent A w₂‖ +
        ‖cubicPairMoment a₁ a₂ a₃ k w₁ w₂ • (1 : E →L[ℂ] E)‖ := norm_add₃_le
    _ ≤ (‖(dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₂ - a₃)) *
          ((w₁ - a₁) * (w₁ - a₂) * (w₁ - a₃))‖ / ‖w₁ - w₂‖) * (K / (‖w₁‖ - 1)) +
        (‖(dividedDiff a₂ a₁ k - dividedDiff2 a₁ a₂ a₃ k * (w₁ - a₃)) *
          ((w₂ - a₁) * (w₂ - a₂) * (w₂ - a₃))‖ / ‖w₂ - w₁‖) * (K / (‖w₂‖ - 1)) +
        ‖cubicPairMoment a₁ a₂ a₃ k w₁ w₂‖ * K := by
          simp only [norm_smul, norm_div]
          gcongr
    _ = _ := by
          rw [div_mul_div_comm, div_mul_div_comm]
          ring

end NewtonBasis

section Reductions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `(A - a₁ • 1) * (A - a₂ • 1) * (A - a₃ • 1) = 0` and `1 < ‖a₃‖` for a Kreiss-bounded
operator `A`, then `A - a₃ • 1` cancels and `IsAnnihilatedByQuadratic A` holds. -/
theorem isAnnihilatedByQuadratic_of_cubic_root_gt_one {A : E →L[ℂ] E} {K : ℝ}
    (hA : IsKreissBounded A K) {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (ha₃ : 1 < ‖a₃‖) :
    IsAnnihilatedByQuadratic A := by
  obtain ⟨hres, _⟩ := hA a₃ ha₃
  have hsub : A - a₃ • (1 : E →L[ℂ] E) = -(algebraMap ℂ (E →L[ℂ] E) a₃ - A) := by
    rw [Algebra.algebraMap_eq_smul_one]; abel
  have hq : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) = 0 := by
    calc (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E))
        = -((A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
            ((A - a₃ • (1 : E →L[ℂ] E)) * resolvent A a₃)) := by
            rw [hsub, neg_mul, TruthMines.Core.mul_resolvent_eq_one hres, mul_neg, mul_one,
              neg_neg]
      _ = 0 := by rw [← mul_assoc _ _ (resolvent A a₃), hfac, zero_mul, neg_zero]
  exact (isAnnihilatedByQuadratic_iff_exists_roots A).mpr ⟨a₁, a₂, hq⟩

/-- Small-disk Cayley–Hamilton power bound: if all three cubic roots lie in `‖aⱼ‖ ≤ 1 / 4`, then
`‖A ^ k‖ ≤ (67 / 10) * K` for every `k ≥ 3` on any complex Banach space. -/
theorem norm_pow_le_sixtySeven_div_ten_of_roots_le_quarter [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ} (hK : 1 ≤ K) (hA : IsKreissBounded A K) {a₁ a₂ a₃ : ℂ}
    (hfac : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
      (A - a₃ • (1 : E →L[ℂ] E)) = 0)
    (hr₁ : ‖a₁‖ ≤ 1 / 4) (hr₂ : ‖a₂‖ ≤ 1 / 4) (hr₃ : ‖a₃‖ ≤ 1 / 4) :
    ∀ {k : ℕ}, 3 ≤ k → ‖A ^ k‖ ≤ (67 / 10) * K := by
  have h0 : ‖A ^ 0‖ ≤ (27 / 4) * K := by
    rw [pow_zero]
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    linarith
  have h1 : ‖A ^ 1‖ ≤ (27 / 4) * K := by
    rw [pow_one]
    have := norm_le_four_mul_of_banach hK hA
    linarith
  have h2 : ‖A ^ 2‖ ≤ (27 / 4) * K := norm_sq_le_twentySeven_div_four_banach hK hA
  let e₁ : ℂ := a₁ + a₂ + a₃
  let e₂ : ℂ := a₁ * a₂ + a₁ * a₃ + a₂ * a₃
  let e₃ : ℂ := a₁ * a₂ * a₃
  have he₁ : ‖e₁‖ ≤ 3 / 4 := by
    dsimp [e₁]
    calc ‖a₁ + a₂ + a₃‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ := norm_add₃_le
      _ ≤ 1 / 4 + 1 / 4 + 1 / 4 := by linarith
      _ = 3 / 4 := by norm_num
  have he₂ : ‖e₂‖ ≤ 3 / 16 := by
    dsimp [e₂]
    calc ‖a₁ * a₂ + a₁ * a₃ + a₂ * a₃‖
        ≤ ‖a₁ * a₂‖ + ‖a₁ * a₃‖ + ‖a₂ * a₃‖ := norm_add₃_le
      _ = ‖a₁‖ * ‖a₂‖ + ‖a₁‖ * ‖a₃‖ + ‖a₂‖ * ‖a₃‖ := by simp only [norm_mul]
      _ ≤ (1 / 4) * (1 / 4) + (1 / 4) * (1 / 4) + (1 / 4) * (1 / 4) := by
          nlinarith [norm_nonneg a₁, norm_nonneg a₂, norm_nonneg a₃]
      _ = 3 / 16 := by norm_num
  have he₃ : ‖e₃‖ ≤ 1 / 64 := by
    dsimp [e₃]
    rw [norm_mul, norm_mul]
    have h12 : ‖a₁‖ * ‖a₂‖ ≤ (1 / 4) * (1 / 4) :=
      mul_le_mul hr₁ hr₂ (norm_nonneg _) (by norm_num)
    calc ‖a₁‖ * ‖a₂‖ * ‖a₃‖ ≤ ((1 / 4) * (1 / 4)) * (1 / 4) :=
          mul_le_mul h12 hr₃ (norm_nonneg _) (by norm_num)
      _ = 1 / 64 := by norm_num
  have hA3 : A ^ 3 = e₁ • A ^ 2 - e₂ • A + e₃ • (1 : E →L[ℂ] E) := by
    have hexp : (A - a₁ • (1 : E →L[ℂ] E)) * (A - a₂ • (1 : E →L[ℂ] E)) *
        (A - a₃ • (1 : E →L[ℂ] E)) =
        A ^ 3 - (e₁ • A ^ 2 - e₂ • A + e₃ • (1 : E →L[ℂ] E)) := by
      dsimp only [e₁, e₂, e₃]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_sub, smul_smul, pow_succ, pow_zero, add_smul]
      have hc12 : a₁ * a₂ = a₂ * a₁ := mul_comm _ _
      have hc13 : a₁ * a₃ = a₃ * a₁ := mul_comm _ _
      have hc23 : a₂ * a₃ = a₃ * a₂ := mul_comm _ _
      have hc123 : a₁ * a₂ * a₃ = (a₁ * a₂) * a₃ := rfl
      have hc321 : (a₁ * a₂) * a₃ = a₁ * (a₂ * a₃) := mul_assoc _ _ _
      rw [hc12, hc13, hc23]
      have h3 : a₂ * a₁ * a₃ = a₃ * (a₂ * a₁) := by ring
      rw [h3]
      abel
    rw [hfac] at hexp
    exact sub_eq_zero.mp hexp.symm
  have hall : ∀ n : ℕ, (‖A ^ n‖ ≤ (27 / 4) * K) ∧ (3 ≤ n → ‖A ^ n‖ ≤ (67 / 10) * K) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | _ | m
      · exact ⟨h0, fun h => by omega⟩
      · exact ⟨h1, fun h => by omega⟩
      · exact ⟨h2, fun h => by omega⟩
      · have hstep : A ^ (m + 3) = e₁ • A ^ (m + 2) - e₂ • A ^ (m + 1) + e₃ • A ^ m := by
          calc A ^ (m + 3) = A ^ m * A ^ 3 := by rw [pow_add]
            _ = A ^ m * (e₁ • A ^ 2 - e₂ • A + e₃ • (1 : E →L[ℂ] E)) := by rw [hA3]
            _ = e₁ • (A ^ m * A ^ 2) - e₂ • (A ^ m * A) + e₃ • (A ^ m * 1) := by
                  rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm]
            _ = e₁ • A ^ (m + 2) - e₂ • A ^ (m + 1) + e₃ • A ^ m := by
                  rw [← pow_add, ← pow_succ, mul_one]
        have hm2 := (ih (m + 2) (by omega)).1
        have hm1 := (ih (m + 1) (by omega)).1
        have hm0 := (ih m (by omega)).1
        have h67 : ‖A ^ (m + 3)‖ ≤ (67 / 10) * K := by
          rw [hstep]
          calc ‖e₁ • A ^ (m + 2) - e₂ • A ^ (m + 1) + e₃ • A ^ m‖
              ≤ ‖e₁ • A ^ (m + 2) - e₂ • A ^ (m + 1)‖ + ‖e₃ • A ^ m‖ := norm_add_le _ _
            _ ≤ ‖e₁ • A ^ (m + 2)‖ + ‖e₂ • A ^ (m + 1)‖ + ‖e₃ • A ^ m‖ := by
                  linarith [norm_sub_le (e₁ • A ^ (m + 2)) (e₂ • A ^ (m + 1))]
            _ = ‖e₁‖ * ‖A ^ (m + 2)‖ + ‖e₂‖ * ‖A ^ (m + 1)‖ + ‖e₃‖ * ‖A ^ m‖ := by
                  simp only [norm_smul]
            _ ≤ (3 / 4) * ((27 / 4) * K) + (3 / 16) * ((27 / 4) * K) +
                  (1 / 64) * ((27 / 4) * K) := by
                  gcongr
            _ = (1647 / 256) * K := by ring
            _ ≤ (67 / 10) * K := by nlinarith
        exact ⟨by linarith, fun _ => h67⟩
  intro k hk
  exact (hall k).2 hk

end Reductions

end TruthMines.CubicKreissPowerBounds
