module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortAffineCoordinates
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Vélu coordinates for odd-order finite subgroups

The explicit rational coordinate functions, denominator and numerator
polynomials, and translation-invariance and curve-equation identities for
a finite subgroup with no nonzero 2-torsion. The actual affine point
group is the Mathlib Weierstrass point type. The group-sum, fibre and
translation identities hold over fields; the curve-equation result
uses characteristic zero and algebraic closedness.
-/

@[expose] public section

noncomputable section

open Polynomial WeierstrassCurve
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-! ## Rational Vélu coordinates and the finite-subgroup curve equation -/

section ElementaryVeluIsogeny

section VeluPolynomialIdentities

variable {K : Type*} [Field K]

/-- Vélu pair weight `v_a = 6 a² + 2 A` for an opposite pair `{Q_a, -Q_a}` with `x(Q_a) = a`
on `y² = x³ + A x + B`. -/
def veluVx (A a : K) : K :=
  6 * a ^ 2 + 2 * A

/-- Vélu pair weight `u_a = 4 (a³ + A a + B)` for `{Q_a, -Q_a}` with `x(Q_a) = a`. -/
def veluUx (A B a : K) : K :=
  4 * (a ^ 3 + A * a + B)

/-- Total Vélu `v`-sum `V_S = ∑_{a ∈ S} (6 a² + 2 A)` over the set `S` of x-coordinates of the nonidentity kernel points (possibly including zero). -/
def veluSumV (S : Finset K) (A : K) : K :=
  ∑ a ∈ S, veluVx A a

/-- Total Vélu `w`-sum `W_S = ∑_{a ∈ S} (u_a + a v_a)`. -/
def veluSumW (S : Finset K) (A B : K) : K :=
  ∑ a ∈ S, (veluUx A B a + a * veluVx A a)

/-- Vélu quotient short-Weierstrass coefficient `A_S = A - 5 V_S`. -/
def veluA (S : Finset K) (A : K) : K :=
  A - 5 * veluSumV S A

/-- Vélu quotient short-Weierstrass coefficient `B_S = B - 7 W_S`. -/
def veluB (S : Finset K) (A B : K) : K :=
  B - 7 * veluSumW S A B

/-- Vélu quotient short-Weierstrass discriminant `Δ_S = -16 (4 A_S³ + 27 B_S²)`. -/
def veluDelta (S : Finset K) (A B : K) : K :=
  -16 * (4 * (veluA S A) ^ 3 + 27 * (veluB S A B) ^ 2)

/-- Vélu rational `x`-coordinate map `X_S(x) = x + ∑_{a ∈ S} (v_a / (x - a) + u_a / (x - a)²)`. -/
def veluX (S : Finset K) (A B x : K) : K :=
  x + ∑ a ∈ S, (veluVx A a / (x - a) + veluUx A B a / (x - a) ^ 2)

/-- Formal `x`-derivative `X_S'(x) = 1 - ∑_{a ∈ S} (v_a / (x - a)² + 2 u_a / (x - a)³)`. -/
def veluXDeriv (S : Finset K) (A B x : K) : K :=
  1 - ∑ a ∈ S, (veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)

/-- Vélu rational `y`-coordinate map `Y_S(x, y) = y · X_S'(x)`. -/
def veluY (S : Finset K) (A B x y : K) : K :=
  y * veluXDeriv S A B x

theorem map_veluA {L : Type*} [Field L] [DecidableEq K] [DecidableEq L]
    (i : K →+* L) (S : Finset K) (A : K) :
    veluA (S.image i) (i A) = i (veluA S A) := by
  unfold veluA veluSumV veluVx
  rw [Finset.sum_image fun x _ y _ hxy ↦ i.injective hxy]
  simp [map_sub, map_mul, map_add, map_pow, map_sum, map_ofNat]

theorem map_veluB {L : Type*} [Field L] [DecidableEq K] [DecidableEq L]
    (i : K →+* L) (S : Finset K) (A B : K) :
    veluB (S.image i) (i A) (i B) = i (veluB S A B) := by
  unfold veluB veluSumW veluUx veluVx
  rw [Finset.sum_image fun x _ y _ hxy ↦ i.injective hxy]
  simp [map_sub, map_mul, map_add, map_pow, map_sum, map_ofNat]

theorem map_veluDelta {L : Type*} [Field L] [DecidableEq K] [DecidableEq L]
    (i : K →+* L) (S : Finset K) (A B : K) :
    veluDelta (S.image i) (i A) (i B) = i (veluDelta S A B) := by
  unfold veluDelta
  rw [map_veluA, map_veluB]
  simp [map_mul, map_add, map_pow, map_neg, map_ofNat]

/-- Denominator polynomial `D_S(X) = ∏_{a ∈ S} (X - C a)`. -/
def veluDenPoly (S : Finset K) : K[X] :=
  ∏ a ∈ S, (X - C a)

/-- Cofactor polynomial `E_{S, a}(X) = ∏_{b ∈ S.erase a} (X - C b)`. -/
def veluOtherPoly [DecidableEq K] (S : Finset K) (a : K) : K[X] :=
  ∏ b ∈ S.erase a, (X - C b)

/-- Cleared numerator polynomial `N_S(X) = D_S(X)² X_S(X)` of degree `2 |S| + 1`. -/
def veluNumPoly [DecidableEq K] (S : Finset K) (A B : K) : K[X] :=
  X * (veluDenPoly S) ^ 2 +
    ∑ a ∈ S, (C (veluVx A a) * (X - C a) + C (veluUx A B a)) * (veluOtherPoly S a) ^ 2

/-- Cleared derivative polynomial `M_S(X) = D_S(X)³ X_S'(X)` of degree `3 |S|`. -/
def veluSlopePoly [DecidableEq K] (S : Finset K) (A B : K) : K[X] :=
  (veluDenPoly S) ^ 3 -
    ∑ a ∈ S, (C (veluVx A a) * (X - C a) + C (2 * veluUx A B a)) * (veluOtherPoly S a) ^ 3

/-- Cleared Weierstrass residual polynomial
`P_R(X) = (X³ + A X + B) M_S(X)² - (N_S(X)³ + A_S N_S(X) D_S(X)⁴ + B_S D_S(X)⁶)`. -/
def veluResidualPoly [DecidableEq K] (S : Finset K) (A B : K) : K[X] :=
  (X ^ 3 + C A * X + C B) * (veluSlopePoly S A B) ^ 2 -
    ((veluNumPoly S A B) ^ 3 + C (veluA S A) * veluNumPoly S A B * (veluDenPoly S) ^ 4 +
      C (veluB S A B) * (veluDenPoly S) ^ 6)

theorem veluDenPoly_monic (S : Finset K) : (veluDenPoly S).Monic :=
  monic_prod_of_monic S (fun a ↦ X - C a) fun a _ ↦ monic_X_sub_C a

theorem veluDenPoly_natDegree (S : Finset K) : (veluDenPoly S).natDegree = S.card := by
  unfold veluDenPoly
  rw [natDegree_prod_of_monic _ _ (fun a _ ↦ monic_X_sub_C a)]
  simp

theorem veluDenPoly_eval (S : Finset K) (x : K) :
    (veluDenPoly S).eval x = ∏ a ∈ S, (x - a) := by
  simp [veluDenPoly, eval_prod]

theorem veluDenPoly_eval_ne_zero {S : Finset K} {x : K} (hx : x ∉ S) :
    (veluDenPoly S).eval x ≠ 0 := by
  rw [veluDenPoly_eval]
  exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)

theorem veluOtherPoly_natDegree [DecidableEq K] {S : Finset K} {a : K} (ha : a ∈ S) :
    (veluOtherPoly S a).natDegree = S.card - 1 := by
  unfold veluOtherPoly
  rw [natDegree_prod_of_monic _ _ (fun b _ ↦ monic_X_sub_C b)]
  simp [Finset.card_erase_of_mem ha]

theorem veluOtherPoly_mul [DecidableEq K] {S : Finset K} {a : K} (ha : a ∈ S) :
    (X - C a) * veluOtherPoly S a = veluDenPoly S := by
  unfold veluOtherPoly veluDenPoly
  exact Finset.mul_prod_erase S (fun b ↦ X - C b) ha

theorem veluNumPoly_eval [DecidableEq K] {S : Finset K} (A B : K) {x : K} (hx : x ∉ S) :
    (veluNumPoly S A B).eval x = (veluDenPoly S).eval x ^ 2 * veluX S A B x := by
  unfold veluNumPoly veluX
  rw [eval_add, eval_mul, eval_X, eval_pow, eval_finsetSum, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)
    have hD : (veluDenPoly S).eval x = (x - a) * (veluOtherPoly S a).eval x := by
      have hm := congrArg (fun p : K[X] ↦ p.eval x) (veluOtherPoly_mul ha)
      simpa [eval_mul, eval_sub, eval_X, eval_C] using hm.symm
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, hD]
    field_simp [hxa]

theorem veluSlopePoly_eval [DecidableEq K] {S : Finset K} (A B : K) {x : K} (hx : x ∉ S) :
    (veluSlopePoly S A B).eval x = (veluDenPoly S).eval x ^ 3 * veluXDeriv S A B x := by
  unfold veluSlopePoly veluXDeriv
  rw [eval_sub, eval_pow, eval_finsetSum, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)
  have hD : (veluDenPoly S).eval x = (x - a) * (veluOtherPoly S a).eval x := by
    have hm := congrArg (fun p : K[X] ↦ p.eval x) (veluOtherPoly_mul ha)
    simpa [eval_mul, eval_sub, eval_X, eval_C] using hm.symm
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, hD]
  field_simp [hxa]

theorem veluNumPoly_monic_and_natDegree [DecidableEq K] (S : Finset K) (A B : K) :
    (veluNumPoly S A B).Monic ∧ (veluNumPoly S A B).natDegree = 2 * S.card + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [veluNumPoly, veluDenPoly, monic_X]
  · have hm : 1 ≤ S.card := Finset.Nonempty.card_pos hne
    have hlead_monic : (X * veluDenPoly S ^ 2).Monic :=
      monic_X.mul ((veluDenPoly_monic S).pow 2)
    have hlead_deg : (X * veluDenPoly S ^ 2).natDegree = 2 * S.card + 1 := by
      rw [monic_X.natDegree_mul ((veluDenPoly_monic S).pow 2), natDegree_X,
        (veluDenPoly_monic S).natDegree_pow 2, veluDenPoly_natDegree]
      ring
    have hrem_deg : (∑ a ∈ S, (C (veluVx A a) * (X - C a) + C (veluUx A B a)) *
        veluOtherPoly S a ^ 2).natDegree < (X * veluDenPoly S ^ 2).natDegree := by
      rw [hlead_deg]
      refine lt_of_le_of_lt (natDegree_sum_le S _) ?_
      refine (Finset.sup_le fun a ha ↦ ?_).trans_lt (by omega : 2 * S.card - 1 < 2 * S.card + 1)
      refine natDegree_mul_le.trans ?_
      have h1 : (C (veluVx A a) * (X - C a) + C (veluUx A B a)).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
        refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add, natDegree_X_sub_C]
      have h2 : (veluOtherPoly S a ^ 2).natDegree ≤ 2 * (S.card - 1) := by
        refine natDegree_pow_le.trans ?_
        rw [veluOtherPoly_natDegree ha]
      omega
    unfold veluNumPoly
    exact ⟨hlead_monic.add_of_left (degree_lt_degree hrem_deg),
      (natDegree_add_eq_left_of_natDegree_lt hrem_deg).trans hlead_deg⟩

private theorem natDegree_C_mul_X_le (c : K) (d : ℕ) (hd : 1 ≤ d) :
    (C c * X).natDegree ≤ d := by
  simpa only [pow_one] using (Polynomial.natDegree_C_mul_X_pow_le c 1).trans hd

/-- **Asymptotic `O(x⁻¹)` Cancellation of Vélu's Residual Polynomial (`deg P_R < 6 |S|`)**:
For **every** finite set `S : Finset K` and any `A B : K`, either `veluResidualPoly S A B = 0` or
`(veluResidualPoly S A B).natDegree < 6 * S.card`. -/
theorem veluResidualPoly_eq_zero_or_natDegree_lt [DecidableEq K] (S : Finset K) (A B : K) :
    veluResidualPoly S A B = 0 ∨ (veluResidualPoly S A B).natDegree < 6 * S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · left
    simp [veluResidualPoly, veluSlopePoly, veluNumPoly, veluDenPoly, veluA, veluB,
      veluSumV, veluSumW]
  by_cases h0 : veluResidualPoly S A B = 0
  · exact Or.inl h0
  right
  have hm : 1 ≤ S.card := Finset.Nonempty.card_pos hne
  set m := S.card
  set D := veluDenPoly S
  set V := veluSumV S A
  set W := veluSumW S A B
  have hD_deg : D.natDegree = m := veluDenPoly_natDegree S
  -- Step 1: `X ^ 3 * N = P_N * D ^ 2 + E_N` with `deg E_N ≤ 2 m`.
  set P_N : K[X] := X ^ 4 + C V * X ^ 2 + C W * X
  set E_N : K[X] := X * (∑ a ∈ S,
    (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
      C (a ^ 2 * (veluUx A B a + a * veluVx A a))) * veluOtherPoly S a ^ 2)
  have hX3N : X ^ 3 * veluNumPoly S A B = P_N * D ^ 2 + E_N := by
    have hsum_id : X ^ 2 * (∑ a ∈ S,
        (C (veluVx A a) * (X - C a) + C (veluUx A B a)) * veluOtherPoly S a ^ 2) =
        (C V * X + C W) * D ^ 2 +
          ∑ a ∈ S, (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
            C (a ^ 2 * (veluUx A B a + a * veluVx A a))) * veluOtherPoly S a ^ 2 := by
      have hV : C V = ∑ a ∈ S, C (veluVx A a) := by simp [V, veluSumV, map_sum]
      have hW : C W = ∑ a ∈ S, C (veluUx A B a + a * veluVx A a) := by
        simp [W, veluSumW, map_sum]
      have hsplit : (C V * X + C W) * D ^ 2 = C V * (X * D ^ 2) + C W * D ^ 2 := by ring
      rw [Finset.mul_sum, hsplit, hV, hW, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hDa : D = (X - C a) * veluOtherPoly S a := (veluOtherPoly_mul ha).symm
      rw [hDa]
      simp only [C_add, C_mul, C_pow, C_ofNat]
      ring
    calc X ^ 3 * veluNumPoly S A B
        = X ^ 4 * D ^ 2 + X * (X ^ 2 * (∑ a ∈ S,
            (C (veluVx A a) * (X - C a) + C (veluUx A B a)) * veluOtherPoly S a ^ 2)) := by
          unfold veluNumPoly; ring
      _ = P_N * D ^ 2 + E_N := by
          rw [hsum_id]
          dsimp only [P_N, E_N]
          ring
  have hEN_deg : E_N.natDegree ≤ 2 * m := by
    dsimp only [E_N]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have hs : (∑ a ∈ S,
        (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
          C (a ^ 2 * (veluUx A B a + a * veluVx A a))) * veluOtherPoly S a ^ 2).natDegree ≤
        2 * m - 1 := by
      refine (natDegree_sum_le S _).trans (Finset.sup_le fun a ha ↦ ?_)
      refine natDegree_mul_le.trans ?_
      have h1 : (C (a * (2 * veluUx A B a + a * veluVx A a)) * X -
          C (a ^ 2 * (veluUx A B a + a * veluVx A a))).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans
          (max_le (natDegree_C_mul_X_le _ 1 le_rfl) (by rw [natDegree_C]; omega))
      have h2 : (veluOtherPoly S a ^ 2).natDegree ≤ 2 * (m - 1) := by
        refine natDegree_pow_le.trans ?_
        rw [veluOtherPoly_natDegree ha]
      omega
    omega
  -- Step 2: `X ^ 3 * M = P_M * D ^ 3 + E_M` with `deg E_M ≤ 3 m - 1`.
  set P_M : K[X] := X ^ 3 - C V * X - C (2 * W)
  set E_M : K[X] := -(∑ a ∈ S,
    (C (3 * a ^ 2 * veluVx A a + 6 * a * veluUx A B a) * X ^ 2 -
      C (5 * a ^ 3 * veluVx A a + 6 * a ^ 2 * veluUx A B a) * X +
      C (2 * a ^ 4 * veluVx A a + 2 * a ^ 3 * veluUx A B a)) * veluOtherPoly S a ^ 3)
  have hX3M : X ^ 3 * veluSlopePoly S A B = P_M * D ^ 3 + E_M := by
    have hsum_id : X ^ 3 * (∑ a ∈ S,
        (C (veluVx A a) * (X - C a) + C (2 * veluUx A B a)) * veluOtherPoly S a ^ 3) =
        (C V * X + C (2 * W)) * D ^ 3 +
          ∑ a ∈ S, (C (3 * a ^ 2 * veluVx A a + 6 * a * veluUx A B a) * X ^ 2 -
            C (5 * a ^ 3 * veluVx A a + 6 * a ^ 2 * veluUx A B a) * X +
            C (2 * a ^ 4 * veluVx A a + 2 * a ^ 3 * veluUx A B a)) * veluOtherPoly S a ^ 3 := by
      have hV : C V = ∑ a ∈ S, C (veluVx A a) := by simp [V, veluSumV, map_sum]
      have h2W : C (2 * W) = ∑ a ∈ S, C (2 * (veluUx A B a + a * veluVx A a)) := by
        simp [W, veluSumW, Finset.mul_sum, map_sum]
      have hsplit : (C V * X + C (2 * W)) * D ^ 3 = C V * (X * D ^ 3) + C (2 * W) * D ^ 3 := by
        ring
      rw [Finset.mul_sum, hsplit, hV, h2W, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hDa : D = (X - C a) * veluOtherPoly S a := (veluOtherPoly_mul ha).symm
      rw [hDa]
      simp only [C_add, C_mul, C_pow, C_ofNat]
      ring
    calc X ^ 3 * veluSlopePoly S A B
        = X ^ 3 * D ^ 3 - X ^ 3 * (∑ a ∈ S,
            (C (veluVx A a) * (X - C a) + C (2 * veluUx A B a)) * veluOtherPoly S a ^ 3) := by
          unfold veluSlopePoly; ring
      _ = P_M * D ^ 3 + E_M := by
          rw [hsum_id]
          dsimp only [P_M, E_M]
          ring
  have hEM_deg : E_M.natDegree ≤ 3 * m - 1 := by
    dsimp only [E_M]
    rw [natDegree_neg]
    refine (natDegree_sum_le S _).trans (Finset.sup_le fun a ha ↦ ?_)
    refine natDegree_mul_le.trans ?_
    have h1 : (C (3 * a ^ 2 * veluVx A a + 6 * a * veluUx A B a) * X ^ 2 -
        C (5 * a ^ 3 * veluVx A a + 6 * a ^ 2 * veluUx A B a) * X +
        C (2 * a ^ 4 * veluVx A a + 2 * a ^ 3 * veluUx A B a)).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      exact (natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_X_pow_le _ 2)) (natDegree_C_mul_X_le _ 2 (by omega)))
    have h2 : (veluOtherPoly S a ^ 3).natDegree ≤ 3 * (m - 1) := by
      refine natDegree_pow_le.trans ?_
      rw [veluOtherPoly_natDegree ha]
    omega
  -- Step 3: Expand `X ^ 9 * veluResidualPoly S A B` and bound its degree by `6 m + 8`.
  set L_lead : K[X] :=
    C (-3 * A * V + 3 * V ^ 2) * X ^ 8 +
      C (-5 * A * W - 2 * B * V + 3 * V * W) * X ^ 7 +
      C (A * V ^ 2 - 4 * B * W - V ^ 3 + W ^ 2) * X ^ 6 +
      C (4 * A * V * W + B * V ^ 2 - 3 * V ^ 2 * W) * X ^ 5 +
      C (4 * A * W ^ 2 + 4 * B * V * W - 3 * V * W ^ 2) * X ^ 4 +
      C (4 * B * W ^ 2 - W ^ 3) * X ^ 3
  have hlead_id : X ^ 3 * (X ^ 3 + C A * X + C B) * P_M ^ 2 -
      (P_N ^ 3 + C (veluA S A) * X ^ 6 * P_N + C (veluB S A B) * X ^ 9) = L_lead := by
    dsimp only [P_M, P_N, L_lead, veluA, veluB]
    simp only [C_add, C_sub, C_mul, C_neg, C_pow, C_ofNat]
    ring
  have hX9R : X ^ 9 * veluResidualPoly S A B =
      L_lead * D ^ 6 +
        X ^ 3 * (X ^ 3 + C A * X + C B) * (C 2 * P_M * D ^ 3 * E_M + E_M ^ 2) -
        (C 3 * P_N ^ 2 * D ^ 4 * E_N + C 3 * P_N * D ^ 2 * E_N ^ 2 + E_N ^ 3 +
          C (veluA S A) * X ^ 6 * E_N * D ^ 4) := by
    have h1 : X ^ 9 * ((X ^ 3 + C A * X + C B) * veluSlopePoly S A B ^ 2) =
        X ^ 3 * (X ^ 3 + C A * X + C B) * (X ^ 3 * veluSlopePoly S A B) ^ 2 := by ring
    have h2 : X ^ 9 * (veluNumPoly S A B ^ 3 + C (veluA S A) * veluNumPoly S A B * D ^ 4 +
        C (veluB S A B) * D ^ 6) =
        (X ^ 3 * veluNumPoly S A B) ^ 3 +
          C (veluA S A) * X ^ 6 * (X ^ 3 * veluNumPoly S A B) * D ^ 4 +
          C (veluB S A B) * X ^ 9 * D ^ 6 := by ring
    unfold veluResidualPoly
    rw [mul_sub, h1, h2, hX3M, hX3N, ← hlead_id, C_ofNat, C_ofNat]
    ring
  have hPN_deg : P_N.natDegree ≤ 4 := by
    dsimp only [P_N]
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_le _ 4 (by omega)))
    exact (natDegree_add_le _ _).trans
      (max_le (by rw [natDegree_X_pow]) (((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by omega))))
  have hPM_deg : P_M.natDegree ≤ 3 := by
    dsimp only [P_M]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact (natDegree_sub_le _ _).trans
      (max_le (by rw [natDegree_X_pow]) (natDegree_C_mul_X_le _ 3 (by omega)))
  have hL_deg : L_lead.natDegree ≤ 8 := by
    dsimp only [L_lead]
    refine (natDegree_add_le _ _).trans (max_le ?_ (((Polynomial.natDegree_C_mul_X_pow_le _ 3).trans (by omega))))
    refine (natDegree_add_le _ _).trans (max_le ?_ (((Polynomial.natDegree_C_mul_X_pow_le _ 4).trans (by omega))))
    refine (natDegree_add_le _ _).trans (max_le ?_ (((Polynomial.natDegree_C_mul_X_pow_le _ 5).trans (by omega))))
    refine (natDegree_add_le _ _).trans (max_le ?_ (((Polynomial.natDegree_C_mul_X_pow_le _ 6).trans (by omega))))
    exact (natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_X_pow_le _ 8)) (((Polynomial.natDegree_C_mul_X_pow_le _ 7).trans (by omega))))
  have hcub_deg : (X ^ 3 * (X ^ 3 + C A * X + C B)).natDegree ≤ 6 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have hf : (X ^ 3 + C A * X + C B).natDegree ≤ 3 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      exact (natDegree_add_le _ _).trans
        (max_le (by rw [natDegree_X_pow]) (natDegree_C_mul_X_le _ 3 (by omega)))
    exact Nat.add_le_add_left hf 3
  have hD_pow_deg : ∀ k : ℕ, (D ^ k).natDegree ≤ k * m := fun k ↦
    natDegree_pow_le.trans (by rw [hD_deg])
  have hmul4_deg : ∀ (p₁ p₂ p₃ p₄ : K[X]),
      (p₁ * p₂ * p₃ * p₄).natDegree ≤ p₁.natDegree + p₂.natDegree + p₃.natDegree + p₄.natDegree := by
    intro p₁ p₂ p₃ p₄
    refine natDegree_mul_le.trans (Nat.add_le_add_right ?_ _)
    exact natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have hdeg_X9R : (X ^ 9 * veluResidualPoly S A B).natDegree ≤ 6 * m + 8 := by
    have hm_pos : 1 ≤ m := hm
    rw [hX9R]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans ((Nat.add_le_add hL_deg (hD_pow_deg 6)).trans (by omega))
      · refine natDegree_mul_le.trans ((Nat.add_le_add_left ?_ _).trans
          ((Nat.add_le_add_right hcub_deg _).trans (by omega : 6 + (6 * m + 2) ≤ 6 * m + 8)))
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (hmul4_deg _ _ _ _).trans ?_
          rw [natDegree_C]
          have h3 := hD_pow_deg 3
          omega
        · exact natDegree_pow_le.trans (by omega)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (hmul4_deg _ _ _ _).trans ?_
            rw [natDegree_C]
            have hp2 : (P_N ^ 2).natDegree ≤ 8 :=
              natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hPN_deg)
            have hd4 := hD_pow_deg 4
            linarith
          · refine (hmul4_deg _ _ _ _).trans ?_
            rw [natDegree_C]
            have he2 : (E_N ^ 2).natDegree ≤ 4 * m :=
              natDegree_pow_le.trans (by linarith)
            have hd2 := hD_pow_deg 2
            linarith
        · exact natDegree_pow_le.trans (by linarith)
      · refine (hmul4_deg _ _ _ _).trans ?_
        rw [natDegree_C, natDegree_X_pow]
        have hd4 := hD_pow_deg 4
        linarith
  have hX9_ne : (X ^ 9 : K[X]) ≠ 0 := pow_ne_zero 9 X_ne_zero
  rw [natDegree_mul hX9_ne h0, natDegree_X_pow] at hdeg_X9R
  linarith

end VeluPolynomialIdentities

/-! ### Odd-order finite subgroups, translation invariance, and exact Vélu equation -/

section OddOrderSubgroupVelu

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- Predicate that a `Finset` `G` of points on `shortWeierstrassCurve A B` is a finite subgroup of
odd order: containing `0`, closed under `-` and `+`, and free of nonzero `2`-torsion points.
The last field expresses odd order for a finite subgroup, by Cauchy's theorem. -/
structure IsOddOrderFiniteSubgroup {A B : K}
    (G : Finset (shortWeierstrassCurve A B).toAffine.Point) : Prop where
  zero_mem : (0 : (shortWeierstrassCurve A B).toAffine.Point) ∈ G
  neg_mem : ∀ {P}, P ∈ G → -P ∈ G
  add_mem : ∀ {P Q}, P ∈ G → Q ∈ G → P + Q ∈ G
  ne_neg_of_ne_zero : ∀ {Q}, Q ∈ G → Q ≠ 0 → Q ≠ -Q

/-- Set `S = { x(Q) : Q ∈ G \ {0} }` of distinct `x`-coordinates of nonidentity points of `G`. -/
def veluXCoordSet {A B : K} (G : Finset (shortWeierstrassCurve A B).toAffine.Point) :
    Finset K :=
  (G.erase 0).image shortPointX

omit [CharZero K] in
theorem not_mem_of_x_not_mem_veluXCoordSet {A B x y : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    Affine.Point.some x y h ∉ G := by
  intro hmem
  apply hx
  unfold veluXCoordSet
  refine Finset.mem_image.mpr ⟨Affine.Point.some x y h, ?_, rfl⟩
  exact Finset.mem_erase.mpr ⟨(fun h0 ↦ by nomatch h0), hmem⟩

omit [CharZero K] in
theorem oddOrderSubgroup_fiber_eq_pair {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G) {a : K} (ha : a ∈ veluXCoordSet G) :
    ∃ (b : K) (hns : (shortWeierstrassCurve A B).toAffine.Nonsingular a b),
      let Q := Affine.Point.some a b hns
      Q ≠ -Q ∧
        {R ∈ G.erase 0 | shortPointX R = a} = ({Q, -Q} : Finset _) := by
  obtain ⟨Q, hQ_er, hQx⟩ := Finset.mem_image.mp ha
  have hQ_ne0 : Q ≠ 0 := (Finset.mem_erase.mp hQ_er).1
  have hQ_G : Q ∈ G := (Finset.mem_erase.mp hQ_er).2
  cases Q with
  | zero => exact (hQ_ne0 rfl).elim
  | some a' b hns =>
    dsimp only [shortPointX, LocalReduction.nativeAffineCoordinates] at hQx
    subst hQx
    have hne_neg : Affine.Point.some a' b hns ≠ -Affine.Point.some a' b hns :=
      hG.ne_neg_of_ne_zero hQ_G hQ_ne0
    refine ⟨b, hns, hne_neg, ?_⟩
    ext R
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hR0, _⟩, hRx⟩
      cases R with
      | zero => exact (hR0 rfl).elim
      | some rx ry hnsR =>
        dsimp only [shortPointX, LocalReduction.nativeAffineCoordinates] at hRx
        subst hRx
        exact (Affine.Point.X_eq_iff (h₁ := hnsR) (h₂ := hns)).mp rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨hQ_ne0, hQ_G⟩, rfl⟩
      · refine ⟨⟨?_, hG.neg_mem hQ_G⟩, ?_⟩
        · intro h0
          apply hQ_ne0
          simpa using congrArg Neg.neg h0
        · rw [Affine.Point.neg_some]
          rfl

omit [CharZero K] in
theorem veluXCoordSet_card_mul_two_add_one {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G) :
    2 * (veluXCoordSet G).card + 1 = G.card := by
  have hmaps : ∀ Q ∈ G.erase 0, shortPointX Q ∈ veluXCoordSet G :=
    fun Q hQ ↦ Finset.mem_image_of_mem shortPointX hQ
  have hcard_fb := Finset.card_eq_sum_card_fiberwise hmaps
  have hcard_er : (G.erase 0).card = ∑ a ∈ veluXCoordSet G, 2 := by
    rw [hcard_fb]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨b, hns, hne_neg, hfib⟩ := oddOrderSubgroup_fiber_eq_pair hG ha
    rw [hfib, Finset.card_pair hne_neg]
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hcard_er
  have hG_er : (G.erase 0).card + 1 = G.card := Finset.card_erase_add_one hG.zero_mem
  omega

omit [CharZero K] in
theorem pair_sum_veluX_and_veluY {A B x y a b : K}
    (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hQ : (shortWeierstrassCurve A B).toAffine.Nonsingular a b)
    (hxa : x ≠ a) :
    let P := Affine.Point.some x y hP
    let Q := Affine.Point.some a b hQ
    (shortPointX (P + Q) - a) + (shortPointX (P + (-Q)) - a) =
        veluVx A a / (x - a) + veluUx A B a / (x - a) ^ 2 ∧
      shortPointY (P + Q) + shortPointY (P + (-Q)) =
        y * (-(veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)) := by
  dsimp only
  have hcP := shortCurve_eq_of_affine hP.1
  have hcQ := shortCurve_eq_of_affine hQ.1
  have hsub : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have hsum1 : ¬ (x = a ∧ y = (shortWeierstrassCurve A B).toAffine.negY a b) :=
    fun h ↦ hxa h.1
  have hsum2 : ¬ (x = a ∧ y = (shortWeierstrassCurve A B).toAffine.negY a
      ((shortWeierstrassCurve A B).toAffine.negY a b)) :=
    fun h ↦ hxa h.1
  rw [Affine.Point.neg_some, Affine.Point.add_some hsum1, Affine.Point.add_some hsum2]
  dsimp only [shortPointX, shortPointY, LocalReduction.nativeAffineCoordinates]
  rw [Affine.slope_of_X_ne hxa, Affine.slope_of_X_ne hxa]
  dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve,
    veluVx, veluUx]
  constructor
  · field_simp [hsub]
    linear_combination 2 * hcP + 2 * hcQ
  · field_simp [hsub]
    linear_combination -2 * y * hcP - 6 * y * hcQ

omit [CharZero K] in
theorem veluX_and_veluY_eq_group_sum {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G)
    {x y : K} (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    let P := Affine.Point.some x y hP
    let S := veluXCoordSet G
    veluX S A B x = x + ∑ Q ∈ G.erase 0, (shortPointX (P + Q) - shortPointX Q) ∧
      veluY S A B x y = ∑ Q ∈ G, shortPointY (P + Q) := by
  dsimp only
  set P := Affine.Point.some x y hP
  set S := veluXCoordSet G
  have hpartX := (Finset.sum_fiberwise_of_maps_to
    (s := G.erase 0) (t := S) (g := shortPointX)
    (fun Q hQ ↦ Finset.mem_image_of_mem shortPointX hQ)
    (fun Q ↦ shortPointX (P + Q) - shortPointX Q)).symm
  have hpartY := (Finset.sum_fiberwise_of_maps_to
    (s := G.erase 0) (t := S) (g := shortPointX)
    (fun Q hQ ↦ Finset.mem_image_of_mem shortPointX hQ)
    (fun Q ↦ shortPointY (P + Q))).symm
  have hfib : ∀ a ∈ S,
      (∑ Q ∈ (G.erase 0).filter (fun Q ↦ shortPointX Q = a),
          (shortPointX (P + Q) - shortPointX Q)) =
        veluVx A a / (x - a) + veluUx A B a / (x - a) ^ 2 ∧
      (∑ Q ∈ (G.erase 0).filter (fun Q ↦ shortPointX Q = a), shortPointY (P + Q)) =
        y * (-(veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)) := by
    intro a ha
    obtain ⟨b, hQ₀, hQ_ne_neg, hfilter_eq⟩ := oddOrderSubgroup_fiber_eq_pair hG ha
    set Q := Affine.Point.some a b hQ₀
    have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
    obtain ⟨hpairX, hpairY⟩ := pair_sum_veluX_and_veluY hP hQ₀ hxa
    have hneg_x : shortPointX (-Q) = a := by
      dsimp only [Q]; rw [Affine.Point.neg_some]; rfl
    have hxQ : shortPointX Q = a := rfl
    rw [hfilter_eq, Finset.sum_pair hQ_ne_neg, Finset.sum_pair hQ_ne_neg, hxQ, hneg_x]
    exact ⟨hpairX, hpairY⟩
  constructor
  · unfold veluX
    rw [hpartX]
    congr 1
    exact Finset.sum_congr rfl fun a ha ↦ (hfib a ha).1.symm
  · have hG_split : (∑ Q ∈ G, shortPointY (P + Q)) =
        shortPointY (P + 0) + ∑ Q ∈ G.erase 0, shortPointY (P + Q) :=
      (Finset.add_sum_erase G (fun Q ↦ shortPointY (P + Q)) hG.zero_mem).symm
    rw [hG_split, add_zero]
    have hyP : shortPointY P = y := rfl
    rw [hyP, hpartY]
    have hsumY : (∑ a ∈ S, ∑ Q ∈ (G.erase 0).filter (fun Q ↦ shortPointX Q = a),
        shortPointY (P + Q)) =
        ∑ a ∈ S, y * (-(veluVx A a / (x - a) ^ 2 + 2 * veluUx A B a / (x - a) ^ 3)) :=
      Finset.sum_congr rfl fun a ha ↦ (hfib a ha).2
    rw [hsumY, ← Finset.mul_sum, Finset.sum_neg_distrib]
    unfold veluY veluXDeriv
    ring

omit [CharZero K] in
/-- **`G`-Translation Invariance of Vélu's `(X_G, Y_G)`**:
For any `Q₀ ∈ G` and any affine point `P = (x, y)` with `x ∉ veluXCoordSet G`, the translate
`P + Q₀` is an affine point `(x₁, y₁)` with `x₁ ∉ veluXCoordSet G`,
`veluX S A B x₁ = veluX S A B x`, and `veluY S A B x₁ y₁ = veluY S A B x y`. -/
theorem velu_translate_invariance {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G)
    {Q₀ : (shortWeierstrassCurve A B).toAffine.Point} (hQ₀ : Q₀ ∈ G)
    {x y : K} (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    ∃ (x₁ y₁ : K) (hP₁ : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y₁),
      Affine.Point.some x y hP + Q₀ = Affine.Point.some x₁ y₁ hP₁ ∧
        x₁ ∉ veluXCoordSet G ∧
        veluX (veluXCoordSet G) A B x₁ = veluX (veluXCoordSet G) A B x ∧
        veluY (veluXCoordSet G) A B x₁ y₁ = veluY (veluXCoordSet G) A B x y := by
  set P := Affine.Point.some x y hP
  set S := veluXCoordSet G
  have hP_not_G : P ∉ G := not_mem_of_x_not_mem_veluXCoordSet hP hx
  have hPQ₀_not_G : P + Q₀ ∉ G := by
    intro hmem
    have h1 : (P + Q₀) + (-Q₀) ∈ G := hG.add_mem hmem (hG.neg_mem hQ₀)
    rw [add_neg_cancel_right] at h1
    exact hP_not_G h1
  cases hPQ₀ : P + Q₀ with
  | zero => exact (hPQ₀_not_G (hPQ₀ ▸ hG.zero_mem)).elim
  | some x₁ y₁ hP₁ =>
    have hx₁_not_S : x₁ ∉ S := by
      intro hx₁S
      obtain ⟨Q₁, hQ₁_er, hQ₁_x⟩ := Finset.mem_image.mp hx₁S
      obtain ⟨hQ₁_ne0, hQ₁_G⟩ := Finset.mem_erase.mp hQ₁_er
      cases Q₁ with
      | zero => exact (hQ₁_ne0 rfl).elim
      | some a₁ b₁ hQ₁ =>
        dsimp only [shortPointX, LocalReduction.nativeAffineCoordinates] at hQ₁_x
        subst hQ₁_x
        rcases (Affine.Point.X_eq_iff (h₁ := hP₁) (h₂ := hQ₁)).mp rfl with heq | heq
        · exact hPQ₀_not_G (hPQ₀ ▸ heq ▸ hQ₁_G)
        · exact hPQ₀_not_G (hPQ₀ ▸ heq ▸ hG.neg_mem hQ₁_G)
    refine ⟨x₁, y₁, hP₁, rfl, hx₁_not_S, ?_, ?_⟩
    · obtain ⟨hX0, _⟩ := veluX_and_veluY_eq_group_sum hG hP hx
      obtain ⟨hX1, _⟩ := veluX_and_veluY_eq_group_sum hG hP₁ hx₁_not_S
      rw [hX1, hX0, ← hPQ₀]
      have h1 : x₁ + ∑ Q ∈ G.erase 0, (shortPointX ((P + Q₀) + Q) - shortPointX Q) =
          (∑ Q ∈ G, shortPointX (P + (Q₀ + Q))) - ∑ Q ∈ G.erase 0, shortPointX Q := by
        have hsp := (Finset.add_sum_erase G (fun Q ↦ shortPointX ((P + Q₀) + Q)) hG.zero_mem).symm
        have hx1_eq : shortPointX ((P + Q₀) + 0) = x₁ := by rw [add_zero, hPQ₀]; rfl
        rw [Finset.sum_sub_distrib]
        have hassoc : (∑ Q ∈ G, shortPointX ((P + Q₀) + Q)) =
            ∑ Q ∈ G, shortPointX (P + (Q₀ + Q)) :=
          Finset.sum_congr rfl fun Q _ ↦ by rw [add_assoc]
        rw [← hassoc, hsp, hx1_eq]
        ring
      have h2 : x + ∑ Q ∈ G.erase 0, (shortPointX (P + Q) - shortPointX Q) =
          (∑ Q ∈ G, shortPointX (P + Q)) - ∑ Q ∈ G.erase 0, shortPointX Q := by
        have hsp := (Finset.add_sum_erase G (fun Q ↦ shortPointX (P + Q)) hG.zero_mem).symm
        have hx_eq : shortPointX (P + 0) = x := by rw [add_zero]; rfl
        rw [Finset.sum_sub_distrib, hsp, hx_eq]
        ring
      rw [h1, h2]
      congr 1
      refine Finset.sum_bij (fun Q _ ↦ Q₀ + Q) (fun Q hQ ↦ hG.add_mem hQ₀ hQ)
        (fun Q₁ _ Q₂ _ h ↦ add_left_cancel h)
        (fun R hR ↦ ⟨-Q₀ + R, hG.add_mem (hG.neg_mem hQ₀) hR, add_neg_cancel_left Q₀ R⟩)
        (fun _ _ ↦ rfl)
    · obtain ⟨_, hY0⟩ := veluX_and_veluY_eq_group_sum hG hP hx
      obtain ⟨_, hY1⟩ := veluX_and_veluY_eq_group_sum hG hP₁ hx₁_not_S
      rw [hY1, hY0, ← hPQ₀]
      refine Finset.sum_bij (fun Q _ ↦ Q₀ + Q) (fun Q hQ ↦ hG.add_mem hQ₀ hQ)
        (fun Q₁ _ Q₂ _ h ↦ add_left_cancel h)
        (fun R hR ↦ ⟨-Q₀ + R, hG.add_mem (hG.neg_mem hQ₀) hR, add_neg_cancel_left Q₀ R⟩)
        (fun Q _ ↦ by rw [add_assoc])

omit [DecidableEq K] in
private theorem polynomial_eq_zero_of_eval_zero_outside_finset {P : K[X]} (B : Finset K)
    (h : ∀ x : K, x ∉ B → P.eval x = 0) : P = 0 := by
  have hInf : Infinite K := Infinite.of_injective (fun n : ℕ ↦ (n : K)) Nat.cast_injective
  exact Polynomial.eq_zero_of_infinite_isRoot P
    ((@Set.Finite.infinite_compl K hInf (↑B : Set K) B.finite_toSet).mono (fun x hx ↦ h x hx))

/-- Reduction of `(E_0(X) + O_0 · y)^j` modulo `y² - f(X)` into univariate pair `(E_j, O_j) ∈ K[X]²`. -/
def curvePowerPair (f E₀ : K[X]) (c₀ : K) : ℕ → K[X] × K[X]
  | 0 => (1, 0)
  | j + 1 =>
    let p := curvePowerPair f E₀ c₀ j
    (p.1 * E₀ + C c₀ * p.2 * f, C c₀ * p.1 + p.2 * E₀)

omit [DecidableEq K] [CharZero K] in
theorem curvePowerPair_eval (f E₀ : K[X]) (c₀ : K) (j : ℕ) {x y : K}
    (hy : y ^ 2 = f.eval x) :
    (curvePowerPair f E₀ c₀ j).1.eval x + y * (curvePowerPair f E₀ c₀ j).2.eval x =
      (E₀.eval x + c₀ * y) ^ j := by
  induction j with
  | zero => simp [curvePowerPair]
  | succ j ih =>
    dsimp only [curvePowerPair]
    simp only [eval_add, eval_mul, eval_C]
    calc ((curvePowerPair f E₀ c₀ j).1.eval x * E₀.eval x +
            c₀ * (curvePowerPair f E₀ c₀ j).2.eval x * f.eval x) +
          y * (c₀ * (curvePowerPair f E₀ c₀ j).1.eval x +
            (curvePowerPair f E₀ c₀ j).2.eval x * E₀.eval x)
        = ((curvePowerPair f E₀ c₀ j).1.eval x + y * (curvePowerPair f E₀ c₀ j).2.eval x) *
            (E₀.eval x + c₀ * y) +
          c₀ * (curvePowerPair f E₀ c₀ j).2.eval x * (f.eval x - y ^ 2) := by ring
      _ = (E₀.eval x + c₀ * y) ^ (j + 1) := by
          rw [ih, hy, sub_self, mul_zero, add_zero, pow_succ]

/-- **Exact Vanishing of Vélu's Residual Polynomial over Algebraically Closed Fields**:
For any odd-order finite subgroup `G` of `shortWeierstrassCurve A B` over an algebraically closed field `K` of characteristic zero,
`veluResidualPoly (veluXCoordSet G) A B = 0`. -/
theorem veluResidualPoly_eq_zero_of_isAlgClosed [IsAlgClosed K] {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G) :
    veluResidualPoly (veluXCoordSet G) A B = 0 := by
  set S := veluXCoordSet G
  by_contra hPR_ne
  have hdeg_lt : (veluResidualPoly S A B).natDegree < 6 * S.card :=
    (veluResidualPoly_eq_zero_or_natDegree_lt S A B).resolve_left hPR_ne
  -- Cancel all shared roots `a ∈ S` between `P_R` and `D_S ^ 6`.
  have hcancel : ∀ (k : ℕ) (U V : K[X]), U.natDegree = k → U ≠ 0 →
      V.Monic → U.natDegree < V.natDegree →
      (∀ r : K, V.eval r = 0 → r ∈ S) →
      (∀ x : K, x ∉ S → U.eval x * (veluDenPoly S).eval x ^ 6 =
        V.eval x * (veluResidualPoly S A B).eval x) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U V hk hU_ne hV_monic hUV_lt hV_roots hrat
      have hV_deg_pos : 0 < V.natDegree := Nat.zero_lt_of_lt hUV_lt
      obtain ⟨a₀, ha₀_root⟩ :=
        IsAlgClosed.exists_root V (natDegree_pos_iff_degree_pos.mp hV_deg_pos).ne'
      rw [IsRoot] at ha₀_root
      have ha₀_S : a₀ ∈ S := hV_roots a₀ ha₀_root
      by_cases hU_root : U.eval a₀ = 0
      · obtain ⟨U₁, hU₁⟩ := dvd_iff_isRoot.mpr hU_root
        obtain ⟨V₁, hV₁⟩ := dvd_iff_isRoot.mpr ha₀_root
        have hlin_ne : (X - C a₀ : K[X]) ≠ 0 := X_sub_C_ne_zero a₀
        have hU₁_ne : U₁ ≠ 0 := fun h0 ↦ hU_ne (by rw [hU₁, h0, mul_zero])
        have hV₁_monic : V₁.Monic := by
          have hm : ((X - C a₀) * V₁).leadingCoeff = 1 := hV₁ ▸ hV_monic
          rw [leadingCoeff_mul, (monic_X_sub_C a₀).leadingCoeff, one_mul] at hm
          exact hm
        have hU_deg : U.natDegree = U₁.natDegree + 1 := by
          rw [hU₁, natDegree_mul hlin_ne hU₁_ne, natDegree_X_sub_C, add_comm]
        have hV_deg : V.natDegree = V₁.natDegree + 1 := by
          rw [hV₁, (monic_X_sub_C a₀).natDegree_mul hV₁_monic, natDegree_X_sub_C, add_comm]
        refine ih U₁.natDegree (by omega) U₁ V₁ rfl hU₁_ne hV₁_monic (by omega) ?_ ?_
        · intro r hr
          apply hV_roots r
          rw [hV₁, eval_mul, hr, mul_zero]
        · intro x hx
          have hxa : x - a₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha₀_S)
          have hr := hrat x hx
          rw [hU₁, hV₁, eval_mul, eval_mul, eval_sub, eval_X, eval_C] at hr
          have hr' : (x - a₀) * (U₁.eval x * (veluDenPoly S).eval x ^ 6) =
              (x - a₀) * (V₁.eval x * (veluResidualPoly S A B).eval x) := by
            linear_combination hr
          exact mul_left_cancel₀ hxa hr'
      · obtain ⟨Q₀, hQ₀_er, hQ₀_x⟩ := Finset.mem_image.mp ha₀_S
        obtain ⟨hQ₀_ne0, hQ₀_G⟩ := Finset.mem_erase.mp hQ₀_er
        cases Q₀ with
        | zero => exact (hQ₀_ne0 rfl).elim
        | some a₀' b₀ hQ₀ =>
          dsimp only [shortPointX, LocalReduction.nativeAffineCoordinates] at hQ₀_x
          subst a₀'
          have hb₀_ne : b₀ ≠ 0 := by
            intro hb0
            apply hG.ne_neg_of_ne_zero hQ₀_G hQ₀_ne0
            rw [Affine.Point.neg_some]
            congr 1
            simp [Affine.negY, shortWeierstrassCurve, hb0]
          have hcQ₀ := shortCurve_eq_of_affine hQ₀.1
          set f_poly : K[X] := X ^ 3 + C A * X + C B
          set E₀ : K[X] := f_poly + C (a₀ ^ 3 + A * a₀ + B) - (X + C a₀) * (X - C a₀) ^ 2
          set d := V.natDegree
          let V_even : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (V.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).1 * (X - C a₀) ^ (2 * (d - j))
          let V_odd : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (V.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).2 * (X - C a₀) ^ (2 * (d - j))
          let U_even : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (U.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).1 * (X - C a₀) ^ (2 * (d - j))
          let U_odd : K[X] := ∑ j ∈ Finset.range (d + 1),
            C (U.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).2 * (X - C a₀) ^ (2 * (d - j))
          let Δ_even : K[X] := U * V_even - V * U_even
          let Δ_odd : K[X] := U * V_odd - V * U_odd
          have hpoly_homog : ∀ (P : K[X]) (hP_deg : P.natDegree ≤ d) {x₁ y₁ : K}
              (hx₁a : x₁ - a₀ ≠ 0) (hy₁ : y₁ ^ 2 = f_poly.eval x₁),
              (∑ j ∈ Finset.range (d + 1),
                C (P.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).1 *
                  (X - C a₀) ^ (2 * (d - j))).eval x₁ +
                y₁ * (∑ j ∈ Finset.range (d + 1),
                  C (P.coeff j) * (curvePowerPair f_poly E₀ (2 * b₀) j).2 *
                    (X - C a₀) ^ (2 * (d - j))).eval x₁ =
                (x₁ - a₀) ^ (2 * d) *
                  P.eval (((y₁ + b₀) / (x₁ - a₀)) ^ 2 - x₁ - a₀) := by
            intro P hP_deg x₁ y₁ hx₁a hy₁
            have hN₀ : E₀.eval x₁ + 2 * b₀ * y₁ =
                (y₁ + b₀) ^ 2 - (x₁ + a₀) * (x₁ - a₀) ^ 2 := by
              have hEev : E₀.eval x₁ = f_poly.eval x₁ + (a₀ ^ 3 + A * a₀ + B) -
                  (x₁ + a₀) * (x₁ - a₀) ^ 2 := by
                simp [E₀]
              rw [hEev, ← hy₁, ← hcQ₀]
              ring
            have hx_sub : ((y₁ + b₀) / (x₁ - a₀)) ^ 2 - x₁ - a₀ =
                (E₀.eval x₁ + 2 * b₀ * y₁) / (x₁ - a₀) ^ 2 := by
              rw [hN₀]
              field_simp [hx₁a]
              ring
            rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib,
              hx_sub, eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]
            have hpair := curvePowerPair_eval f_poly E₀ (2 * b₀) j hy₁
            have hpow_split : (x₁ - a₀) ^ (2 * d) =
                (x₁ - a₀) ^ (2 * j) * (x₁ - a₀) ^ (2 * (d - j)) := by
              rw [← pow_add]
              congr 1
              omega
            have hpow_cancel : (x₁ - a₀) ^ (2 * j) *
                ((E₀.eval x₁ + 2 * b₀ * y₁) / (x₁ - a₀) ^ 2) ^ j =
                (E₀.eval x₁ + 2 * b₀ * y₁) ^ j := by
              rw [div_pow, ← pow_mul, mul_comm 2 j, mul_div_cancel₀ _ (pow_ne_zero _ hx₁a)]
            calc P.coeff j * (curvePowerPair f_poly E₀ (2 * b₀) j).1.eval x₁ *
                    (x₁ - a₀) ^ (2 * (d - j)) +
                  y₁ * (P.coeff j * (curvePowerPair f_poly E₀ (2 * b₀) j).2.eval x₁ *
                    (x₁ - a₀) ^ (2 * (d - j)))
                = P.coeff j * ((curvePowerPair f_poly E₀ (2 * b₀) j).1.eval x₁ +
                    y₁ * (curvePowerPair f_poly E₀ (2 * b₀) j).2.eval x₁) *
                    (x₁ - a₀) ^ (2 * (d - j)) := by ring
              _ = P.coeff j * (E₀.eval x₁ + 2 * b₀ * y₁) ^ j * (x₁ - a₀) ^ (2 * (d - j)) := by
                  rw [hpair]
              _ = (x₁ - a₀) ^ (2 * d) *
                    (P.coeff j * ((E₀.eval x₁ + 2 * b₀ * y₁) / (x₁ - a₀) ^ 2) ^ j) := by
                  rw [hpow_split, ← hpow_cancel]; ring
          -- Show `Δ_even` and `Δ_odd` vanish outside `B₀ = S ∪ f_poly.roots.toFinset`.
          have hf_ne0 : f_poly ≠ 0 := by
            intro hf0
            have hc3 := congrArg (fun p : K[X] ↦ p.coeff 3) hf0
            simp only [f_poly, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
              coeff_zero] at hc3
            norm_num at hc3
          let B₀ : Finset K := S ∪ f_poly.roots.toFinset
          have hΔ_outside : ∀ x₁ : K, x₁ ∉ B₀ → Δ_even.eval x₁ = 0 ∧ Δ_odd.eval x₁ = 0 := by
            intro x₁ hx₁B
            have hx₁S : x₁ ∉ S := fun h ↦ hx₁B (Finset.mem_union_left _ h)
            have hfx₁_ne : f_poly.eval x₁ ≠ 0 := by
              intro hf0
              apply hx₁B
              refine Finset.mem_union_right _ ?_
              rw [Multiset.mem_toFinset, mem_roots hf_ne0, IsRoot]
              exact hf0
            obtain ⟨y₁, hy₁_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C (f_poly.eval x₁))
              (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_X_pow_sub_C]; omega)).ne'
            rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy₁_root
            have hy₁_ne : y₁ ≠ 0 := by
              intro hy0; rw [hy0, zero_pow (by omega)] at hy₁_root
              exact hfx₁_ne hy₁_root.symm
            have hfev_x₁ : f_poly.eval x₁ = x₁ ^ 3 + A * x₁ + B := by simp [f_poly]
            have hns_pos : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y₁ := by
              rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
              dsimp [shortWeierstrassCurve]
              refine ⟨by linear_combination hy₁_root.trans hfev_x₁, Or.inr ?_⟩
              rw [zero_mul, add_zero, add_zero]
              exact mul_ne_zero two_ne_zero hy₁_ne
            have hns_neg : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ (-y₁) := by
              rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
              dsimp [shortWeierstrassCurve]
              refine ⟨by linear_combination hy₁_root.trans hfev_x₁, Or.inr ?_⟩
              rw [zero_mul, add_zero, add_zero]
              exact mul_ne_zero two_ne_zero (neg_ne_zero.mpr hy₁_ne)
            have heval_curve : ∀ (y : K)
                (hns : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y),
                Δ_even.eval x₁ + y * Δ_odd.eval x₁ = 0 := by
              intro y hns
              have hy_sq : y ^ 2 = f_poly.eval x₁ := by
                have hc := shortCurve_eq_of_affine hns.1
                have hfev : f_poly.eval x₁ = x₁ ^ 3 + A * x₁ + B := by simp [f_poly]
                exact hc.trans hfev.symm
              have hx₁a : x₁ - a₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx₁S (h ▸ ha₀_S)
              obtain ⟨x₂, y₂, hns₂, hadd_eq, hx₂S, hveluX_eq, hveluY_eq⟩ :=
                velu_translate_invariance hG (hG.neg_mem hQ₀_G) hns hx₁S
              have hx₂_formula : x₂ = ((y + b₀) / (x₁ - a₀)) ^ 2 - x₁ - a₀ := by
                have hx₁_ne_a₀ : x₁ ≠ a₀ := fun h ↦ hx₁a (sub_eq_zero.mpr h)
                have hsum_ne : ¬ (x₁ = a₀ ∧ y = (shortWeierstrassCurve A B).toAffine.negY a₀
                    ((shortWeierstrassCurve A B).toAffine.negY a₀ b₀)) :=
                  fun h ↦ hx₁_ne_a₀ h.1
                rw [Affine.Point.neg_some, Affine.Point.add_some hsum_ne] at hadd_eq
                have hx_inj := congrArg shortPointX hadd_eq
                dsimp only [shortPointX, LocalReduction.nativeAffineCoordinates] at hx_inj
                rw [← hx_inj, Affine.slope_of_X_ne hx₁_ne_a₀]
                dsimp [Affine.addX, Affine.negY, shortWeierstrassCurve]
                ring
              have hres_formula : ∀ {u v : K},
                  (shortWeierstrassCurve A B).toAffine.Nonsingular u v → u ∉ S →
                  (veluResidualPoly S A B).eval u / (veluDenPoly S).eval u ^ 6 =
                    (veluY S A B u v) ^ 2 -
                      ((veluX S A B u) ^ 3 + veluA S A * veluX S A B u + veluB S A B) := by
                intro u v hns_u huS
                have hDu_ne : (veluDenPoly S).eval u ≠ 0 := veluDenPoly_eval_ne_zero huS
                have hcu := shortCurve_eq_of_affine hns_u.1
                unfold veluResidualPoly veluY
                simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
                rw [veluNumPoly_eval A B huS, veluSlopePoly_eval A B huS, ← hcu]
                field_simp [hDu_ne]
              have hR_eq : (veluResidualPoly S A B).eval x₁ / (veluDenPoly S).eval x₁ ^ 6 =
                  (veluResidualPoly S A B).eval x₂ / (veluDenPoly S).eval x₂ ^ 6 := by
                rw [hres_formula hns hx₁S, hres_formula hns₂ hx₂S, hveluX_eq, hveluY_eq]
              have hDx₁ : (veluDenPoly S).eval x₁ ^ 6 ≠ 0 :=
                pow_ne_zero 6 (veluDenPoly_eval_ne_zero hx₁S)
              have hDx₂ : (veluDenPoly S).eval x₂ ^ 6 ≠ 0 :=
                pow_ne_zero 6 (veluDenPoly_eval_ne_zero hx₂S)
              have hUV_eq : U.eval x₁ * V.eval x₂ = V.eval x₁ * U.eval x₂ := by
                have hr1 := hrat x₁ hx₁S
                have hr2 := hrat x₂ hx₂S
                have hR12 := (div_eq_div_iff hDx₁ hDx₂).mp hR_eq
                have hmul : (U.eval x₁ * V.eval x₂ - V.eval x₁ * U.eval x₂) *
                    ((veluDenPoly S).eval x₁ ^ 6 * (veluDenPoly S).eval x₂ ^ 6) = 0 := by
                  calc (U.eval x₁ * V.eval x₂ - V.eval x₁ * U.eval x₂) *
                          ((veluDenPoly S).eval x₁ ^ 6 * (veluDenPoly S).eval x₂ ^ 6)
                      = (U.eval x₁ * (veluDenPoly S).eval x₁ ^ 6) *
                          (V.eval x₂ * (veluDenPoly S).eval x₂ ^ 6) -
                        (V.eval x₁ * (veluDenPoly S).eval x₁ ^ 6) *
                          (U.eval x₂ * (veluDenPoly S).eval x₂ ^ 6) := by ring
                    _ = V.eval x₁ * V.eval x₂ *
                          ((veluResidualPoly S A B).eval x₁ * (veluDenPoly S).eval x₂ ^ 6 -
                            (veluResidualPoly S A B).eval x₂ * (veluDenPoly S).eval x₁ ^ 6) := by
                        rw [hr1, hr2]; ring
                    _ = 0 := by rw [sub_eq_zero.mpr hR12, mul_zero]
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hDx₁ hDx₂))
              have hVh := hpoly_homog V le_rfl hx₁a hy_sq
              have hUh := hpoly_homog U hUV_lt.le hx₁a hy_sq
              rw [← hx₂_formula] at hVh hUh
              change (U * V_even - V * U_even).eval x₁ + y * (U * V_odd - V * U_odd).eval x₁ = 0
              simp only [eval_sub, eval_mul]
              calc (U.eval x₁ * V_even.eval x₁ - V.eval x₁ * U_even.eval x₁) +
                      y * (U.eval x₁ * V_odd.eval x₁ - V.eval x₁ * U_odd.eval x₁)
                  = U.eval x₁ * (V_even.eval x₁ + y * V_odd.eval x₁) -
                      V.eval x₁ * (U_even.eval x₁ + y * U_odd.eval x₁) := by ring
                _ = (x₁ - a₀) ^ (2 * d) * (U.eval x₁ * V.eval x₂ - V.eval x₁ * U.eval x₂) := by
                    dsimp only [V_even, V_odd, U_even, U_odd]
                    rw [hVh, hUh]
                    ring
                _ = 0 := by rw [hUV_eq, sub_self, mul_zero]
            have hpos := heval_curve y₁ hns_pos
            have hneg := heval_curve (-y₁) hns_neg
            have hev0 : Δ_even.eval x₁ = 0 := by
              have hsum : 2 * Δ_even.eval x₁ = 0 := by linear_combination hpos + hneg
              exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
            have hod0 : Δ_odd.eval x₁ = 0 := by
              have hdiff : (2 * y₁) * Δ_odd.eval x₁ = 0 := by linear_combination hpos - hneg
              exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero hy₁_ne)
            exact ⟨hev0, hod0⟩
          have hΔ_even_zero : Δ_even = 0 :=
            polynomial_eq_zero_of_eval_zero_outside_finset B₀ fun x hx ↦ (hΔ_outside x hx).1
          have hΔ_odd_zero : Δ_odd = 0 :=
            polynomial_eq_zero_of_eval_zero_outside_finset B₀ fun x hx ↦ (hΔ_outside x hx).2
          have hat_a₀ : Δ_even.eval a₀ + b₀ * Δ_odd.eval a₀ = 0 := by
            rw [hΔ_even_zero, hΔ_odd_zero]
            simp
          have hy_b₀ : b₀ ^ 2 = f_poly.eval a₀ := by
            have hfev : f_poly.eval a₀ = a₀ ^ 3 + A * a₀ + B := by simp [f_poly]
            exact hcQ₀.trans hfev.symm
          have hE₀_a₀ : E₀.eval a₀ + 2 * b₀ * b₀ = 4 * b₀ ^ 2 := by
            have hEev : E₀.eval a₀ = f_poly.eval a₀ + (a₀ ^ 3 + A * a₀ + B) - 0 := by
              simp [E₀]
            rw [hEev, ← hy_b₀, ← hcQ₀]
            ring
          have hV_at_a₀ : V_even.eval a₀ + b₀ * V_odd.eval a₀ = (4 * b₀ ^ 2) ^ d := by
            dsimp only [V_even, V_odd]
            rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib,
              Finset.sum_eq_single d]
            · simp only [eval_mul, eval_C, Nat.sub_self, mul_zero,
                pow_zero, mul_one]
              have hpair := curvePowerPair_eval f_poly E₀ (2 * b₀) d hy_b₀
              have hVd : V.coeff d = 1 := by
                change V.leadingCoeff = 1
                exact hV_monic
              rw [hVd]
              calc 1 * (curvePowerPair f_poly E₀ (2 * b₀) d).1.eval a₀ +
                      b₀ * (1 * (curvePowerPair f_poly E₀ (2 * b₀) d).2.eval a₀)
                  = (E₀.eval a₀ + 2 * b₀ * b₀) ^ d := by linear_combination hpair
                _ = (4 * b₀ ^ 2) ^ d := by rw [hE₀_a₀]
            · intro j hj hjd
              have hjlt : j < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjd
              have hpos_exp : 2 * (d - j) ≠ 0 := by omega
              simp [eval_mul, eval_pow, sub_self, zero_pow hpos_exp]
            · intro hnot
              exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
          have hat_lhs : Δ_even.eval a₀ + b₀ * Δ_odd.eval a₀ =
              U.eval a₀ * (4 * b₀ ^ 2) ^ d := by
            dsimp only [Δ_even, Δ_odd]
            simp only [eval_sub, eval_mul, ha₀_root, zero_mul, sub_zero]
            calc U.eval a₀ * V_even.eval a₀ + b₀ * (U.eval a₀ * V_odd.eval a₀)
                = U.eval a₀ * (V_even.eval a₀ + b₀ * V_odd.eval a₀) := by ring
              _ = U.eval a₀ * (4 * b₀ ^ 2) ^ d := by rw [hV_at_a₀]
          rw [hat_lhs] at hat_a₀
          have h4b_ne : (4 * b₀ ^ 2) ^ d ≠ 0 :=
            pow_ne_zero d (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb₀_ne))
          exact (mul_eq_zero.mp hat_a₀).elim hU_root h4b_ne
  refine hcancel (veluResidualPoly S A B).natDegree (veluResidualPoly S A B)
    (veluDenPoly S ^ 6) rfl hPR_ne ((veluDenPoly_monic S).pow 6) ?_ ?_
    (fun x _ ↦ by rw [eval_pow]; ring)
  · rw [(veluDenPoly_monic S).natDegree_pow 6, veluDenPoly_natDegree]
    exact hdeg_lt
  · intro r hr
    rw [eval_pow] at hr
    have hDr : (veluDenPoly S).eval r = 0 := eq_zero_of_pow_eq_zero hr
    by_contra hrS
    exact veluDenPoly_eval_ne_zero hrS hDr

/-- **Vélu Point Curve Equation**:
Over any algebraically closed field `K` of characteristic `0`, for any odd-order finite subgroup
`G` of `shortWeierstrassCurve A B` and any point `(x, y)` on the curve with
`x ∉ veluXCoordSet G`, `(veluX S A B x, veluY S A B x y)` lies on
`y² = x³ + veluA S A · x + veluB S A B`. -/
theorem velu_point_curve_equation_of_isAlgClosed [IsAlgClosed K] {A B : K}
    {G : Finset (shortWeierstrassCurve A B).toAffine.Point}
    (hG : IsOddOrderFiniteSubgroup G)
    {x y : K} (hP : (shortWeierstrassCurve A B).toAffine.Nonsingular x y)
    (hx : x ∉ veluXCoordSet G) :
    let S := veluXCoordSet G
    (veluY S A B x y) ^ 2 =
      (veluX S A B x) ^ 3 + veluA S A * veluX S A B x + veluB S A B := by
  dsimp only
  set S := veluXCoordSet G
  have hP0 := congrArg (fun p : K[X] ↦ p.eval x) (veluResidualPoly_eq_zero_of_isAlgClosed hG)
  rw [eval_zero] at hP0
  unfold veluResidualPoly at hP0
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hP0
  rw [veluNumPoly_eval A B hx, veluSlopePoly_eval A B hx, ← shortCurve_eq_of_affine hP.1] at hP0
  have hD6 : (veluDenPoly S).eval x ^ 6 ≠ 0 := pow_ne_zero 6 (veluDenPoly_eval_ne_zero hx)
  have hfac : (veluDenPoly S).eval x ^ 6 *
      ((veluY S A B x y) ^ 2 -
        ((veluX S A B x) ^ 3 + veluA S A * veluX S A B x + veluB S A B)) = 0 := by
    unfold veluY
    linear_combination hP0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hD6)

end OddOrderSubgroupVelu

end ElementaryVeluIsogeny

end TruthMines.Core.NumberTheory.EllipticArithmetic
