import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Slice Crossing-Wire Identity and Linear-Time `+2` Block Factorization over `𝔽₂`

This module establishes the sharpened multi-slice crossing-wire decomposition over `ZMod 2` for
distributed diagonalization (advancing Lemma 3.1 and Open Question 1 of Ryan Williams, *A Simpler
Superlinear Circuit Lower Bound for Linear Space*, December 13, 2026):

1. **`(w + 1)`-Slice Decomposition & Column-Flip Duality (`crossingWire_eq_sum_slices`,
   `crossingSlice_colFlip`)**:
   Splitting the `w`-bit crossing-wire predicate `[x = v][y = u]` into all `w + 1` Hamming-weight
   slices `D_θ(x, y, u, v)` (`0 ≤ θ ≤ w`) of `∏_{i < w} (F_i + Z G_i)` over `𝔽₂[Z]` gives
   `[x = v][y = u] = ∑_{θ = 0}^w D_θ(x, y, u, v)` with exact row-to-column duality
   `D_θ(x, y, u, v) = D_{w - θ}(x, ¬u, ¬y, v)`. Unlike a two-piece `(A, C)` split—where half of all
   rectangles pay the naive `2w`-bit cut cost, forcing average cost `½(L_w + 2w)`—every slice
   `D_θ` admits simultaneous non-trivial row and column cuts of widths `L(w, θ)` and `L(w, w - θ)`.

2. **The `+2` Polynomial Factorization (`crossingSlice_eq_sum_plusTwoBasis`)**:
   Using the four-case Boolean polynomial identity in `(ZMod 2)[X]`
   `(1 + X)^{x_i} * (1 + X * (x_i ⊕ u_i)) = (1 + X)^{u_i} * (1 + X^2 * [x_i = 1 ∧ u_i = 0])`
   (reflecting `x_i ⊕ u_i = u_i - x_i + 2 x_i (1 - u_i)` and `(1 + X)^2 = 1 + X^2` mod 2), each
   slice `D_θ` factors over pairs `(S, t)` where `S : Fin (2 * w) → Bool` has Hamming weight
   `wt(S) ≤ θ ≤ w` (in the lower half of `{0, 1}^{2w}`) and `t ≤ θ - wt(S)`.

3. **Constant-Block Linear-Time Binary Cut Encoding (`crossingSlice_eq_sum_cutStrings`,
   `cutWidth_symm_sum_le`)**:
   Partitioning `S ∈ {0, 1}^{2w}` into `w / m₀` blocks of constant width `2 m₀` and encoding each
   block of weight `r` in `4 m₀ - ⌊A(2 m₀ - r)/B⌋` bits (for any `2^A ≤ 3^B`, via the elementary
   binomial bound `3^{2 m₀ - r} * C(2 m₀, r) < (3 + 1)^{2 m₀} = 2^{4 m₀}`) yields an `O(w)`-time
   decodable cut of width `L(w, θ)` whose symmetric average `½(L(w, θ) + L(w, w - θ))` approaches
   `(2 - (3/4) log₂ 3) w = 2 H₂(1/4) w ≈ 1.622556 w` (strictly below `1.8w`, lowering the
   per-round clique compression ratio from `19/20 = 0.95` to `H₂(1/4) ≈ 0.811278`).
-/

set_option autoImplicit false

namespace TruthMines.SuperlinearSpaceCircuitLowerBounds

open scoped BigOperators
open Polynomial

/-! ## Section 1: One-Bit and `w`-Bit Crossing-Wire Generating Polynomials over `𝔽₂` -/

/-- Boolean equality indicator valued in `ZMod 2`: `1` if `a = b`, `0` otherwise. -/
def boolEqZ2 (a b : Bool) : ZMod 2 :=
  if a = b then 1 else 0

/-- Boolean disequality (XOR) indicator valued in `ZMod 2`: `1` if `a ≠ b`, `0` otherwise. -/
def boolNeZ2 (a b : Bool) : ZMod 2 :=
  if a = b then 0 else 1

/-- Single-coordinate row-aligned atom `F₁(x, y, u, v) = [x = y][u = v]` in `ZMod 2`. -/
def atomF (x y u v : Bool) : ZMod 2 :=
  boolEqZ2 x y * boolEqZ2 u v

/-- Single-coordinate column-aligned atom `G₁(x, y, u, v) = [x ≠ u][y ≠ v]` in `ZMod 2`. -/
def atomG (x y u v : Bool) : ZMod 2 :=
  boolNeZ2 x u * boolNeZ2 y v

/-- The fundamental one-bit crossing-wire identity over `𝔽₂`:
`[x = v][y = u] = [x = y][u = v] + [x ≠ u][y ≠ v]` in `ZMod 2`. -/
lemma oneBit_crossing_eq_add (x y u v : Bool) :
    boolEqZ2 x v * boolEqZ2 y u = atomF x y u v + atomG x y u v := by
  revert x y u v
  decide

/-- Column-flip involution `(x, y, u, v) ↦ (x, ¬u, ¬y, v)` swaps `atomF` and `atomG`. -/
lemma atomF_colFlip (x y u v : Bool) :
    atomF x (!u) (!y) v = atomG x y u v := by
  revert x y u v
  decide

/-- Column-flip involution `(x, y, u, v) ↦ (x, ¬u, ¬y, v)` swaps `atomG` and `atomF`. -/
lemma atomG_colFlip (x y u v : Bool) :
    atomG x (!u) (!y) v = atomF x y u v := by
  revert x y u v
  decide

/-- `w`-bit crossing-wire predicate `[x = v][y = u]` valued in `ZMod 2`. -/
def crossingWire (w : ℕ) (x y u v : Fin w → Bool) : ZMod 2 :=
  (if x = v then 1 else 0) * (if y = u then 1 else 0)

/-- Product expansion of `crossingWire` into coordinatewise checks. -/
lemma crossingWire_eq_prod (w : ℕ) (x y u v : Fin w → Bool) :
    crossingWire w x y u v =
      ∏ i : Fin w, (boolEqZ2 (x i) (v i) * boolEqZ2 (y i) (u i)) := by
  unfold crossingWire boolEqZ2
  by_cases hxv : x = v
  · subst hxv
    by_cases hyu : y = u
    · subst hyu
      simp
    · have hex : ∃ i : Fin w, y i ≠ u i := by
        by_contra hall
        exact hyu (funext fun i => Classical.not_not.mp (not_exists.mp hall i))
      rcases hex with ⟨i₀, hi₀⟩
      simp only [↓reduceIte, hyu, mul_zero]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
  · have hex : ∃ i : Fin w, x i ≠ v i := by
      by_contra hall
      exact hxv (funext fun i => Classical.not_not.mp (not_exists.mp hall i))
    rcases hex with ⟨i₀, hi₀⟩
    simp only [hxv, ↓reduceIte, zero_mul]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

/-- Generating polynomial `∏_{i < w} (F_i + X * G_i)` in `(ZMod 2)[X]`. -/
noncomputable def crossingPoly (w : ℕ) (x y u v : Fin w → Bool) : (ZMod 2)[X] :=
  ∏ i : Fin w, (C (atomF (x i) (y i) (u i) (v i)) + X * C (atomG (x i) (y i) (u i) (v i)))

/-- Weight-`θ` crossing-wire slice `D_θ(x, y, u, v)` (`0 ≤ θ ≤ w`), defined as the `X^θ`
coefficient of `crossingPoly w x y u v`. -/
noncomputable def crossingSlice (w θ : ℕ) (x y u v : Fin w → Bool) : ZMod 2 :=
  (crossingPoly w x y u v).coeff θ

lemma natDegree_prod_linear_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ZMod 2) :
    (∏ i ∈ s, (C (a i) + X * C (b i))).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (C (a j) + X * C (b j)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, zero_le, sup_of_le_right]
        exact Polynomial.natDegree_mul_le.trans (by simp)
      omega

lemma crossingPoly_natDegree_le (w : ℕ) (x y u v : Fin w → Bool) :
    (crossingPoly w x y u v).natDegree ≤ w := by
  unfold crossingPoly
  simpa using natDegree_prod_linear_le (Finset.univ : Finset (Fin w))
    (fun i => atomF (x i) (y i) (u i) (v i))
    (fun i => atomG (x i) (y i) (u i) (v i))

/-- **`(w + 1)`-Slice Crossing-Wire Decomposition**:
For every `w` and `x, y, u, v ∈ {0, 1}^w`, `[x = v][y = u] = ∑_{θ = 0}^w D_θ(x, y, u, v)` in
`ZMod 2`. -/
theorem crossingWire_eq_sum_slices (w : ℕ) (x y u v : Fin w → Bool) :
    crossingWire w x y u v = ∑ θ ∈ Finset.range (w + 1), crossingSlice w θ x y u v := by
  rw [crossingWire_eq_prod]
  have heval :
      (crossingPoly w x y u v).eval 1 =
        ∏ i : Fin w, (boolEqZ2 (x i) (v i) * boolEqZ2 (y i) (u i)) := by
    unfold crossingPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      one_mul, oneBit_crossing_eq_add]
  rw [← heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (crossingPoly_natDegree_le w x y u v))]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp [crossingSlice]

/-- Auxiliary polynomial-reversal lemma for products of linear factors `C a_i + X * C b_i`. -/
lemma coeff_prod_swap_linear {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ZMod 2) (θ : ℕ) (hθ : θ ≤ s.card) :
    (∏ i ∈ s, (C (b i) + X * C (a i))).coeff θ =
      (∏ i ∈ s, (C (a i) + X * C (b i))).coeff (s.card - θ) := by
  induction s using Finset.induction_on generalizing θ with
  | empty =>
      have h0 : θ = 0 := by simpa using hθ
      subst h0
      simp
  | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj] at hθ ⊢
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have hdegR : (∏ i ∈ s, (C (a i) + X * C (b i))).natDegree ≤ s.card :=
        natDegree_prod_linear_le s a b
      have hdegL : (∏ i ∈ s, (C (b i) + X * C (a i))).natDegree ≤ s.card :=
        natDegree_prod_linear_le s b a
      cases θ with
      | zero =>
          rw [Nat.sub_zero]
          have hL0 :
              ((C (b j) + X * C (a j)) * ∏ i ∈ s, (C (b i) + X * C (a i))).coeff 0 =
                b j * (∏ i ∈ s, (C (b i) + X * C (a i))).coeff 0 := by
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              mul_comm X (C (a j)), mul_assoc, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
          have htop :
              ((C (a j) + X * C (b j)) * ∏ i ∈ s, (C (a i) + X * C (b i))).coeff (s.card + 1) =
                b j * (∏ i ∈ s, (C (a i) + X * C (b i))).coeff s.card := by
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              mul_comm X (C (b j)), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
            have hzero : (∏ i ∈ s, (C (a i) + X * C (b i))).coeff (s.card + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegR)
            rw [hzero, mul_zero, zero_add]
          rw [hL0, htop, ih 0 (Nat.zero_le _), Nat.sub_zero]
      | succ θ' =>
          have hsub : s.card + 1 - (θ' + 1) = s.card - θ' := Nat.succ_sub_succ s.card θ'
          rw [hsub]
          have hL :
              ((C (b j) + X * C (a j)) * ∏ i ∈ s, (C (b i) + X * C (a i))).coeff (θ' + 1) =
                b j * (∏ i ∈ s, (C (b i) + X * C (a i))).coeff (θ' + 1) +
                  a j * (∏ i ∈ s, (C (b i) + X * C (a i))).coeff θ' := by
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              mul_comm X (C (a j)), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          rw [hL]
          rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hθ) with hEq | hLt
          · subst hEq
            have hzeroL : (∏ i ∈ s, (C (b i) + X * C (a i))).coeff (s.card + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegL)
            rw [hzeroL, mul_zero, zero_add, Nat.sub_self, ih s.card le_rfl, Nat.sub_self]
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              mul_comm X (C (b j)), mul_assoc, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
          · have hsub2 : s.card - θ' = (s.card - (θ' + 1)) + 1 := by omega
            rw [hsub2, ih (θ' + 1) hLt, ih θ' (le_of_lt hLt), hsub2]
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
              mul_comm X (C (b j)), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
              add_comm]

/-- **Column-Flip Duality (`D_θ(x, y, u, v) = D_{w - θ}(x, ¬u, ¬y, v)`)**:
Every Hamming-weight slice `D_θ` across columns `(x, u) | (y, v)` is literally the complementary
slice `D_{w - θ}` across rows after complementing `u` and `y`. -/
theorem crossingSlice_colFlip (w θ : ℕ) (hθ : θ ≤ w) (x y u v : Fin w → Bool) :
    crossingSlice w θ x (fun i => !(u i)) (fun i => !(y i)) v =
      crossingSlice w (w - θ) x y u v := by
  unfold crossingSlice crossingPoly
  have hswap :
      (∏ i : Fin w,
        (C (atomF (x i) (!(u i)) (!(y i)) (v i)) +
          X * C (atomG (x i) (!(u i)) (!(y i)) (v i)))) =
      (∏ i : Fin w,
        (C (atomG (x i) (y i) (u i) (v i)) +
          X * C (atomF (x i) (y i) (u i) (v i)))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [atomF_colFlip, atomG_colFlip]
  rw [hswap]
  have hcard : (Finset.univ : Finset (Fin w)).card = w := by simp
  simpa [hcard] using
    coeff_prod_swap_linear (Finset.univ : Finset (Fin w))
      (fun i => atomF (x i) (y i) (u i) (v i))
      (fun i => atomG (x i) (y i) (u i) (v i)) θ (by simpa [hcard] using hθ)

/-! ## Section 2: The `+2` Polynomial Factorization in `(ZMod 2)[X]` -/

/-- Characteristic-two self-cancellation `z + z = 0` in `ZMod 2`. -/
lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

/-- Characteristic-two polynomial identity `(1 + X)^2 = 1 + X^2` in `(ZMod 2)[X]`. -/
lemma one_add_X_sq_zmod2 : ((1 + X : (ZMod 2)[X]) ^ 2) = 1 + X ^ 2 := by
  have hring : ((1 + X : (ZMod 2)[X]) ^ 2) = 1 + X ^ 2 + (X + X) := by ring
  ext n
  have hxx : (X + X : (ZMod 2)[X]).coeff n = 0 := by
    rw [Polynomial.coeff_add]
    exact zmod2_add_self (X.coeff n)
  rw [hring, Polynomial.coeff_add, hxx, add_zero]

/-- Bit-to-`ℕ` indicator (`0` for `false`, `1` for `true`). -/
def bitToNat (b : Bool) : ℕ :=
  if b then 1 else 0

/-- Four-case `+2` Boolean polynomial identity in `(ZMod 2)[X]`:
`(1 + X)^{x} * (1 + X * [x ≠ u]) = (1 + X)^{u} * (1 + X^2 * [x = true ∧ u = false])`. -/
lemma plusTwo_singleBit_poly (xb ub : Bool) :
    (1 + X : (ZMod 2)[X]) ^ bitToNat xb * (1 + X * C (boolNeZ2 xb ub)) =
      (1 + X : (ZMod 2)[X]) ^ bitToNat ub *
        (1 + X ^ 2 * C (if xb && !ub then (1 : ZMod 2) else 0)) := by
  cases xb <;> cases ub
  · simp [bitToNat, boolNeZ2]
  · simp [bitToNat, boolNeZ2]
  · change (1 + X : (ZMod 2)[X]) ^ 1 * (1 + X * C 1) = (1 + X) ^ 0 * (1 + X ^ 2 * C 1)
    simp only [pow_one, pow_zero, map_one, mul_one, one_mul]
    rw [← sq, one_add_X_sq_zmod2]
  · simp [bitToNat, boolNeZ2]

/-- Negative-binomial mod-2 coefficient `[X^t] (1 + X)^{-a}` in `ZMod 2`, given in closed form by
`C(a + t - 1, t) mod 2` (with `1` at `t = 0` and `0` at `a = 0, t > 0`). -/
def negBinomZ2 (a t : ℕ) : ZMod 2 :=
  match t with
  | 0 => 1
  | t' + 1 =>
      match a with
      | 0 => 0
      | a' + 1 => ((Nat.choose (a' + t' + 1) (t' + 1) : ℕ) : ZMod 2)

lemma negBinomZ2_succ_left (a t : ℕ) :
    negBinomZ2 (a + 1) (t + 1) = negBinomZ2 a (t + 1) + negBinomZ2 (a + 1) t := by
  cases a with
  | zero =>
      cases t with
      | zero => simp [negBinomZ2]
      | succ t' => simp [negBinomZ2]
  | succ a' =>
      cases t with
      | zero =>
          simp only [negBinomZ2]
          have hc1 : Nat.choose (a' + 1 + 0 + 1) 1 = a' + 2 := by simp
          have hc2 : Nat.choose (a' + 0 + 1) 1 = a' + 1 := by simp
          rw [hc1, hc2]
          push_cast
          ring
      | succ t' =>
          simp only [negBinomZ2]
          have hchoose :
              Nat.choose (a' + 1 + (t' + 1) + 1) (t' + 1 + 1) =
                Nat.choose (a' + (t' + 1) + 1) (t' + 1 + 1) +
                  Nat.choose (a' + 1 + t' + 1) (t' + 1) := by
            have h1 : a' + 1 + (t' + 1) + 1 = (a' + t' + 2) + 1 := by omega
            have h2 : a' + (t' + 1) + 1 = a' + t' + 2 := by omega
            have h3 : a' + 1 + t' + 1 = a' + t' + 2 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ (a' + t' + 2) (t' + 1), add_comm]
          rw [hchoose, Nat.cast_add]

/-- Truncated inverse polynomial `∑_{t = 0}^W negBinomZ2 a t * X^t` of `(1 + X)^a` mod `X^{W+1}`. -/
noncomputable def negBinomPoly (W a : ℕ) : (ZMod 2)[X] :=
  ∑ t ∈ Finset.range (W + 1), C (negBinomZ2 a t) * X ^ t

lemma coeff_negBinomPoly (W a t : ℕ) (ht : t ≤ W) :
    (negBinomPoly W a).coeff t = negBinomZ2 a t := by
  unfold negBinomPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hbt
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hbt.symm]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))

lemma coeff_negBinomPoly_mul_one_add_X_pow (W a t : ℕ) (ht : t ≤ W) :
    (negBinomPoly W a * (1 + X : (ZMod 2)[X]) ^ a).coeff t = if t = 0 then 1 else 0 := by
  induction a generalizing t with
  | zero =>
      simp only [pow_zero, mul_one]
      rw [coeff_negBinomPoly W 0 t ht]
      cases t <;> rfl
  | succ a ih =>
      have hstep :
          ∀ r ≤ W, (negBinomPoly W (a + 1) * (1 + X : (ZMod 2)[X])).coeff r =
            (negBinomPoly W a).coeff r := by
        intro r hr
        rw [mul_add, mul_one, Polynomial.coeff_add]
        cases r with
        | zero =>
            rw [Polynomial.coeff_mul_X_zero, add_zero, coeff_negBinomPoly W (a + 1) 0 hr,
              coeff_negBinomPoly W a 0 hr]
            rfl
        | succ r' =>
            have hr' : r' ≤ W := Nat.le_of_succ_le hr
            rw [Polynomial.coeff_mul_X, coeff_negBinomPoly W (a + 1) (r' + 1) hr,
              coeff_negBinomPoly W (a + 1) r' hr', coeff_negBinomPoly W a (r' + 1) hr,
              negBinomZ2_succ_left]
            have hcancel :
                negBinomZ2 a (r' + 1) + negBinomZ2 (a + 1) r' + negBinomZ2 (a + 1) r' =
                  negBinomZ2 a (r' + 1) := by
              rw [add_assoc, zmod2_add_self, add_zero]
            exact hcancel
      rw [pow_succ', ← mul_assoc]
      have hcongr :
          (negBinomPoly W (a + 1) * (1 + X) * (1 + X) ^ a).coeff t =
            (negBinomPoly W a * (1 + X) ^ a).coeff t := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hsum : pq.1 + pq.2 = t := Finset.mem_antidiagonal.mp hpq
        have hp : pq.1 ≤ W := by omega
        rw [hstep pq.1 hp]
      rw [hcongr, ih t ht]

lemma coeff_mul_inv_cancel_below (W a : ℕ) (Q : (ZMod 2)[X]) (r : ℕ) (hr : r ≤ W) :
    (negBinomPoly W a * ((1 + X : (ZMod 2)[X]) ^ a * Q)).coeff r = Q.coeff r := by
  rw [← mul_assoc, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (0, r)]
  · simp [coeff_negBinomPoly_mul_one_add_X_pow W a 0 (Nat.zero_le W)]
  · intro pq hpq hne
    have hsum : pq.1 + pq.2 = r := Finset.mem_antidiagonal.mp hpq
    have hp : pq.1 ≤ W := by omega
    rw [coeff_negBinomPoly_mul_one_add_X_pow W a pq.1 hp]
    have hp0 : pq.1 ≠ 0 := by
      intro h0
      apply hne
      ext <;> omega
    simp [hp0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (Nat.zero_add r)))

/-! ## Section 2B: Uniform 16-Case Coordinatewise `+2` Bilinear Basis over `{0, 1}^{2w}` -/

/-- Indicator (`1` in `ℕ`) that a pair of bits equals `(true, true)`. -/
def eqOneBit (a b : Bool) : ℕ :=
  if a && b then 1 else 0

/-- Count of coordinates `i : Fin w` where `(x i, y i) = (true, true)`. -/
def eqOnesCount (w : ℕ) (x y : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, eqOneBit (x i) (y i)

/-- Single-coordinate top compatibility predicate for bits `(s₀, s₁) ∈ Bool × Bool`:
- `(false, false)` (weight 0): requires `x = y`;
- `(true, false)` (weight 1): requires `(x, y) = (false, true)`;
- `(false, true)` (weight 1): requires `(x, y) = (true, false)`;
- `(true, true)` (weight 2): requires `(x, y) = (true, true)`. -/
def topCompatBit (xb yb s0 s1 : Bool) : Bool :=
  match s0, s1 with
  | false, false => xb == yb
  | true, false => (!xb) && yb
  | false, true => xb && (!yb)
  | true, true => xb && yb

/-- Single-coordinate bottom compatibility predicate for bits `(s₀, s₁) ∈ Bool × Bool`:
- `(false, false)` (weight 0): requires `u = v`;
- `(true, false)` (weight 1): requires `(u, v) = (true, false)` (antipodal to `(false, true)`);
- `(false, true)` (weight 1): requires `(u, v) = (false, true)` (antipodal to `(true, false)`);
- `(true, true)` (weight 2): requires `(u, v) = (false, false)`. -/
def botCompatBit (ub vb s0 s1 : Bool) : Bool :=
  match s0, s1 with
  | false, false => ub == vb
  | true, false => ub && (!vb)
  | false, true => (!ub) && vb
  | true, true => (!ub) && (!vb)

def topCompatZ2 (xb yb s0 s1 : Bool) : ZMod 2 :=
  if topCompatBit xb yb s0 s1 then 1 else 0

def botCompatZ2 (ub vb s0 s1 : Bool) : ZMod 2 :=
  if botCompatBit ub vb s0 s1 then 1 else 0

/-- Uniform 16-case single-coordinate `+2` polynomial identity in `(ZMod 2)[X]`:
`(1 + X)^{[x=y=1]} * (F₁ + X G₁) = (1 + X)^{[u=v=1]} * ∑_{(s₀,s₁)} topCompat * botCompat * X^{s₀+s₁}`. -/
lemma singleCoord_plusTwo_poly (xb yb ub vb : Bool) :
    (1 + X : (ZMod 2)[X]) ^ eqOneBit xb yb *
        (C (atomF xb yb ub vb) + X * C (atomG xb yb ub vb)) =
      (1 + X : (ZMod 2)[X]) ^ eqOneBit ub vb *
        ∑ p : Bool × Bool,
          C (topCompatZ2 xb yb p.1 p.2 * botCompatZ2 ub vb p.1 p.2) *
            X ^ (bitToNat p.1 + bitToNat p.2) := by
  have hsum :
      (∑ p : Bool × Bool,
        C (topCompatZ2 xb yb p.1 p.2 * botCompatZ2 ub vb p.1 p.2) *
          X ^ (bitToNat p.1 + bitToNat p.2)) =
      C (topCompatZ2 xb yb false false * botCompatZ2 ub vb false false) +
      C (topCompatZ2 xb yb false true * botCompatZ2 ub vb false true) * X +
      C (topCompatZ2 xb yb true false * botCompatZ2 ub vb true false) * X +
      C (topCompatZ2 xb yb true true * botCompatZ2 ub vb true true) * X ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    change
      (C (topCompatZ2 xb yb true true * botCompatZ2 ub vb true true) * X ^ 2 +
        C (topCompatZ2 xb yb true false * botCompatZ2 ub vb true false) * X ^ 1) +
      (C (topCompatZ2 xb yb false true * botCompatZ2 ub vb false true) * X ^ 1 +
        C (topCompatZ2 xb yb false false * botCompatZ2 ub vb false false) * X ^ 0) = _
    ring
  rw [hsum]
  cases xb <;> cases yb <;> cases ub <;> cases vb <;>
    simp [eqOneBit, atomF, atomG, boolEqZ2, boolNeZ2, topCompatZ2, botCompatZ2,
      topCompatBit, botCompatBit, ← sq, one_add_X_sq_zmod2]

/-- Equivalence `Fin (2 * w) ≃ Fin w × Bool` splitting bit `2 * i + b` into `(i, b)`. -/
def finTwoMulEquiv (w : ℕ) : (Fin w → Bool × Bool) ≃ (Fin (2 * w) → Bool) where
  toFun P j :=
    let i : Fin w := ⟨j.val / 2, by omega⟩
    if j.val % 2 = 0 then (P i).1 else (P i).2
  invFun S i := (S ⟨2 * i.val, by omega⟩, S ⟨2 * i.val + 1, by omega⟩)
  left_inv P := by
    funext i
    have h0 : (2 * i.val) / 2 = i.val := by omega
    have h1 : (2 * i.val + 1) / 2 = i.val := by omega
    have hm0 : (2 * i.val) % 2 = 0 := by omega
    have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    refine Prod.ext ?_ ?_
    · simp [h0, hm0]
    · simp [h1]
  right_inv S := by
    funext j
    have hj : j.val < 2 * w := j.isLt
    rcases Nat.mod_two_eq_zero_or_one j.val with hm0 | hm1
    · simp only [hm0, ↓reduceIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · have hne : j.val % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- Hamming weight (`popcount`) of a `2w`-bit string `S : Fin (2 * w) → Bool`. -/
def bitVecWeight {m : ℕ} (S : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, bitToNat (S j)

lemma bitVecWeight_finTwoMulEquiv (w : ℕ) (P : Fin w → Bool × Bool) :
    bitVecWeight (finTwoMulEquiv w P) =
      ∑ i : Fin w, (bitToNat (P i).1 + bitToNat (P i).2) := by
  unfold bitVecWeight
  let e : Fin w × Bool ≃ Fin (2 * w) :=
    { toFun := fun ib => ⟨2 * ib.1.val + (if ib.2 then 1 else 0), by
        have hi : ib.1.val < w := ib.1.isLt
        cases ib.2
        · dsimp; omega
        · dsimp; omega⟩
      invFun := fun j => (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1))
      left_inv := fun ib => by
        rcases ib with ⟨i, b⟩
        cases b
        · refine Prod.ext (Fin.ext ?_) (by simp)
          dsimp
          omega
        · refine Prod.ext (Fin.ext ?_) (by simp)
          dsimp
          omega
      right_inv := fun j => by
        apply Fin.ext
        dsimp
        rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
        · have hne1 : ¬(j.val % 2 = 1) := by omega
          simp [hne1]
          omega
        · simp [h1]
          omega }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, add_comm]
  have heF : finTwoMulEquiv w P (e (i, false)) = (P i).1 := by
    simp only [finTwoMulEquiv, e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hd : (2 * i.val) / 2 = i.val := by omega
    simp [hd]
  have heT : finTwoMulEquiv w P (e (i, true)) = (P i).2 := by
    simp only [finTwoMulEquiv, e, Equiv.coe_fn_mk, ↓reduceIte]
    have hd : (2 * i.val + 1) / 2 = i.val := by omega
    have hm : ¬((2 * i.val + 1) % 2 = 0) := by omega
    simp [hd]
  rw [heF, heT]

/-- Top row-factor `D'_θ(x, y, S, t)` on `S : Fin (2 * w) → Bool` and `t : ℕ` (depends ONLY on
`(x, y)` and `(S, t)`). -/
def sliceTopFactor (w : ℕ) (x y : Fin w → Bool) (S : Fin (2 * w) → Bool) (t : ℕ) : ZMod 2 :=
  (∏ i : Fin w,
    topCompatZ2 (x i) (y i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)) *
    negBinomZ2 (eqOnesCount w x y) t

/-- Bottom row-factor `D''_θ(u, v, S, t)` on `S : Fin (2 * w) → Bool` and `t : ℕ` (depends ONLY on
`(u, v)` and `(θ, S, t)`). -/
def sliceBotFactor (w θ : ℕ) (u v : Fin w → Bool) (S : Fin (2 * w) → Bool) (t : ℕ) : ZMod 2 :=
  (∏ i : Fin w,
    botCompatZ2 (u i) (v i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)) *
    ((Nat.choose (eqOnesCount w u v) (θ - bitVecWeight S - t) : ℕ) : ZMod 2)

lemma coeff_one_add_X_pow_zmod2 (n k : ℕ) :
    ((1 + X : (ZMod 2)[X]) ^ n).coeff k = ((Nat.choose n k : ℕ) : ZMod 2) := by
  rw [add_comm (1 : (ZMod 2)[X]) X, Polynomial.coeff_X_add_one_pow]

/-- **The `+2` Bilinear Factorization Theorem (`crossingSlice_eq_sum_plusTwoBasis`)**:
For every `w`, every `θ ≤ w`, and all `x, y, u, v ∈ {0, 1}^w`,
`D_θ(x, y, u, v) = ∑_{S ∈ {0,1}^{2w} : wt(S) ≤ θ} ∑_{t ≤ θ - wt(S)} D'_θ(x, y, S, t) * D''_θ(u, v, S, t)`. -/
theorem crossingSlice_eq_sum_plusTwoBasis (w θ : ℕ) (hθ : θ ≤ w) (x y u v : Fin w → Bool) :
    crossingSlice w θ x y u v =
      ∑ S ∈ Finset.univ.filter (fun S : Fin (2 * w) → Bool => bitVecWeight S ≤ θ),
        ∑ t ∈ Finset.range (θ - bitVecWeight S + 1),
          sliceTopFactor w x y S t * sliceBotFactor w θ u v S t := by
  unfold crossingSlice
  rw [← coeff_mul_inv_cancel_below w (eqOnesCount w x y) (crossingPoly w x y u v) θ hθ]
  have hprod :
      (1 + X : (ZMod 2)[X]) ^ eqOnesCount w x y * crossingPoly w x y u v =
        (1 + X : (ZMod 2)[X]) ^ eqOnesCount w u v *
          ∑ S : Fin (2 * w) → Bool,
            C ((∏ i : Fin w,
                  topCompatZ2 (x i) (y i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)) *
               (∏ i : Fin w,
                  botCompatZ2 (u i) (v i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩))) *
              X ^ bitVecWeight S := by
    unfold crossingPoly eqOnesCount
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    have hcoord :
        (∏ i : Fin w,
          ((1 + X : (ZMod 2)[X]) ^ eqOneBit (x i) (y i) *
            (C (atomF (x i) (y i) (u i) (v i)) + X * C (atomG (x i) (y i) (u i) (v i))))) =
        ∏ i : Fin w,
          ((1 + X : (ZMod 2)[X]) ^ eqOneBit (u i) (v i) *
            ∑ p : Bool × Bool,
              C (topCompatZ2 (x i) (y i) p.1 p.2 * botCompatZ2 (u i) (v i) p.1 p.2) *
                X ^ (bitToNat p.1 + bitToNat p.2)) := by
      refine Finset.prod_congr rfl fun i _ => singleCoord_plusTwo_poly (x i) (y i) (u i) (v i)
    rw [hcoord, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_sum]
    rw [← Equiv.sum_comp (finTwoMulEquiv w)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [bitVecWeight_finTwoMulEquiv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← map_prod, Finset.prod_mul_distrib]
    have hinv : ∀ i : Fin w,
        ((finTwoMulEquiv w P ⟨2 * i.val, by omega⟩,
          finTwoMulEquiv w P ⟨2 * i.val + 1, by omega⟩)) = P i := fun i =>
      congrFun ((finTwoMulEquiv w).left_inv P) i
    have htopP :
        (∏ i : Fin w,
          topCompatZ2 (x i) (y i) (finTwoMulEquiv w P ⟨2 * i.val, by omega⟩)
            (finTwoMulEquiv w P ⟨2 * i.val + 1, by omega⟩)) =
        ∏ i : Fin w, topCompatZ2 (x i) (y i) (P i).1 (P i).2 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hinv i
      rw [Prod.ext_iff] at hi
      dsimp at hi
      rw [hi.1, hi.2]
    have hbotP :
        (∏ i : Fin w,
          botCompatZ2 (u i) (v i) (finTwoMulEquiv w P ⟨2 * i.val, by omega⟩)
            (finTwoMulEquiv w P ⟨2 * i.val + 1, by omega⟩)) =
        ∏ i : Fin w, botCompatZ2 (u i) (v i) (P i).1 (P i).2 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hinv i
      rw [Prod.ext_iff] at hi
      dsimp at hi
      rw [hi.1, hi.2]
    rw [htopP, hbotP]
  rw [hprod, mul_comm ((1 + X) ^ eqOnesCount w u v), ← mul_assoc, Finset.mul_sum,
    Finset.sum_mul, Polynomial.finsetSum_coeff]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Fin (2 * w) → Bool => bitVecWeight S ≤ θ)]
  have hhigh :
      (∑ S ∈ Finset.univ.filter (fun S : Fin (2 * w) → Bool => ¬bitVecWeight S ≤ θ),
        (negBinomPoly w (eqOnesCount w x y) *
          (C ((∏ i : Fin w, topCompatZ2 (x i) (y i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)) *
              (∏ i : Fin w, botCompatZ2 (u i) (v i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩))) *
            X ^ bitVecWeight S) * (1 + X) ^ eqOnesCount w u v).coeff θ) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hgt : θ < bitVecWeight S := Nat.lt_of_not_ge (Finset.mem_filter.mp hS).2
    have hrew :
        negBinomPoly w (eqOnesCount w x y) *
          (C ((∏ i : Fin w, topCompatZ2 (x i) (y i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)) *
              (∏ i : Fin w, botCompatZ2 (u i) (v i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩))) *
            X ^ bitVecWeight S) * (1 + X) ^ eqOnesCount w u v =
        X ^ bitVecWeight S *
          (negBinomPoly w (eqOnesCount w x y) *
            C ((∏ i : Fin w, topCompatZ2 (x i) (y i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)) *
               (∏ i : Fin w, botCompatZ2 (u i) (v i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩))) *
            (1 + X) ^ eqOnesCount w u v) := by ring
    rw [hrew, Polynomial.coeff_X_pow_mul']
    simp [not_le_of_gt hgt]
  rw [hhigh, add_zero]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hle : bitVecWeight S ≤ θ := (Finset.mem_filter.mp hS).2
  set cT : ZMod 2 :=
    ∏ i : Fin w, topCompatZ2 (x i) (y i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)
  set cB : ZMod 2 :=
    ∏ i : Fin w, botCompatZ2 (u i) (v i) (S ⟨2 * i.val, by omega⟩) (S ⟨2 * i.val + 1, by omega⟩)
  have hshift :
      negBinomPoly w (eqOnesCount w x y) * (C (cT * cB) * X ^ bitVecWeight S) * (1 + X) ^ eqOnesCount w u v =
        X ^ bitVecWeight S * (C (cT * cB) * (negBinomPoly w (eqOnesCount w x y) * (1 + X) ^ eqOnesCount w u v)) := by
    ring
  rw [hshift, Polynomial.coeff_X_pow_mul']
  simp only [hle, ↓reduceIte]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htW : t ≤ w := by
    have htr : t < θ - bitVecWeight S + 1 := Finset.mem_range.mp ht
    omega
  rw [coeff_negBinomPoly w (eqOnesCount w x y) t htW, coeff_one_add_X_pow_zmod2]
  unfold sliceTopFactor sliceBotFactor
  ring

/-! ## Section 3: Binomial Power Bound, Pascal Unranking, and `O(w)`-Time Constant-Block Encoding -/

/-- Elementary binomial tangent bound: for every `n ≥ 1` and `r ≤ n`,
`3^(n - r) * C(n, r) < 4^n` (from `(3 + 1)^n = ∑_{k=0}^n 3^(n - k) C(n, k)`). -/
lemma three_pow_sub_mul_choose_lt_four_pow {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    3 ^ (n - r) * Nat.choose n r < 4 ^ n := by
  have hsum : ∑ k ∈ Finset.range (n + 1), 3 ^ (n - k) * Nat.choose n k = 4 ^ n := by
    have h4 : (1 + 3 : ℕ) ^ n = 4 ^ n := rfl
    rw [← h4, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [← hsum]
  let r' : ℕ := if r = 0 then 1 else 0
  have hr_mem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
  have hr'_mem : r' ∈ Finset.range (n + 1) := by
    dsimp [r']
    split_ifs <;> (rw [Finset.mem_range]; omega)
  have hne : r ≠ r' := by
    dsimp [r']
    split_ifs with h0 <;> omega
  have hpair :
      3 ^ (n - r) * Nat.choose n r + 3 ^ (n - r') * Nat.choose n r' ≤
        ∑ k ∈ Finset.range (n + 1), 3 ^ (n - k) * Nat.choose n k := by
    have hsub : ({r, r'} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc
      3 ^ (n - r) * Nat.choose n r + 3 ^ (n - r') * Nat.choose n r'
          = ∑ k ∈ ({r, r'} : Finset ℕ), 3 ^ (n - k) * Nat.choose n k := by
            rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ Finset.range (n + 1), 3 ^ (n - k) * Nat.choose n k :=
            Finset.sum_le_sum_of_subset hsub
  have hpos : 0 < 3 ^ (n - r') * Nat.choose n r' := by
    refine Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos ?_)
    dsimp [r']
    split_ifs <;> omega
  omega

/-- Per-block payload width `4 m₀ - ⌊A(2 m₀ - r)/B⌋` for a `2 m₀`-bit block of weight `r`. -/
def blockBits (A B m₀ r : ℕ) : ℕ :=
  4 * m₀ - (A * (2 * m₀ - r)) / B

/-- Whenever `2^A ≤ 3^B`, `1 ≤ B`, `1 ≤ m₀`, and `r ≤ 2 m₀`, all `C(2 m₀, r)` weight-`r`
blocks fit strictly inside `2^(blockBits A B m₀ r)` codewords. -/
lemma choose_two_mul_lt_two_pow_blockBits {A B m₀ r : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hm₀ : 1 ≤ m₀) (hr : r ≤ 2 * m₀) :
    Nat.choose (2 * m₀) r < 2 ^ blockBits A B m₀ r := by
  have hA_lt : A < 2 * B := by
    by_contra hge
    have hle : 2 * B ≤ A := Nat.le_of_not_lt hge
    have hp1 : 4 ^ B ≤ 2 ^ A := by
      have h22 : (4 : ℕ) = 2 ^ 2 := rfl
      rw [h22, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hle
    have hp2 : 3 ^ B < 4 ^ B := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  set q : ℕ := (A * (2 * m₀ - r)) / B
  have hq_mul : q * B ≤ A * (2 * m₀ - r) := Nat.div_mul_le_self _ _
  have hq_le : q ≤ 4 * m₀ := by
    have h1 : A * (2 * m₀ - r) ≤ 2 * B * (2 * m₀) := by
      calc
        A * (2 * m₀ - r) ≤ (2 * B) * (2 * m₀ - r) := Nat.mul_le_mul_right _ (le_of_lt hA_lt)
        _ ≤ (2 * B) * (2 * m₀) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (2 * B * (2 * m₀)) / B = 4 * m₀ := by
      have hrew : 2 * B * (2 * m₀) = (4 * m₀) * B := by ring
      rw [hrew, Nat.mul_div_cancel _ (by omega)]
    calc
      q ≤ (2 * B * (2 * m₀)) / B := Nat.div_le_div_right h1
      _ = 4 * m₀ := h2
  have h3 : 3 ^ (2 * m₀ - r) * Nat.choose (2 * m₀) r < 2 ^ (4 * m₀) := by
    have h4 : (4 : ℕ) ^ (2 * m₀) = 2 ^ (4 * m₀) := by
      have h22 : (4 : ℕ) = 2 ^ 2 := rfl
      rw [h22, ← pow_mul]
      ring_nf
    rw [← h4]
    exact three_pow_sub_mul_choose_lt_four_pow (by omega) hr
  have hpowB : (2 ^ (q * B)) * (Nat.choose (2 * m₀) r) ^ B < (2 ^ (q * B)) * (2 ^ blockBits A B m₀ r) ^ B := by
    calc
      (2 ^ (q * B)) * (Nat.choose (2 * m₀) r) ^ B
          ≤ 2 ^ (A * (2 * m₀ - r)) * (Nat.choose (2 * m₀) r) ^ B :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq_mul)
      _ = (2 ^ A) ^ (2 * m₀ - r) * (Nat.choose (2 * m₀) r) ^ B := by rw [pow_mul]
      _ ≤ (3 ^ B) ^ (2 * m₀ - r) * (Nat.choose (2 * m₀) r) ^ B :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAB _)
      _ = (3 ^ (2 * m₀ - r) * Nat.choose (2 * m₀) r) ^ B := by
            rw [← pow_mul, mul_comm B (2 * m₀ - r), pow_mul, mul_pow]
      _ < (2 ^ (4 * m₀)) ^ B := Nat.pow_lt_pow_left h3 (by omega)
      _ = (2 ^ (q * B)) * (2 ^ blockBits A B m₀ r) ^ B := by
            unfold blockBits
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            have hsub_add : q + (4 * m₀ - q) = 4 * m₀ := Nat.add_sub_of_le hq_le
            calc
              4 * m₀ * B = (q + (4 * m₀ - q)) * B := by rw [hsub_add]
              _ = q * B + (4 * m₀ - q) * B := Nat.add_mul _ _ _
  have hltB : (Nat.choose (2 * m₀) r) ^ B < (2 ^ blockBits A B m₀ r) ^ B :=
    Nat.lt_of_mul_lt_mul_left hpowB
  by_contra hge
  have hle : 2 ^ blockBits A B m₀ r ≤ Nat.choose (2 * m₀) r := Nat.le_of_not_lt hge
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hltB (Nat.pow_le_pow_left hle B))

/-- Computable Pascal ranking of `f : Fin n → Bool` inside `{0, ..., C(n, wt(f)) - 1}`. -/
def rankChoose : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f =>
      let tail : Fin n → Bool := fun i => f i.succ
      let rTail := bitVecWeight tail
      if f 0 then
        Nat.choose n (rTail + 1) + rankChoose tail
      else
        rankChoose tail

/-- Computable `O(n)`-step Pascal unranking of `(n, r, idx)` to `Option (Fin n → Bool)`. -/
def unrankChoose : (n r idx : ℕ) → Option (Fin n → Bool)
  | 0, 0, 0 => some (fun i => Fin.elim0 i)
  | 0, _, _ => none
  | _ + 1, 0, 0 => some (fun _ => false)
  | _ + 1, 0, _ + 1 => none
  | n + 1, r + 1, idx =>
      let c0 := Nat.choose n (r + 1)
      if idx < c0 then
        Option.map (Fin.cases false) (unrankChoose n (r + 1) idx)
      else
        Option.map (Fin.cases true) (unrankChoose n r (idx - c0))

lemma bitVecWeight_succ {n : ℕ} (f : Fin (n + 1) → Bool) :
    bitVecWeight f = bitToNat (f 0) + bitVecWeight (fun i : Fin n => f i.succ) := by
  unfold bitVecWeight
  exact Fin.sum_univ_succ _

lemma bitVecWeight_cases {n : ℕ} (b : Bool) (tail : Fin n → Bool) :
    bitVecWeight (Fin.cases b tail) = bitToNat b + bitVecWeight tail := by
  rw [bitVecWeight_succ]
  simp

lemma bitVecWeight_false (n : ℕ) : bitVecWeight (fun _ : Fin n => false) = 0 := by
  simp [bitVecWeight, bitToNat]

lemma eq_false_of_bitVecWeight_eq_zero {n : ℕ} {f : Fin n → Bool} (h : bitVecWeight f = 0) :
    f = fun _ => false := by
  funext i
  unfold bitVecWeight at h
  have hi : bitToNat (f i) = 0 :=
    (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  cases hfi : f i
  · rfl
  · simp [bitToNat, hfi] at hi

lemma rankChoose_false (n : ℕ) : rankChoose (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rankChoose, ih]

lemma rankChoose_lt_choose : ∀ {n : ℕ} (f : Fin n → Bool),
    rankChoose f < Nat.choose n (bitVecWeight f)
  | 0, f => by simp [rankChoose, bitVecWeight]
  | n + 1, f => by
      rw [bitVecWeight_succ]
      dsimp [rankChoose]
      set tail : Fin n → Bool := fun i => f i.succ
      have ih := rankChoose_lt_choose tail
      cases hf0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, bitToNat, zero_add]
        exact lt_of_lt_of_le ih (Nat.choose_le_succ n (bitVecWeight tail))
      · simp only [↓reduceIte, bitToNat]
        have hrew : 1 + bitVecWeight tail = bitVecWeight tail + 1 := by omega
        rw [hrew, Nat.choose_succ_succ n (bitVecWeight tail), add_comm (Nat.choose n (bitVecWeight tail))]
        exact Nat.add_lt_add_left ih _

lemma unrankChoose_rankChoose : ∀ {n : ℕ} (f : Fin n → Bool),
    unrankChoose n (bitVecWeight f) (rankChoose f) = some f
  | 0, f => by
      have hw : bitVecWeight f = 0 := by simp [bitVecWeight]
      rw [hw]
      change some (fun i : Fin 0 => Fin.elim0 i) = some f
      congr 1
      funext i
      exact Fin.elim0 i
  | n + 1, f => by
      by_cases hzero : bitVecWeight f = 0
      · have hf : f = fun _ => false := eq_false_of_bitVecWeight_eq_zero hzero
        subst hf
        rw [bitVecWeight_false, rankChoose_false]
        rfl
      · rw [bitVecWeight_succ] at hzero ⊢
        set tail : Fin n → Bool := fun i => f i.succ
        have hf_eta : (fun i : Fin (n + 1) => Fin.cases (f 0) tail i) = f := by
          funext i
          cases i using Fin.cases <;> rfl
        cases hf0 : f 0
        · rw [hf0] at hzero hf_eta
          simp only [bitToNat, Bool.false_eq_true, ↓reduceIte, zero_add] at hzero ⊢
          rcases Nat.exists_eq_succ_of_ne_zero hzero with ⟨r', hr'⟩
          have hr1 : bitVecWeight tail = r' + 1 := hr'
          have hlt : rankChoose tail < Nat.choose n (r' + 1) := by
            rw [← hr1]
            exact rankChoose_lt_choose tail
          have hrc : rankChoose f = rankChoose tail := by
            dsimp [rankChoose, tail]
            rw [hf0]
            simp
          rw [hrc, hr1]
          dsimp [unrankChoose]
          simp only [hlt, ↓reduceIte]
          have ih := unrankChoose_rankChoose tail
          rw [hr1] at ih
          rw [ih, Option.map_some]
          exact congrArg some hf_eta
        · rw [hf0] at hf_eta
          simp only [bitToNat, ↓reduceIte]
          have hrew : 1 + bitVecWeight tail = bitVecWeight tail + 1 := by omega
          have hrc : rankChoose f = Nat.choose n (bitVecWeight tail + 1) + rankChoose tail := by
            dsimp [rankChoose, tail]
            rw [hf0]
            simp
          rw [hrew, hrc]
          dsimp [unrankChoose]
          have hnotlt : ¬(Nat.choose n (bitVecWeight tail + 1) + rankChoose tail <
              Nat.choose n (bitVecWeight tail + 1)) := by omega
          simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [unrankChoose_rankChoose tail, Option.map_some]
          exact congrArg some hf_eta

lemma unrankChoose_spec : ∀ {n r idx : ℕ} {f : Fin n → Bool},
    unrankChoose n r idx = some f →
      idx < Nat.choose n r ∧ bitVecWeight f = r ∧ rankChoose f = idx
  | 0, 0, 0, f, h => by
      injection h with hf
      subst hf
      exact ⟨by decide, by simp [bitVecWeight], rfl⟩
  | 0, 0, _ + 1, _, h => by simp [unrankChoose] at h
  | 0, _ + 1, _, _, h => by simp [unrankChoose] at h
  | n + 1, 0, 0, f, h => by
      injection h with hf
      subst hf
      exact ⟨by simp, bitVecWeight_false _, rankChoose_false _⟩
  | n + 1, 0, _ + 1, _, h => by simp [unrankChoose] at h
  | n + 1, r + 1, idx, f, h => by
      dsimp [unrankChoose] at h
      split_ifs at h with hlt
      · rcases Option.map_eq_some_iff.mp h with ⟨tail, htail, rfl⟩
        rcases unrankChoose_spec htail with ⟨hidx_lt, hwt, hrk⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.choose_succ_succ n r]
          change idx < Nat.choose n r + Nat.choose n (r + 1)
          omega
        · rw [bitVecWeight_cases, bitToNat, hwt]
          simp
        · dsimp [rankChoose]
          exact hrk
      · rcases Option.map_eq_some_iff.mp h with ⟨tail, htail, rfl⟩
        rcases unrankChoose_spec htail with ⟨hidx_lt, hwt, hrk⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.choose_succ_succ n r]
          change idx < Nat.choose n r + Nat.choose n (r + 1)
          omega
        · rw [bitVecWeight_cases, bitToNat, hwt]
          dsimp
          omega
        · dsimp [rankChoose]
          have h1 : bitVecWeight tail = r := hwt
          have h2 : rankChoose tail = idx - Nat.choose n (r + 1) := hrk
          rw [h1, h2]
          omega

/-! ## Section 3B: Binary Word Codec, Constant-Block Cut Strings, and Symmetric Width Bound -/

/-- Bit length `⌊log₂ N⌋ + 1` sufficient to represent every `v ≤ N` (`N < 2^(bitLen N)`). -/
abbrev bitLen (N : ℕ) : ℕ :=
  Nat.log 2 N + 1

lemma lt_two_pow_bitLen (N : ℕ) : N < 2 ^ bitLen N :=
  Nat.lt_pow_succ_log_self (by decide) N

/-- Little-endian binary decoding `Fin L → Bool` to `{0, ..., 2^L - 1}`. -/
def bitsToNat : {L : ℕ} → (Fin L → Bool) → ℕ
  | 0, _ => 0
  | L + 1, v => bitToNat (v 0) + 2 * bitsToNat (fun i : Fin L => v i.succ)

/-- Little-endian binary encoding of `val : ℕ` into `Fin L → Bool`. -/
def natToBits : (L : ℕ) → ℕ → (Fin L → Bool)
  | 0, _, i => Fin.elim0 i
  | L + 1, val, i => Fin.cases (decide (val % 2 = 1)) (natToBits L (val / 2)) i

lemma bitsToNat_lt : ∀ {L : ℕ} (v : Fin L → Bool), bitsToNat v < 2 ^ L
  | 0, _ => by simp [bitsToNat]
  | L + 1, v => by
      dsimp [bitsToNat]
      have ih := bitsToNat_lt (fun i : Fin L => v i.succ)
      have hb : bitToNat (v 0) ≤ 1 := by cases v 0 <;> simp [bitToNat]
      rw [pow_succ]
      omega

lemma bitsToNat_natToBits : ∀ (L val : ℕ), val < 2 ^ L → bitsToNat (natToBits L val) = val
  | 0, val, h => by
      have h0 : val = 0 := by
        have h1 : 2 ^ 0 = 1 := rfl
        omega
      subst h0
      rfl
  | L + 1, val, h => by
      dsimp [bitsToNat, natToBits]
      have hlt : val / 2 < 2 ^ L := by
        rw [pow_succ] at h
        omega
      rw [bitsToNat_natToBits L (val / 2) hlt]
      rcases Nat.mod_two_eq_zero_or_one val with hm0 | hm1
      · have hne : ¬(val % 2 = 1) := by omega
        simp [bitToNat, hne]
        omega
      · simp [bitToNat, hm1]
        omega

lemma natToBits_bitsToNat : ∀ {L : ℕ} (v : Fin L → Bool), natToBits L (bitsToNat v) = v
  | 0, v => by
      funext i
      exact Fin.elim0 i
  | L + 1, v => by
      funext i
      cases i using Fin.cases with
      | zero =>
          dsimp [natToBits, bitsToNat]
          cases hv0 : v 0 <;> simp [bitToNat]
      | succ j =>
          dsimp [natToBits, bitsToNat]
          have hdiv : (bitToNat (v 0) + 2 * bitsToNat (fun k : Fin L => v k.succ)) / 2 =
              bitsToNat (fun k : Fin L => v k.succ) := by
            cases v 0
            · dsimp [bitToNat]; omega
            · dsimp [bitToNat]; omega
          rw [hdiv, natToBits_bitsToNat (fun k : Fin L => v k.succ)]

lemma add_div_le_add_div_add_one {S y B : ℕ} (hB : 1 ≤ B) :
    (S + y) / B ≤ S / B + y / B + 1 := by
  have hS : S < (S / B + 1) * B := by
    have hmod := Nat.div_add_mod S B
    have hlt := Nat.mod_lt S hB
    nlinarith
  have hy : y < (y / B + 1) * B := by
    have hmod := Nat.div_add_mod y B
    have hlt := Nat.mod_lt y hB
    nlinarith
  have htot : S + y < ((S / B + y / B + 1) + 1) * B := by nlinarith
  have hmul : ((S + y) / B) * B ≤ S + y := Nat.div_mul_le_self (S + y) B
  by_contra hgt
  have hge : (S / B + y / B + 1) + 1 ≤ (S + y) / B := by omega
  have hmul2 : ((S / B + y / B + 1) + 1) * B ≤ ((S + y) / B) * B :=
    Nat.mul_le_mul_right B hge
  omega

/-- Subadditivity up to `+1` per summand of integer floor division over `Fin M`. -/
lemma sum_div_add_ge_div_sum {M B : ℕ} (hB : 1 ≤ B) (x : Fin M → ℕ) :
    (∑ ℓ : Fin M, x ℓ) / B ≤ (∑ ℓ : Fin M, x ℓ / B) + M := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have step2 := add_div_le_add_div_add_one (S := ∑ ℓ : Fin M, x ℓ.castSucc) (y := x (Fin.last M)) hB
      have ih' := ih (fun ℓ => x ℓ.castSucc)
      omega

/-- Header bit-width for constant-block slice encoding (`t`, tail of `S`, and `w / m₀` block weights). -/
abbrev cutHeaderLen (m₀ w : ℕ) : ℕ :=
  bitLen w + 2 * (w % m₀) + (w / m₀) * bitLen (2 * m₀)

/-- Maximum variable-block payload length across all weight decompositions of weight `≤ θ`. -/
def cutPayloadMax (A B m₀ w θ : ℕ) : ℕ :=
  let M := w / m₀
  4 * M * m₀ + M - (A * (2 * M * m₀ - min (2 * M * m₀) θ)) / B

/-- Total fixed cut-string bit length `L(w, θ)` for slice `θ` with parameters `(A, B, m₀)`. -/
abbrev cutWidth (A B m₀ w θ : ℕ) : ℕ :=
  cutHeaderLen m₀ w + cutPayloadMax A B m₀ w θ

/-- Every valid block-weight assignment `r : Fin (w / m₀) → ℕ` with `r ℓ ≤ 2 m₀` and `∑ r ℓ ≤ θ`
has total payload length at most `cutPayloadMax A B m₀ w θ`. -/
lemma sum_blockBits_le_cutPayloadMax {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (r : Fin (w / m₀) → ℕ)
    (hr_le : ∀ ℓ, r ℓ ≤ 2 * m₀) (hsum : ∑ ℓ : Fin (w / m₀), r ℓ ≤ θ) :
    ∑ ℓ : Fin (w / m₀), blockBits A B m₀ (r ℓ) ≤ cutPayloadMax A B m₀ w θ := by
  have hA_lt : A < 2 * B := by
    by_contra hge
    have hle : 2 * B ≤ A := Nat.le_of_not_lt hge
    have hp1 : 4 ^ B ≤ 2 ^ A := by
      have h22 : (4 : ℕ) = 2 ^ 2 := rfl
      rw [h22, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hle
    have hp2 : 3 ^ B < 4 ^ B := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hq_le : ∀ ℓ : Fin (w / m₀), (A * (2 * m₀ - r ℓ)) / B ≤ 4 * m₀ := fun ℓ => by
    have hsub_le : 2 * m₀ - r ℓ ≤ 2 * m₀ := Nat.sub_le _ _
    have h1 : A * (2 * m₀ - r ℓ) ≤ (4 * m₀) * B := by nlinarith
    calc
      (A * (2 * m₀ - r ℓ)) / B ≤ ((4 * m₀) * B) / B := Nat.div_le_div_right h1
      _ = 4 * m₀ := Nat.mul_div_cancel _ (by omega)
  have hsum_cap : ∑ ℓ : Fin (w / m₀), r ℓ ≤ min (2 * (w / m₀) * m₀) θ := by
    refine le_min ?_ hsum
    calc
      ∑ ℓ : Fin (w / m₀), r ℓ ≤ ∑ _ℓ : Fin (w / m₀), (2 * m₀) :=
        Finset.sum_le_sum fun ℓ _ => hr_le ℓ
      _ = (w / m₀) * (2 * m₀) := by simp
      _ = 2 * (w / m₀) * m₀ := by ring
  have hdiff_sum :
      2 * (w / m₀) * m₀ - min (2 * (w / m₀) * m₀) θ ≤
        ∑ ℓ : Fin (w / m₀), (2 * m₀ - r ℓ) := by
    have hadd :
        (∑ ℓ : Fin (w / m₀), (2 * m₀ - r ℓ)) + (∑ ℓ : Fin (w / m₀), r ℓ) =
          2 * (w / m₀) * m₀ := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ ℓ : Fin (w / m₀), (2 * m₀ - r ℓ + r ℓ) = ∑ _ℓ : Fin (w / m₀), (2 * m₀) :=
          Finset.sum_congr rfl fun ℓ _ => Nat.sub_add_cancel (hr_le ℓ)
        _ = 2 * (w / m₀) * m₀ := by simp; ring
    omega
  have hdiv_bound :
      (A * (2 * (w / m₀) * m₀ - min (2 * (w / m₀) * m₀) θ)) / B ≤
        (∑ ℓ : Fin (w / m₀), (A * (2 * m₀ - r ℓ)) / B) + (w / m₀) := by
    calc
      (A * (2 * (w / m₀) * m₀ - min (2 * (w / m₀) * m₀) θ)) / B
          ≤ (A * ∑ ℓ : Fin (w / m₀), (2 * m₀ - r ℓ)) / B :=
            Nat.div_le_div_right (Nat.mul_le_mul_left A hdiff_sum)
      _ = (∑ ℓ : Fin (w / m₀), A * (2 * m₀ - r ℓ)) / B := by rw [Finset.mul_sum]
      _ ≤ (∑ ℓ : Fin (w / m₀), (A * (2 * m₀ - r ℓ)) / B) + (w / m₀) :=
            sum_div_add_ge_div_sum hB _
  have hsum_block :
      (∑ ℓ : Fin (w / m₀), blockBits A B m₀ (r ℓ)) +
          (∑ ℓ : Fin (w / m₀), (A * (2 * m₀ - r ℓ)) / B) =
        4 * (w / m₀) * m₀ := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ ℓ : Fin (w / m₀), (blockBits A B m₀ (r ℓ) + (A * (2 * m₀ - r ℓ)) / B)
          = ∑ _ℓ : Fin (w / m₀), (4 * m₀) :=
            Finset.sum_congr rfl fun ℓ _ => Nat.sub_add_cancel (hq_le ℓ)
      _ = 4 * (w / m₀) * m₀ := by simp; ring
  unfold cutPayloadMax
  dsimp
  omega

/-- **Simultaneous Row-and-Column Symmetric Cut-Width Bound (`cutPayloadMax_symm_sum_le`)**:
Whenever `2^A ≤ 3^B` and `1 ≤ B`, for **every** `w ≥ 0` and **every** `θ ≤ w`,
`B * (cutPayloadMax A B m₀ w θ + cutPayloadMax A B m₀ w (w - θ)) ≤ (8 * B - 3 * A) * w + 2 * B * (w / m₀) + 2 * B`,
matching `½(L(w, θ) + L(w, w - θ)) ≤ (4 - (3/2) log₂ 3) w + o(w) = 2 H₂(1/4) w + o(w)`. -/
theorem cutPayloadMax_symm_sum_le {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hθ : θ ≤ w) :
    B * (cutPayloadMax A B m₀ w θ + cutPayloadMax A B m₀ w (w - θ)) ≤
      (8 * B - 3 * A) * w + 2 * B * (w / m₀) + 2 * B := by
  have hA_lt : A < 2 * B := by
    by_contra hge
    have hle : 2 * B ≤ A := Nat.le_of_not_lt hge
    have hp1 : 4 ^ B ≤ 2 ^ A := by
      have h22 : (4 : ℕ) = 2 ^ 2 := rfl
      rw [h22, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hle
    have hp2 : 3 ^ B < 4 ^ B := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  let M := w / m₀
  have hMm : M * m₀ ≤ w := Nat.div_mul_le_self w m₀
  let m1 := min (2 * M * m₀) θ
  let m2 := min (2 * M * m₀) (w - θ)
  have hm1_le : m1 ≤ 2 * M * m₀ := min_le_left _ _
  have hm2_le : m2 ≤ 2 * M * m₀ := min_le_left _ _
  have hm12_w : m1 + m2 ≤ w := by
    have h1 : m1 ≤ θ := min_le_right _ _
    have h2 : m2 ≤ w - θ := min_le_right _ _
    omega
  let U1 := 2 * M * m₀ - m1
  let U2 := 2 * M * m₀ - m2
  have hU12 : 4 * M * m₀ ≤ U1 + U2 + w := by
    have h4 : 2 * M * m₀ + 2 * M * m₀ = 4 * M * m₀ := by ring
    omega
  let q1 := (A * U1) / B
  let q2 := (A * U2) / B
  have hq1_le : q1 ≤ 4 * M * m₀ + M := by
    have hU1 : U1 ≤ 2 * M * m₀ := Nat.sub_le _ _
    have hmul : A * U1 ≤ (4 * M * m₀) * B := by nlinarith
    calc
      q1 ≤ ((4 * M * m₀) * B) / B := Nat.div_le_div_right hmul
      _ = 4 * M * m₀ := Nat.mul_div_cancel _ (by omega)
      _ ≤ 4 * M * m₀ + M := Nat.le_add_right _ _
  have hq2_le : q2 ≤ 4 * M * m₀ + M := by
    have hU2 : U2 ≤ 2 * M * m₀ := Nat.sub_le _ _
    have hmul : A * U2 ≤ (4 * M * m₀) * B := by nlinarith
    calc
      q2 ≤ ((4 * M * m₀) * B) / B := Nat.div_le_div_right hmul
      _ = 4 * M * m₀ := Nat.mul_div_cancel _ (by omega)
      _ ≤ 4 * M * m₀ + M := Nat.le_add_right _ _
  have hdiv1 : A * U1 < B * q1 + B := by
    have hmod : B * q1 + (A * U1) % B = A * U1 := Nat.div_add_mod (A * U1) B
    have hlt : (A * U1) % B < B := Nat.mod_lt (A * U1) hB
    omega
  have hdiv2 : A * U2 < B * q2 + B := by
    have hmod : B * q2 + (A * U2) % B = A * U2 := Nat.div_add_mod (A * U2) B
    have hlt : (A * U2) % B < B := Nat.mod_lt (A * U2) hB
    omega
  have hMain : (8 * B - 4 * A) * (M * m₀) + A * w ≤ (8 * B - 3 * A) * w := by
    have hcoef : 4 * A ≤ 8 * B := by omega
    have h3 : 3 * A ≤ 8 * B := by omega
    have hmul_le : (8 * B - 4 * A) * (M * m₀) ≤ (8 * B - 4 * A) * w :=
      Nat.mul_le_mul_left _ hMm
    have hsplit : (8 * B - 4 * A) * w + A * w = (8 * B - 3 * A) * w := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  change B * ((4 * M * m₀ + M - q1) + (4 * M * m₀ + M - q2)) ≤
    (8 * B - 3 * A) * w + 2 * B * M + 2 * B
  have hsub1 : (4 * M * m₀ + M - q1) + q1 = 4 * M * m₀ + M := Nat.sub_add_cancel hq1_le
  have hsub2 : (4 * M * m₀ + M - q2) + q2 = 4 * M * m₀ + M := Nat.sub_add_cancel hq2_le
  have hA4 : 4 * A ≤ 8 * B := by omega
  have hA3 : 3 * A ≤ 8 * B := by omega
  have h8 : (8 * B - 4 * A) + 4 * A = 8 * B := Nat.sub_add_cancel hA4
  have h3w : (8 * B - 3 * A) + 3 * A = 8 * B := Nat.sub_add_cancel hA3
  nlinarith

/-- Full symmetric cut-width bound including `2 * cutHeaderLen m₀ w`:
for every `2^A ≤ 3^B`, `1 ≤ B`, and `θ ≤ w`,
`B * (cutWidth A B m₀ w θ + cutWidth A B m₀ w (w - θ)) ≤ (8 * B - 3 * A) * w + 2 * B * (w / m₀) + 2 * B + 2 * B * cutHeaderLen m₀ w`. -/
theorem cutWidth_symm_sum_le {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hθ : θ ≤ w) :
    B * (cutWidth A B m₀ w θ + cutWidth A B m₀ w (w - θ)) ≤
      (8 * B - 3 * A) * w + 2 * B * (w / m₀) + 2 * B + 2 * B * cutHeaderLen m₀ w := by
  unfold cutWidth
  have hpay := cutPayloadMax_symm_sum_le (m₀ := m₀) hAB hB hθ
  nlinarith

/-! ## Section 3C: Recursive Bit-Buffer Splitting and Complete Constant-Block Cut Bijection -/

/-- Prefix of length `L ≤ P` of a `P`-bit string. -/
def takeBits {P : ℕ} (L : ℕ) (hL : L ≤ P) (z : Fin P → Bool) (i : Fin L) : Bool :=
  z ⟨i.val, by omega⟩

/-- Suffix of length `P - L` after dropping the first `L ≤ P` bits of a `P`-bit string. -/
def dropBits {P : ℕ} (L : ℕ) (hL : L ≤ P) (z : Fin P → Bool) (i : Fin (P - L)) : Bool :=
  z ⟨L + i.val, by omega⟩

/-- Concatenation of `u : Fin L → Bool` and `v : Fin (P - L) → Bool` into `Fin P → Bool` (`L ≤ P`). -/
def padBits {P : ℕ} (L : ℕ) (hL : L ≤ P) (u : Fin L → Bool) (v : Fin (P - L) → Bool)
    (i : Fin P) : Bool :=
  if h : i.val < L then u ⟨i.val, h⟩ else v ⟨i.val - L, by omega⟩

lemma takeBits_padBits {P L : ℕ} (hL : L ≤ P) (u : Fin L → Bool) (v : Fin (P - L) → Bool) :
    takeBits L hL (padBits L hL u v) = u := by
  funext i
  simp [takeBits, padBits, i.isLt]

lemma dropBits_padBits {P L : ℕ} (hL : L ≤ P) (u : Fin L → Bool) (v : Fin (P - L) → Bool) :
    dropBits L hL (padBits L hL u v) = v := by
  funext i
  have hnot : ¬(L + i.val < L) := by omega
  simp only [dropBits, padBits, hnot, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp
  omega

lemma padBits_take_drop {P L : ℕ} (hL : L ≤ P) (z : Fin P → Bool) :
    padBits L hL (takeBits L hL z) (dropBits L hL z) = z := by
  funext i
  dsimp [padBits, takeBits, dropBits]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp
    omega

/-- Concatenation of `u : Fin L₁ → Bool` and `v : Fin L₂ → Bool` into `Fin (L₁ + L₂) → Bool`. -/
def appendBits {L₁ L₂ : ℕ} (u : Fin L₁ → Bool) (v : Fin L₂ → Bool) (i : Fin (L₁ + L₂)) : Bool :=
  if h : i.val < L₁ then u ⟨i.val, h⟩ else v ⟨i.val - L₁, by omega⟩

/-- Left half of a `(L₁ + L₂)`-bit string. -/
def fstBits {L₁ L₂ : ℕ} (z : Fin (L₁ + L₂) → Bool) (i : Fin L₁) : Bool :=
  z ⟨i.val, by omega⟩

/-- Right half of a `(L₁ + L₂)`-bit string. -/
def sndBits {L₁ L₂ : ℕ} (z : Fin (L₁ + L₂) → Bool) (i : Fin L₂) : Bool :=
  z ⟨L₁ + i.val, by omega⟩

lemma fstBits_appendBits {L₁ L₂ : ℕ} (u : Fin L₁ → Bool) (v : Fin L₂ → Bool) :
    fstBits (appendBits u v) = u := by
  funext i
  simp [fstBits, appendBits, i.isLt]

lemma sndBits_appendBits {L₁ L₂ : ℕ} (u : Fin L₁ → Bool) (v : Fin L₂ → Bool) :
    sndBits (appendBits u v) = v := by
  funext i
  have hnot : ¬(L₁ + i.val < L₁) := by omega
  simp only [sndBits, appendBits, hnot, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp
  omega

lemma appendBits_fst_snd {L₁ L₂ : ℕ} (z : Fin (L₁ + L₂) → Bool) :
    appendBits (fstBits z) (sndBits z) = z := by
  funext i
  dsimp [appendBits, fstBits, sndBits]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp
    omega

/-- Fixed-width flat encoding of `M` natural numbers (`< 2^K` each, `1 ≤ K`) into `Fin (M * K) → Bool`. -/
def encodeNatVec (K : ℕ) (hK : 1 ≤ K) (M : ℕ) (r : Fin M → ℕ) (i : Fin (M * K)) : Bool :=
  natToBits K (r ⟨i.val / K, (Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt⟩)
    ⟨i.val % K, Nat.mod_lt _ (by omega)⟩

/-- Fixed-width flat decoding of `Fin (M * K) → Bool` into `Fin M → ℕ`. -/
def decodeNatVec (K M : ℕ) (z : Fin (M * K) → Bool) (ℓ : Fin M) : ℕ :=
  bitsToNat (fun k : Fin K => z ⟨ℓ.val * K + k.val, by
    have hℓ : (ℓ.val + 1) * K ≤ M * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt ℓ.isLt)
    have hk : k.val < K := k.isLt
    nlinarith⟩)

lemma decodeNatVec_encodeNatVec (K : ℕ) (hK : 1 ≤ K) (M : ℕ) (r : Fin M → ℕ)
    (hr : ∀ ℓ, r ℓ < 2 ^ K) :
    decodeNatVec K M (encodeNatVec K hK M r) = r := by
  funext ℓ
  dsimp [decodeNatVec, encodeNatVec]
  have hslice :
      (fun k : Fin K =>
        natToBits K (r ⟨(ℓ.val * K + k.val) / K,
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
            have hℓ : (ℓ.val + 1) * K ≤ M * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt ℓ.isLt)
            have hk : k.val < K := k.isLt
            nlinarith)⟩)
          ⟨(ℓ.val * K + k.val) % K, Nat.mod_lt _ (by omega)⟩) =
      natToBits K (r ℓ) := by
    funext k
    have hdiv : (ℓ.val * K + k.val) / K = ℓ.val := by
      rw [Nat.mul_comm ℓ.val K, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod : (ℓ.val * K + k.val) % K = k.val := by
      rw [Nat.mul_comm ℓ.val K, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hℓ_eq : (⟨(ℓ.val * K + k.val) / K,
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
          have hℓ : (ℓ.val + 1) * K ≤ M * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt ℓ.isLt)
          have hk : k.val < K := k.isLt
          nlinarith)⟩ : Fin M) = ℓ := Fin.ext hdiv
    have hk_eq : (⟨(ℓ.val * K + k.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = k := Fin.ext hmod
    rw [hℓ_eq, hk_eq]
  rw [hslice, bitsToNat_natToBits K (r ℓ) (hr ℓ)]

lemma encodeNatVec_decodeNatVec (K : ℕ) (hK : 1 ≤ K) (M : ℕ) (z : Fin (M * K) → Bool) :
    encodeNatVec K hK M (decodeNatVec K M z) = z := by
  funext i
  dsimp [encodeNatVec, decodeNatVec]
  rw [natToBits_bitsToNat]
  congr 1
  apply Fin.ext
  dsimp
  have hdm := Nat.div_add_mod i.val K
  nlinarith

/-- Recursive constant-block payload encoder into a zero-padded `P`-bit buffer. -/
def encodeBlocks (A B m₀ : ℕ) :
    (M : ℕ) → (Fin M → Fin (2 * m₀) → Bool) → (P : ℕ) → (Fin P → Bool)
  | 0, _, _ => fun _ => false
  | M + 1, blks, P =>
      let L₀ := blockBits A B m₀ (bitVecWeight (blks 0))
      if hL : L₀ ≤ P then
        padBits L₀ hL (natToBits L₀ (rankChoose (blks 0)))
          (encodeBlocks A B m₀ M (fun j : Fin M => blks j.succ) (P - L₀))
      else
        fun _ => false

/-- Recursive `O(M m₀)`-time constant-block payload decoder checking trailing zero padding. -/
def decodeBlocks (A B m₀ : ℕ) :
    (M : ℕ) → (Fin M → ℕ) → (P : ℕ) → (Fin P → Bool) →
      Option (Fin M → Fin (2 * m₀) → Bool)
  | 0, _, P, z =>
      if ∀ i : Fin P, z i = false then some (fun ℓ => Fin.elim0 ℓ) else none
  | M + 1, r, P, z =>
      if hL : blockBits A B m₀ (r 0) ≤ P then
        match unrankChoose (2 * m₀) (r 0) (bitsToNat (takeBits (blockBits A B m₀ (r 0)) hL z)),
              decodeBlocks A B m₀ M (fun j => r j.succ) (P - blockBits A B m₀ (r 0))
                (dropBits (blockBits A B m₀ (r 0)) hL z) with
        | some blk₀, some rest => some (Fin.cases blk₀ rest)
        | _, _ => none
      else
        none

lemma decodeBlocks_encodeBlocks {A B m₀ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hm₀ : 1 ≤ m₀) :
    ∀ (M : ℕ) (blks : Fin M → Fin (2 * m₀) → Bool) (P : ℕ),
      (∑ ℓ : Fin M, blockBits A B m₀ (bitVecWeight (blks ℓ))) ≤ P →
      decodeBlocks A B m₀ M (fun ℓ => bitVecWeight (blks ℓ)) P
        (encodeBlocks A B m₀ M blks P) = some blks
  | 0, blks, P, _ => by
      have htriv : (∀ _ : Fin P, false = false) := fun _ => rfl
      change (if ∀ _ : Fin P, false = false then some (fun ℓ : Fin 0 => Fin.elim0 ℓ) else none) =
        some blks
      rw [ite_eq_left htriv]
      congr 1
      funext ℓ
      exact Fin.elim0 ℓ
  | M + 1, blks, P, hsum => by
      rw [Fin.sum_univ_succ] at hsum
      let L₀ := blockBits A B m₀ (bitVecWeight (blks 0))
      have hL : blockBits A B m₀ (bitVecWeight (blks 0)) ≤ P := by omega
      have hrem : (∑ j : Fin M, blockBits A B m₀ (bitVecWeight (blks j.succ))) ≤ P - L₀ := by omega
      dsimp [decodeBlocks, encodeBlocks]
      rw [dite_eq_left hL, dite_eq_left hL]
      rw [takeBits_padBits, dropBits_padBits]
      have hwt_le : bitVecWeight (blks 0) ≤ 2 * m₀ := by
        unfold bitVecWeight
        calc
          ∑ j : Fin (2 * m₀), bitToNat (blks 0 j) ≤ ∑ _j : Fin (2 * m₀), 1 :=
            Finset.sum_le_sum fun j _ => by cases blks 0 j <;> simp [bitToNat]
          _ = 2 * m₀ := by simp
      have hrk_lt : rankChoose (blks 0) < 2 ^ L₀ :=
        lt_trans (rankChoose_lt_choose (blks 0))
          (choose_two_mul_lt_two_pow_blockBits hAB hB hm₀ hwt_le)
      rw [bitsToNat_natToBits L₀ (rankChoose (blks 0)) hrk_lt, unrankChoose_rankChoose (blks 0),
        decodeBlocks_encodeBlocks hAB hB hm₀ M (fun j => blks j.succ) (P - L₀) hrem]
      dsimp
      congr 1
      funext ℓ
      cases ℓ using Fin.cases <;> rfl

lemma decodeBlocks_spec {A B m₀ : ℕ} :
    ∀ {M P : ℕ} {r : Fin M → ℕ} {z : Fin P → Bool} {blks : Fin M → Fin (2 * m₀) → Bool},
      decodeBlocks A B m₀ M r P z = some blks →
        (∀ ℓ : Fin M, bitVecWeight (blks ℓ) = r ℓ) ∧ z = encodeBlocks A B m₀ M blks P
  | 0, P, r, z, blks, h => by
      dsimp [decodeBlocks] at h
      split_ifs at h with hzero
      injection h with hblks
      refine ⟨fun ℓ => Fin.elim0 ℓ, ?_⟩
      funext i
      exact hzero i
  | M + 1, P, r, z, blks, h => by
      dsimp [decodeBlocks] at h
      split_ifs at h with hL
      cases hu : unrankChoose (2 * m₀) (r 0)
          (bitsToNat (takeBits (blockBits A B m₀ (r 0)) hL z)) with
      | none => rw [hu] at h; simp at h
      | some blk₀ =>
          cases hd : decodeBlocks A B m₀ M (fun j => r j.succ) (P - blockBits A B m₀ (r 0))
              (dropBits (blockBits A B m₀ (r 0)) hL z) with
          | none => rw [hu, hd] at h; simp at h
          | some rest =>
              rw [hu, hd] at h
              injection h with hblks
              subst hblks
              rcases unrankChoose_spec hu with ⟨_, hwt₀, hrk₀⟩
              rcases decodeBlocks_spec hd with ⟨hwt_rest, hz_rest⟩
              refine ⟨?_, ?_⟩
              · intro ℓ
                cases ℓ using Fin.cases with
                | zero => exact hwt₀
                | succ j => exact hwt_rest j
              · change z =
                  if hL' : blockBits A B m₀ (bitVecWeight blk₀) ≤ P then
                    padBits (blockBits A B m₀ (bitVecWeight blk₀)) hL'
                      (natToBits (blockBits A B m₀ (bitVecWeight blk₀)) (rankChoose blk₀))
                      (encodeBlocks A B m₀ M rest (P - blockBits A B m₀ (bitVecWeight blk₀)))
                  else fun _ => false
                rw [hwt₀, dite_eq_left hL, hrk₀, natToBits_bitsToNat, ← hz_rest, padBits_take_drop]

/-- Splitting `Fin (2 * w) → Bool` (`1 ≤ m₀`) into its `2 * (w % m₀)`-bit tail and `w / m₀` blocks
of `2 * m₀` bits. -/
def splitTwoMulBlocksEquiv (m₀ w : ℕ) (hm₀ : 1 ≤ m₀) :
    (Fin (2 * w) → Bool) ≃
      (Fin (2 * (w % m₀)) → Bool) × (Fin (w / m₀) → Fin (2 * m₀) → Bool) where
  toFun S :=
    (fun k => S ⟨(w / m₀) * (2 * m₀) + k.val, by
        have hdm := Nat.div_add_mod w m₀
        have hmul2 : (w / m₀) * (2 * m₀) = 2 * (m₀ * (w / m₀)) := by ring
        have hk := k.isLt
        omega⟩,
     fun ℓ k => S ⟨ℓ.val * (2 * m₀) + k.val, by
        have hdm := Nat.div_add_mod w m₀
        have hmul2 : (w / m₀) * (2 * m₀) = 2 * (m₀ * (w / m₀)) := by ring
        have hℓ : (ℓ.val + 1) * (2 * m₀) ≤ (w / m₀) * (2 * m₀) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ℓ.isLt)
        have hℓ2 : ℓ.val * (2 * m₀) + 2 * m₀ = (ℓ.val + 1) * (2 * m₀) := by ring
        have hk := k.isLt
        omega⟩)
  invFun tb j :=
    if hj : j.val < (w / m₀) * (2 * m₀) then
      tb.2 ⟨j.val / (2 * m₀), (Nat.div_lt_iff_lt_mul (by omega)).mpr hj⟩
        ⟨j.val % (2 * m₀), Nat.mod_lt _ (by omega)⟩
    else
      tb.1 ⟨j.val - (w / m₀) * (2 * m₀), by
        have hdm := Nat.div_add_mod w m₀
        have hmul2 : (w / m₀) * (2 * m₀) = 2 * (m₀ * (w / m₀)) := by ring
        have hlt := j.isLt
        omega⟩
  left_inv S := by
    funext j
    dsimp
    split_ifs with hj
    · congr 1
      apply Fin.ext
      dsimp
      have hdm := Nat.div_add_mod j.val (2 * m₀)
      nlinarith
    · congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv tb := by
    rcases tb with ⟨sTail, blks⟩
    refine Prod.ext ?_ ?_
    · funext k
      dsimp
      have hnot : ¬((w / m₀) * (2 * m₀) + k.val < (w / m₀) * (2 * m₀)) := by omega
      rw [dite_eq_right hnot]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · funext ℓ k
      dsimp
      have hlt : ℓ.val * (2 * m₀) + k.val < (w / m₀) * (2 * m₀) := by
        have hℓ : (ℓ.val + 1) * (2 * m₀) ≤ (w / m₀) * (2 * m₀) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ℓ.isLt)
        have hk := k.isLt
        nlinarith
      rw [dite_eq_left hlt]
      have hdiv : (ℓ.val * (2 * m₀) + k.val) / (2 * m₀) = ℓ.val := by
        rw [Nat.mul_comm ℓ.val (2 * m₀), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt k.isLt, add_zero]
      have hmod : (ℓ.val * (2 * m₀) + k.val) % (2 * m₀) = k.val := by
        rw [Nat.mul_comm ℓ.val (2 * m₀), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have h1 : (⟨(ℓ.val * (2 * m₀) + k.val) / (2 * m₀),
          (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin (w / m₀)) = ℓ := Fin.ext hdiv
      have h2 : (⟨(ℓ.val * (2 * m₀) + k.val) % (2 * m₀),
          Nat.mod_lt _ (by omega)⟩ : Fin (2 * m₀)) = k := Fin.ext hmod
      rw [h1, h2]

lemma bitVecWeight_splitTwoMulBlocks (m₀ w : ℕ) (hm₀ : 1 ≤ m₀) (S : Fin (2 * w) → Bool) :
    bitVecWeight S =
      bitVecWeight (splitTwoMulBlocksEquiv m₀ w hm₀ S).1 +
        ∑ ℓ : Fin (w / m₀), bitVecWeight ((splitTwoMulBlocksEquiv m₀ w hm₀ S).2 ℓ) := by
  let idxEquiv : (Fin (2 * (w % m₀)) ⊕ (Fin (w / m₀) × Fin (2 * m₀))) ≃ Fin (2 * w) :=
    { toFun := fun s =>
        match s with
        | Sum.inl k => ⟨(w / m₀) * (2 * m₀) + k.val, by
            have hdm := Nat.div_add_mod w m₀
            have hmul2 : (w / m₀) * (2 * m₀) = 2 * (m₀ * (w / m₀)) := by ring
            have hk := k.isLt
            omega⟩
        | Sum.inr (ℓ, k) => ⟨ℓ.val * (2 * m₀) + k.val, by
            have hdm := Nat.div_add_mod w m₀
            have hmul2 : (w / m₀) * (2 * m₀) = 2 * (m₀ * (w / m₀)) := by ring
            have hℓ : (ℓ.val + 1) * (2 * m₀) ≤ (w / m₀) * (2 * m₀) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ℓ.isLt)
            have hℓ2 : ℓ.val * (2 * m₀) + 2 * m₀ = (ℓ.val + 1) * (2 * m₀) := by ring
            have hk := k.isLt
            omega⟩
      invFun := fun j =>
        if hj : j.val < (w / m₀) * (2 * m₀) then
          Sum.inr (⟨j.val / (2 * m₀), (Nat.div_lt_iff_lt_mul (by omega)).mpr hj⟩,
            ⟨j.val % (2 * m₀), Nat.mod_lt _ (by omega)⟩)
        else
          Sum.inl ⟨j.val - (w / m₀) * (2 * m₀), by
            have hdm := Nat.div_add_mod w m₀
            have hmul2 : (w / m₀) * (2 * m₀) = 2 * (m₀ * (w / m₀)) := by ring
            have hlt := j.isLt
            omega⟩
      left_inv := fun s => by
        cases s with
        | inl k =>
            dsimp
            have hnot : ¬((w / m₀) * (2 * m₀) + k.val < (w / m₀) * (2 * m₀)) := by omega
            rw [dite_eq_right hnot]
            congr 1
            apply Fin.ext
            dsimp
            omega
        | inr lk =>
            rcases lk with ⟨ℓ, k⟩
            dsimp
            have hlt : ℓ.val * (2 * m₀) + k.val < (w / m₀) * (2 * m₀) := by
              have hℓ : (ℓ.val + 1) * (2 * m₀) ≤ (w / m₀) * (2 * m₀) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ℓ.isLt)
              have hk := k.isLt
              nlinarith
            rw [dite_eq_left hlt]
            have hdiv : (ℓ.val * (2 * m₀) + k.val) / (2 * m₀) = ℓ.val := by
              rw [Nat.mul_comm ℓ.val (2 * m₀), Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt k.isLt, add_zero]
            have hmod : (ℓ.val * (2 * m₀) + k.val) % (2 * m₀) = k.val := by
              rw [Nat.mul_comm ℓ.val (2 * m₀), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
            congr 1
            exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
      right_inv := fun j => by
        dsimp
        split_ifs with hj
        · apply Fin.ext
          dsimp
          have hdm := Nat.div_add_mod j.val (2 * m₀)
          nlinarith
        · apply Fin.ext
          dsimp
          omega }
  unfold bitVecWeight
  rw [← Equiv.sum_comp idxEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Total constant-block encoder mapping `(S, t)` to `Fin (cutWidth A B m₀ w θ) → Bool`. -/
def encodeCutPair (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (S : Fin (2 * w) → Bool) (t : ℕ) : Fin (cutWidth A B m₀ w θ) → Bool :=
  let tb := splitTwoMulBlocksEquiv m₀ w hm₀ S
  let tBuf := natToBits (bitLen w) t
  let rLen := bitLen (2 * m₀)
  have hrLen : 1 ≤ rLen := Nat.succ_le_succ (Nat.zero_le _)
  let rBuf := encodeNatVec rLen hrLen (w / m₀) (fun ℓ => bitVecWeight (tb.2 ℓ))
  let payBuf := encodeBlocks A B m₀ (w / m₀) tb.2 (cutPayloadMax A B m₀ w θ)
  appendBits (appendBits (appendBits tBuf tb.1) rBuf) payBuf

/-- `O(w)`-time deterministic constant-block decoder mapping `z : Fin (cutWidth A B m₀ w θ) → Bool`
to `Option ((Fin (2 * w) → Bool) × ℕ)`. -/
def decodeCutString (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (z : Fin (cutWidth A B m₀ w θ) → Bool) : Option ((Fin (2 * w) → Bool) × ℕ) :=
  let hdr := fstBits z
  let payBuf := sndBits z
  let trBuf := fstBits hdr
  let rBuf := sndBits hdr
  let t := bitsToNat (fstBits trBuf)
  let sTail := sndBits trBuf
  let rVec := decodeNatVec (bitLen (2 * m₀)) (w / m₀) rBuf
  let totalWt := bitVecWeight sTail + ∑ ℓ : Fin (w / m₀), rVec ℓ
  if totalWt ≤ θ ∧ t ≤ θ - totalWt then
    match decodeBlocks A B m₀ (w / m₀) rVec (cutPayloadMax A B m₀ w θ) payBuf with
    | some blks => some ((splitTwoMulBlocksEquiv m₀ w hm₀).symm (sTail, blks), t)
    | none => none
  else
    none

lemma decodeCutString_encodeCutPair {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hm₀ : 1 ≤ m₀) (hθ : θ ≤ w)
    (S : Fin (2 * w) → Bool) (t : ℕ)
    (hS : bitVecWeight S ≤ θ) (ht : t ≤ θ - bitVecWeight S) :
    decodeCutString A B m₀ w θ hm₀ (encodeCutPair A B m₀ w θ hm₀ S t) = some (S, t) := by
  dsimp [decodeCutString, encodeCutPair]
  simp only [fstBits_appendBits, sndBits_appendBits]
  set tb := splitTwoMulBlocksEquiv m₀ w hm₀ S
  have ht_lt : t < 2 ^ bitLen w := lt_of_le_of_lt (by omega) (lt_two_pow_bitLen w)
  rw [bitsToNat_natToBits (bitLen w) t ht_lt]
  have hr_le : ∀ ℓ : Fin (w / m₀), bitVecWeight (tb.2 ℓ) ≤ 2 * m₀ := fun ℓ => by
    unfold bitVecWeight
    calc
      ∑ j : Fin (2 * m₀), bitToNat (tb.2 ℓ j) ≤ ∑ _j : Fin (2 * m₀), 1 :=
        Finset.sum_le_sum fun j _ => by cases tb.2 ℓ j <;> simp [bitToNat]
      _ = 2 * m₀ := by simp
  have hr_lt : ∀ ℓ : Fin (w / m₀), bitVecWeight (tb.2 ℓ) < 2 ^ bitLen (2 * m₀) := fun ℓ =>
    lt_of_le_of_lt (hr_le ℓ) (lt_two_pow_bitLen (2 * m₀))
  rw [decodeNatVec_encodeNatVec (bitLen (2 * m₀)) (Nat.succ_le_succ (Nat.zero_le _))
    (w / m₀) (fun ℓ => bitVecWeight (tb.2 ℓ)) hr_lt]
  have hwt_eq : bitVecWeight tb.1 + ∑ ℓ : Fin (w / m₀), bitVecWeight (tb.2 ℓ) = bitVecWeight S :=
    (bitVecWeight_splitTwoMulBlocks m₀ w hm₀ S).symm
  rw [hwt_eq]
  have hcond : bitVecWeight S ≤ θ ∧ t ≤ θ - bitVecWeight S := ⟨hS, ht⟩
  rw [ite_eq_left hcond]
  have hsum_r : ∑ ℓ : Fin (w / m₀), bitVecWeight (tb.2 ℓ) ≤ θ := by omega
  have hpay_le :
      (∑ ℓ : Fin (w / m₀), blockBits A B m₀ (bitVecWeight (tb.2 ℓ))) ≤
        cutPayloadMax A B m₀ w θ :=
    sum_blockBits_le_cutPayloadMax hAB hB (fun ℓ => bitVecWeight (tb.2 ℓ)) hr_le hsum_r
  rw [decodeBlocks_encodeBlocks hAB hB hm₀ (w / m₀) tb.2 (cutPayloadMax A B m₀ w θ) hpay_le]
  simp [tb]

lemma decodeCutString_spec {A B m₀ w θ : ℕ} (hm₀ : 1 ≤ m₀)
    {z : Fin (cutWidth A B m₀ w θ) → Bool} {S : Fin (2 * w) → Bool} {t : ℕ}
    (h : decodeCutString A B m₀ w θ hm₀ z = some (S, t)) :
    bitVecWeight S ≤ θ ∧ t ≤ θ - bitVecWeight S ∧
      z = encodeCutPair A B m₀ w θ hm₀ S t := by
  dsimp [decodeCutString] at h
  split_ifs at h with hcond
  cases hd : decodeBlocks A B m₀ (w / m₀)
      (decodeNatVec (bitLen (2 * m₀)) (w / m₀) (sndBits (fstBits z)))
      (cutPayloadMax A B m₀ w θ) (sndBits z) with
  | none => rw [hd] at h; simp at h
  | some blks =>
      rw [hd] at h
      injection h with hpair
      rcases Prod.mk.inj hpair with ⟨hS_eq, ht_eq⟩
      rcases decodeBlocks_spec hd with ⟨hwt_blks, hpay_eq⟩
      subst hS_eq ht_eq
      have htb :
          splitTwoMulBlocksEquiv m₀ w hm₀
            ((splitTwoMulBlocksEquiv m₀ w hm₀).symm (sndBits (fstBits (fstBits z)), blks)) =
          (sndBits (fstBits (fstBits z)), blks) :=
        (splitTwoMulBlocksEquiv m₀ w hm₀).right_inv _
      have hwt_S :
          bitVecWeight ((splitTwoMulBlocksEquiv m₀ w hm₀).symm
            (sndBits (fstBits (fstBits z)), blks)) =
          bitVecWeight (sndBits (fstBits (fstBits z))) +
            ∑ ℓ : Fin (w / m₀),
              decodeNatVec (bitLen (2 * m₀)) (w / m₀) (sndBits (fstBits z)) ℓ := by
        rw [bitVecWeight_splitTwoMulBlocks m₀ w hm₀, htb]
        dsimp
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => hwt_blks ℓ
      refine ⟨by rw [hwt_S]; exact hcond.1, by rw [hwt_S]; exact hcond.2, ?_⟩
      dsimp [encodeCutPair]
      rw [htb]
      dsimp
      have hr_fun :
          (fun ℓ : Fin (w / m₀) => bitVecWeight (blks ℓ)) =
            decodeNatVec (bitLen (2 * m₀)) (w / m₀) (sndBits (fstBits z)) :=
        funext hwt_blks
      rw [natToBits_bitsToNat, hr_fun,
        encodeNatVec_decodeNatVec (bitLen (2 * m₀)) (Nat.succ_le_succ (Nat.zero_le _)),
        ← hpay_eq, appendBits_fst_snd, appendBits_fst_snd, appendBits_fst_snd]

/-- `O(w)`-time decodable top cut function `D'_θ(x, y, z)` on binary cut string
`z : Fin (cutWidth A B m₀ w θ) → Bool`. -/
def sliceCutTop (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (x y : Fin w → Bool) (z : Fin (cutWidth A B m₀ w θ) → Bool) : ZMod 2 :=
  match decodeCutString A B m₀ w θ hm₀ z with
  | some (S, t) => sliceTopFactor w x y S t
  | none => 0

/-- `O(w)`-time decodable bottom cut function `D''_θ(u, v, z)` on binary cut string
`z : Fin (cutWidth A B m₀ w θ) → Bool`. -/
def sliceCutBot (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (u v : Fin w → Bool) (z : Fin (cutWidth A B m₀ w θ) → Bool) : ZMod 2 :=
  match decodeCutString A B m₀ w θ hm₀ z with
  | some (S, t) => sliceBotFactor w θ u v S t
  | none => 0

/-- **Row-Cut Identity at Width `cutWidth A B m₀ w θ` (`crossingSlice_eq_sum_cutStrings`)**:
For every `2^A ≤ 3^B`, `1 ≤ B`, `1 ≤ m₀`, and `θ ≤ w`, slice `D_θ(x, y, u, v)` cuts across
rows `(x, y) | (u, v)` using `cutWidth A B m₀ w θ`-bit cutting strings `z` decodable in `O(w)`
deterministic time. -/
theorem crossingSlice_eq_sum_cutStrings {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hm₀ : 1 ≤ m₀) (hθ : θ ≤ w)
    (x y u v : Fin w → Bool) :
    crossingSlice w θ x y u v =
      ∑ z : Fin (cutWidth A B m₀ w θ) → Bool,
        sliceCutTop A B m₀ w θ hm₀ x y z * sliceCutBot A B m₀ w θ hm₀ u v z := by
  rw [crossingSlice_eq_sum_plusTwoBasis w θ hθ x y u v]
  rw [Finset.sum_sigma']
  let validZ := Finset.univ.filter (fun z : Fin (cutWidth A B m₀ w θ) → Bool =>
    (decodeCutString A B m₀ w θ hm₀ z).isSome)
  have hsplitZ :
      (∑ z : Fin (cutWidth A B m₀ w θ) → Bool,
        sliceCutTop A B m₀ w θ hm₀ x y z * sliceCutBot A B m₀ w θ hm₀ u v z) =
      ∑ z ∈ validZ,
        sliceCutTop A B m₀ w θ hm₀ x y z * sliceCutBot A B m₀ w θ hm₀ u v z := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin (cutWidth A B m₀ w θ) → Bool => (decodeCutString A B m₀ w θ hm₀ z).isSome)]
    have hnone :
        (∑ z ∈ Finset.univ.filter (fun z : Fin (cutWidth A B m₀ w θ) → Bool =>
            ¬(decodeCutString A B m₀ w θ hm₀ z).isSome),
          sliceCutTop A B m₀ w θ hm₀ x y z * sliceCutBot A B m₀ w θ hm₀ u v z) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hn : decodeCutString A B m₀ w θ hm₀ z = none :=
        Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hz).2
      simp [sliceCutTop, sliceCutBot, hn]
    rw [hnone, add_zero]
  rw [hsplitZ]
  refine Finset.sum_bij
    (fun (st : Σ S : Fin (2 * w) → Bool, ℕ) _ => encodeCutPair A B m₀ w θ hm₀ st.1 st.2)
    ?_ ?_ ?_ ?_
  · intro st hst
    rcases Finset.mem_sigma.mp hst with ⟨hS_mem, ht_mem⟩
    have hS : bitVecWeight st.1 ≤ θ := (Finset.mem_filter.mp hS_mem).2
    have ht : st.2 ≤ θ - bitVecWeight st.1 := by
      have hlt := Finset.mem_range.mp ht_mem
      omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [decodeCutString_encodeCutPair hAB hB hm₀ hθ st.1 st.2 hS ht]
    rfl
  · intro st₁ hst₁ st₂ hst₂ heq
    rcases Finset.mem_sigma.mp hst₁ with ⟨hS₁_mem, ht₁_mem⟩
    rcases Finset.mem_sigma.mp hst₂ with ⟨hS₂_mem, ht₂_mem⟩
    have hS₁ : bitVecWeight st₁.1 ≤ θ := (Finset.mem_filter.mp hS₁_mem).2
    have ht₁ : st₁.2 ≤ θ - bitVecWeight st₁.1 := by
      have hlt := Finset.mem_range.mp ht₁_mem; omega
    have hS₂ : bitVecWeight st₂.1 ≤ θ := (Finset.mem_filter.mp hS₂_mem).2
    have ht₂ : st₂.2 ≤ θ - bitVecWeight st₂.1 := by
      have hlt := Finset.mem_range.mp ht₂_mem; omega
    have hd₁ := decodeCutString_encodeCutPair hAB hB hm₀ hθ st₁.1 st₁.2 hS₁ ht₁
    have hd₂ := decodeCutString_encodeCutPair hAB hB hm₀ hθ st₂.1 st₂.2 hS₂ ht₂
    rw [heq] at hd₁
    rw [hd₁] at hd₂
    injection hd₂ with hp
    rcases Prod.mk.inj hp with ⟨h1, h2⟩
    rcases st₁ with ⟨S₁, t₁⟩
    rcases st₂ with ⟨S₂, t₂⟩
    dsimp at h1 h2
    subst h1 h2
    rfl
  · intro z hz
    have hisSome : (decodeCutString A B m₀ w θ hm₀ z).isSome := (Finset.mem_filter.mp hz).2
    rcases Option.isSome_iff_exists.mp hisSome with ⟨⟨S, t⟩, hdec⟩
    rcases decodeCutString_spec hm₀ hdec with ⟨hS, ht, hz_eq⟩
    refine ⟨⟨S, t⟩, ?_, hz_eq.symm⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, Finset.mem_range.mpr (by dsimp; omega)⟩
  · intro st hst
    rcases Finset.mem_sigma.mp hst with ⟨hS_mem, ht_mem⟩
    have hS : bitVecWeight st.1 ≤ θ := (Finset.mem_filter.mp hS_mem).2
    have ht : st.2 ≤ θ - bitVecWeight st.1 := by
      have hlt := Finset.mem_range.mp ht_mem; omega
    simp only [sliceCutTop, sliceCutBot,
      decodeCutString_encodeCutPair hAB hB hm₀ hθ st.1 st.2 hS ht]

/-- **Column-Cut Identity at Complementary Width `cutWidth A B m₀ w (w - θ)`
(`crossingSlice_col_eq_sum_cutStrings`)**:
By `crossingSlice_colFlip`, slice `D_θ(x, y, u, v)` simultaneously cuts across columns
`(x, u) | (y, v)` using `cutWidth A B m₀ w (w - θ)`-bit cutting strings `z`. -/
theorem crossingSlice_col_eq_sum_cutStrings {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hm₀ : 1 ≤ m₀) (hθ : θ ≤ w)
    (x y u v : Fin w → Bool) :
    crossingSlice w θ x y u v =
      ∑ z : Fin (cutWidth A B m₀ w (w - θ)) → Bool,
        sliceCutTop A B m₀ w (w - θ) hm₀ x (fun i => !(u i)) z *
          sliceCutBot A B m₀ w (w - θ) hm₀ (fun i => !(y i)) v z := by
  have hflip := crossingSlice_colFlip w (w - θ) (Nat.sub_le w θ) x y u v
  have hsub : w - (w - θ) = θ := by omega
  rw [hsub] at hflip
  rw [← hflip]
  exact crossingSlice_eq_sum_cutStrings hAB hB hm₀ (Nat.sub_le w θ)
    x (fun i => !(u i)) (fun i => !(y i)) v

end TruthMines.SuperlinearSpaceCircuitLowerBounds
