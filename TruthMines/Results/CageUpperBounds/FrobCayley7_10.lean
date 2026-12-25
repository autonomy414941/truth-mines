module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# Semidirect Frobenius Group `C_443 ⋊_218 C_34` for `(7, 10)`-Cage Construction

This file defines the finite semidirect Frobenius group `Frob7_10Elem` of order
`443 * 34 = 15,062` (`C_443 ⋊ C_34` with multiplier `218` of multiplicative order `34` modulo
`443`), using an unrolled 6-bit binary modular exponentiation `fastPow218` verified equal to
`(218 : ZMod 443) ^ n` for all `n < 64`. It proves the `Group` axioms, establishes
`Fintype.card Frob7_10Elem = 15062`, and provides an injective `ℕ` encoding `toNat` together with
its decoder `ofNat`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CageUpperBounds

/-- Unrolled 6-bit modular exponentiation `218^y mod 443` for `y < 64` (in particular `y < 34`),
avoiding deep unary recursion during kernel `decide` evaluation. -/
def fastPow218 (y : ℕ) : ℕ :=
  let a0 := if y % 2 == 1 then 218 else 1
  let a1 := if (y / 2) % 2 == 1 then (a0 * 123) % 443 else a0
  let a2 := if (y / 4) % 2 == 1 then (a1 * 67) % 443 else a1
  let a3 := if (y / 8) % 2 == 1 then (a2 * 59) % 443 else a2
  let a4 := if (y / 16) % 2 == 1 then (a3 * 380) % 443 else a3
  if (y / 32) % 2 == 1 then (a4 * 425) % 443 else a4

private theorem step_lt7 (acc c b : ℕ) (hacc : acc < 443) :
    (if b == 1 then (acc * c) % 443 else acc) < 443 := by
  split_ifs
  · exact Nat.mod_lt _ (by omega)
  · exact hacc

theorem fastPow218_lt (y : ℕ) : fastPow218 y < 443 := by
  unfold fastPow218
  apply step_lt7
  apply step_lt7
  apply step_lt7
  apply step_lt7
  apply step_lt7
  split_ifs <;> omega

private theorem cast_mod_443 (m : ℕ) : ((m % 443 : ℕ) : ZMod 443) = (m : ZMod 443) := by
  rw [← ZMod.natCast_mod m 443]

private theorem step_bit7 (acc c k b : ℕ) (hb : b = 0 ∨ b = 1)
    (hc : (c : ZMod 443) = (218 : ZMod 443) ^ k) :
    (((if b == 1 then (acc * c) % 443 else acc : ℕ) : ZMod 443)) =
      (acc : ZMod 443) * (218 : ZMod 443) ^ (k * b) := by
  rcases hb with rfl | rfl
  · simp
  · simp only [beq_self_eq_true, ↓reduceIte, cast_mod_443, Nat.cast_mul, hc, mul_one]

theorem fastPow218_cast_eq_pow (y : ℕ) (hy : y < 64) :
    ((fastPow218 y : ℕ) : ZMod 443) = (218 : ZMod 443) ^ y := by
  set b0 := y % 2
  set b1 := (y / 2) % 2
  set b2 := (y / 4) % 2
  set b3 := (y / 8) % 2
  set b4 := (y / 16) % 2
  set b5 := (y / 32) % 2
  have hy_eq : y = b0 + (2 * b1 + (4 * b2 + (8 * b3 + (16 * b4 + 32 * b5)))) := by omega
  have hb0 : b0 = 0 ∨ b0 = 1 := by omega
  have hb1 : b1 = 0 ∨ b1 = 1 := by omega
  have hb2 : b2 = 0 ∨ b2 = 1 := by omega
  have hb3 : b3 = 0 ∨ b3 = 1 := by omega
  have hb4 : b4 = 0 ∨ b4 = 1 := by omega
  have hb5 : b5 = 0 ∨ b5 = 1 := by omega
  let a0 := if b0 == 1 then 218 else 1
  let a1 := if b1 == 1 then (a0 * 123) % 443 else a0
  let a2 := if b2 == 1 then (a1 * 67) % 443 else a1
  let a3 := if b3 == 1 then (a2 * 59) % 443 else a2
  let a4 := if b4 == 1 then (a3 * 380) % 443 else a3
  let a5 := if b5 == 1 then (a4 * 425) % 443 else a4
  have ha0 : ((a0 : ℕ) : ZMod 443) = (218 : ZMod 443) ^ b0 := by
    rcases hb0 with h | h <;> simp [a0, h]
  have ha1 : ((a1 : ℕ) : ZMod 443) = (a0 : ZMod 443) * (218 : ZMod 443) ^ (2 * b1) :=
    step_bit7 a0 123 2 b1 hb1 (by decide)
  have ha2 : ((a2 : ℕ) : ZMod 443) = (a1 : ZMod 443) * (218 : ZMod 443) ^ (4 * b2) :=
    step_bit7 a1 67 4 b2 hb2 (by decide)
  have ha3 : ((a3 : ℕ) : ZMod 443) = (a2 : ZMod 443) * (218 : ZMod 443) ^ (8 * b3) :=
    step_bit7 a2 59 8 b3 hb3 (by decide)
  have ha4 : ((a4 : ℕ) : ZMod 443) = (a3 : ZMod 443) * (218 : ZMod 443) ^ (16 * b4) :=
    step_bit7 a3 380 16 b4 hb4 (by decide)
  have ha5 : ((a5 : ℕ) : ZMod 443) = (a4 : ZMod 443) * (218 : ZMod 443) ^ (32 * b5) :=
    step_bit7 a4 425 32 b5 hb5 (by decide)
  change ((a5 : ℕ) : ZMod 443) = (218 : ZMod 443) ^ y
  rw [ha5, ha4, ha3, ha2, ha1, ha0]
  simp only [← pow_add]
  congr 1
  omega

/-- Elements of the semidirect Frobenius group `C_443 ⋊_218 C_34`, represented as pairs `(x, y)`
in `ZMod 443 × ZMod 34`. -/
@[ext]
structure Frob7_10Elem where
  x : ZMod 443
  y : ZMod 34
  deriving DecidableEq, Repr

namespace Frob7_10Elem

/-- Injective encoding into `ℕ` for fast kernel sorting and duplicate-free certification. -/
def toNat (g : Frob7_10Elem) : ℕ :=
  g.x.val * 34 + g.y.val

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  have h1 : a.x.val * 34 + a.y.val = b.x.val * 34 + b.y.val := h
  have hy_a : a.y.val < 34 := ZMod.val_lt a.y
  have hy_b : b.y.val < 34 := ZMod.val_lt b.y
  have hx : a.x.val = b.x.val := by omega
  have hy : a.y.val = b.y.val := by omega
  ext
  · exact ZMod.val_injective 443 hx
  · exact ZMod.val_injective 34 hy

/-- Action of `ZMod 34` on `ZMod 443` via multiplication by `218^y mod 443`, computed in O(1) depth
via `fastPow218`. -/
def rPow (y : ZMod 34) : ZMod 443 :=
  ((fastPow218 y.val : ℕ) : ZMod 443)

theorem rPow_eq_pow (y : ZMod 34) : rPow y = (218 : ZMod 443) ^ y.val :=
  fastPow218_cast_eq_pow y.val (lt_trans (ZMod.val_lt y) (by omega))

theorem rPow_val (y : ZMod 34) : (rPow y).val = fastPow218 y.val := by
  unfold rPow
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (fastPow218_lt y.val)]

theorem rPow_34 : (218 : ZMod 443) ^ 34 = 1 := by
  rw [← fastPow218_cast_eq_pow 34 (by omega)]
  decide

@[simp]
theorem rPow_zero : rPow 0 = 1 := by
  rw [rPow_eq_pow]
  simp

theorem rPow_nat_mod (n : ℕ) : (218 : ZMod 443) ^ (n % 34) = (218 : ZMod 443) ^ n := by
  have hdiv : 34 * (n / 34) + n % 34 = n := Nat.div_add_mod n 34
  calc
    (218 : ZMod 443) ^ (n % 34)
        = 1 * (218 : ZMod 443) ^ (n % 34) := (one_mul _).symm
    _ = ((218 : ZMod 443) ^ 34) ^ (n / 34) * (218 : ZMod 443) ^ (n % 34) := by
          rw [rPow_34, one_pow]
    _ = (218 : ZMod 443) ^ (34 * (n / 34)) * (218 : ZMod 443) ^ (n % 34) := by
          rw [pow_mul]
    _ = (218 : ZMod 443) ^ (34 * (n / 34) + n % 34) := (pow_add _ _ _).symm
    _ = (218 : ZMod 443) ^ n := by rw [hdiv]

theorem rPow_add (y₁ y₂ : ZMod 34) : rPow (y₁ + y₂) = rPow y₁ * rPow y₂ := by
  simp only [rPow_eq_pow, ZMod.val_add]
  rw [rPow_nat_mod, pow_add]

instance : One Frob7_10Elem := ⟨⟨0, 0⟩⟩
instance : Mul Frob7_10Elem := ⟨fun a b => ⟨a.x + rPow a.y * b.x, a.y + b.y⟩⟩
instance : Inv Frob7_10Elem := ⟨fun a => ⟨-(rPow (-a.y) * a.x), -a.y⟩⟩

@[simp] theorem one_x : (1 : Frob7_10Elem).x = 0 := rfl
@[simp] theorem one_y : (1 : Frob7_10Elem).y = 0 := rfl
@[simp] theorem mul_x (a b : Frob7_10Elem) : (a * b).x = a.x + rPow a.y * b.x := rfl
@[simp] theorem mul_y (a b : Frob7_10Elem) : (a * b).y = a.y + b.y := rfl
@[simp] theorem inv_x (a : Frob7_10Elem) : (a⁻¹).x = -(rPow (-a.y) * a.x) := rfl
@[simp] theorem inv_y (a : Frob7_10Elem) : (a⁻¹).y = -a.y := rfl

instance : Nonempty Frob7_10Elem := ⟨1⟩

instance : Group Frob7_10Elem where
  mul_assoc a b c := by
    ext
    · simp only [mul_x, mul_y, rPow_add]
      ring
    · simp only [mul_y]
      ring
  one_mul a := by
    ext <;> simp
  mul_one a := by
    ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_x, inv_x, inv_y, one_x, neg_add_cancel]
    · exact neg_add_cancel a.y

/-- Equivalence between `Frob7_10Elem` and `ZMod 443 × ZMod 34`. -/
def equivProd : Frob7_10Elem ≃ ZMod 443 × ZMod 34 where
  toFun a := (a.x, a.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Frob7_10Elem :=
  Fintype.ofEquiv (ZMod 443 × ZMod 34) equivProd.symm

theorem card_eq : Fintype.card Frob7_10Elem = 15062 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card, ZMod.card]

/-- Decode a natural number `n` as `(n / 34, n % 34)` in `Frob7_10Elem`. -/
def ofNat (n : ℕ) : Frob7_10Elem :=
  ⟨(n / 34 : ℕ), (n % 34 : ℕ)⟩

@[simp]
theorem pure_x_pow (a : ZMod 443) (k : ℕ) :
    (⟨a, 0⟩ : Frob7_10Elem) ^ k = ⟨k * a, 0⟩ := by
  induction k with
  | zero =>
      ext <;> simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext
      · simp only [mul_x, rPow_zero, one_mul, Nat.cast_add, Nat.cast_one]
        ring
      · simp

@[simp]
theorem pow_y (g : Frob7_10Elem) (k : ℕ) : (g ^ k).y = k * g.y := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_y, ih, Nat.cast_add, Nat.cast_one]
      ring

end Frob7_10Elem

end TruthMines.Results.CageUpperBounds
