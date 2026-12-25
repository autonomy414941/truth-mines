module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# Frobenius Group `C_263 ⋊ C_131` for `(8, 9)`-Cage Construction

This file defines the finite Frobenius group `FrobElem` of order `263 * 131 = 34,453`
(`C_263 ⋊ C_131` with multiplier `2` of multiplicative order `131` modulo `263`), using an
unrolled 8-bit binary modular exponentiation `fastPow2` verified equal to `(2 : ZMod 263) ^ n`
for all `n < 256`. It proves the `Group` axioms, establishes `Fintype.card FrobElem = 34453`, and
provides an injective `ℕ` encoding `toNat` together with its decoder `ofNat`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CageUpperBounds

/-- Unrolled 8-bit modular exponentiation `2^y mod 263` for `y < 256` (in particular `y < 131`),
avoiding deep unary recursion during kernel `decide` evaluation. -/
def fastPow2 (y : ℕ) : ℕ :=
  let a0 := if y % 2 == 1 then 2 else 1
  let a1 := if (y / 2) % 2 == 1 then (a0 * 4) % 263 else a0
  let a2 := if (y / 4) % 2 == 1 then (a1 * 16) % 263 else a1
  let a3 := if (y / 8) % 2 == 1 then (a2 * 256) % 263 else a2
  let a4 := if (y / 16) % 2 == 1 then (a3 * 49) % 263 else a3
  let a5 := if (y / 32) % 2 == 1 then (a4 * 34) % 263 else a4
  let a6 := if (y / 64) % 2 == 1 then (a5 * 104) % 263 else a5
  if (y / 128) % 2 == 1 then (a6 * 33) % 263 else a6

private theorem step_lt (acc c b : ℕ) (hacc : acc < 263) :
    (if b == 1 then (acc * c) % 263 else acc) < 263 := by
  split_ifs
  · exact Nat.mod_lt _ (by omega)
  · exact hacc

theorem fastPow2_lt (y : ℕ) : fastPow2 y < 263 := by
  unfold fastPow2
  apply step_lt
  apply step_lt
  apply step_lt
  apply step_lt
  apply step_lt
  apply step_lt
  apply step_lt
  split_ifs <;> omega

private theorem cast_mod_263 (m : ℕ) : ((m % 263 : ℕ) : ZMod 263) = (m : ZMod 263) := by
  rw [← ZMod.natCast_mod m 263]

private theorem step_bit (acc c k b : ℕ) (hb : b = 0 ∨ b = 1)
    (hc : (c : ZMod 263) = (2 : ZMod 263) ^ k) :
    (((if b == 1 then (acc * c) % 263 else acc : ℕ) : ZMod 263)) =
      (acc : ZMod 263) * (2 : ZMod 263) ^ (k * b) := by
  rcases hb with rfl | rfl
  · simp
  · simp only [beq_self_eq_true, ↓reduceIte, cast_mod_263, Nat.cast_mul, hc, mul_one]

theorem fastPow2_cast_eq_pow (y : ℕ) (hy : y < 256) :
    ((fastPow2 y : ℕ) : ZMod 263) = (2 : ZMod 263) ^ y := by
  set b0 := y % 2
  set b1 := (y / 2) % 2
  set b2 := (y / 4) % 2
  set b3 := (y / 8) % 2
  set b4 := (y / 16) % 2
  set b5 := (y / 32) % 2
  set b6 := (y / 64) % 2
  set b7 := (y / 128) % 2
  have hy_eq : y = b0 + (2 * b1 + (4 * b2 + (8 * b3 + (16 * b4 + (32 * b5 + (64 * b6 + 128 * b7)))))) := by
    omega
  have hb0 : b0 = 0 ∨ b0 = 1 := by omega
  have hb1 : b1 = 0 ∨ b1 = 1 := by omega
  have hb2 : b2 = 0 ∨ b2 = 1 := by omega
  have hb3 : b3 = 0 ∨ b3 = 1 := by omega
  have hb4 : b4 = 0 ∨ b4 = 1 := by omega
  have hb5 : b5 = 0 ∨ b5 = 1 := by omega
  have hb6 : b6 = 0 ∨ b6 = 1 := by omega
  have hb7 : b7 = 0 ∨ b7 = 1 := by omega
  let a0 := if b0 == 1 then 2 else 1
  let a1 := if b1 == 1 then (a0 * 4) % 263 else a0
  let a2 := if b2 == 1 then (a1 * 16) % 263 else a1
  let a3 := if b3 == 1 then (a2 * 256) % 263 else a2
  let a4 := if b4 == 1 then (a3 * 49) % 263 else a3
  let a5 := if b5 == 1 then (a4 * 34) % 263 else a4
  let a6 := if b6 == 1 then (a5 * 104) % 263 else a5
  let a7 := if b7 == 1 then (a6 * 33) % 263 else a6
  have ha0 : ((a0 : ℕ) : ZMod 263) = (2 : ZMod 263) ^ b0 := by
    rcases hb0 with h | h <;> simp [a0, h]
  have ha1 : ((a1 : ℕ) : ZMod 263) = (a0 : ZMod 263) * (2 : ZMod 263) ^ (2 * b1) :=
    step_bit a0 4 2 b1 hb1 (by decide)
  have ha2 : ((a2 : ℕ) : ZMod 263) = (a1 : ZMod 263) * (2 : ZMod 263) ^ (4 * b2) :=
    step_bit a1 16 4 b2 hb2 (by decide)
  have ha3 : ((a3 : ℕ) : ZMod 263) = (a2 : ZMod 263) * (2 : ZMod 263) ^ (8 * b3) :=
    step_bit a2 256 8 b3 hb3 (by decide)
  have ha4 : ((a4 : ℕ) : ZMod 263) = (a3 : ZMod 263) * (2 : ZMod 263) ^ (16 * b4) :=
    step_bit a3 49 16 b4 hb4 (by decide)
  have ha5 : ((a5 : ℕ) : ZMod 263) = (a4 : ZMod 263) * (2 : ZMod 263) ^ (32 * b5) :=
    step_bit a4 34 32 b5 hb5 (by decide)
  have ha6 : ((a6 : ℕ) : ZMod 263) = (a5 : ZMod 263) * (2 : ZMod 263) ^ (64 * b6) :=
    step_bit a5 104 64 b6 hb6 (by decide)
  have ha7 : ((a7 : ℕ) : ZMod 263) = (a6 : ZMod 263) * (2 : ZMod 263) ^ (128 * b7) :=
    step_bit a6 33 128 b7 hb7 (by decide)
  change ((a7 : ℕ) : ZMod 263) = (2 : ZMod 263) ^ y
  rw [ha7, ha6, ha5, ha4, ha3, ha2, ha1, ha0]
  simp only [← pow_add]
  congr 1
  omega

/-- Elements of the Frobenius group `C_263 ⋊ C_131`, represented as pairs `(x, y)` in
`ZMod 263 × ZMod 131`. -/
@[ext]
structure FrobElem where
  x : ZMod 263
  y : ZMod 131
  deriving DecidableEq, Repr

namespace FrobElem

/-- Injective encoding into `ℕ` for fast kernel sorting and duplicate-free certification. -/
def toNat (g : FrobElem) : ℕ :=
  g.x.val * 131 + g.y.val

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  have h1 : a.x.val * 131 + a.y.val = b.x.val * 131 + b.y.val := h
  have hy_a : a.y.val < 131 := ZMod.val_lt a.y
  have hy_b : b.y.val < 131 := ZMod.val_lt b.y
  have hx : a.x.val = b.x.val := by omega
  have hy : a.y.val = b.y.val := by omega
  ext
  · exact ZMod.val_injective 263 hx
  · exact ZMod.val_injective 131 hy

/-- Action of `ZMod 131` on `ZMod 263` via multiplication by `2^y mod 263`, computed in O(1) depth
via `fastPow2`. -/
def rPow (y : ZMod 131) : ZMod 263 :=
  ((fastPow2 y.val : ℕ) : ZMod 263)

theorem rPow_eq_pow (y : ZMod 131) : rPow y = (2 : ZMod 263) ^ y.val :=
  fastPow2_cast_eq_pow y.val (lt_trans (ZMod.val_lt y) (by omega))

theorem rPow_val (y : ZMod 131) : (rPow y).val = fastPow2 y.val := by
  unfold rPow
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (fastPow2_lt y.val)]

theorem rPow_131 : (2 : ZMod 263) ^ 131 = 1 := by
  rw [← fastPow2_cast_eq_pow 131 (by omega)]
  decide

@[simp]
theorem rPow_zero : rPow 0 = 1 := by
  rw [rPow_eq_pow]
  simp

theorem rPow_nat_mod (n : ℕ) : (2 : ZMod 263) ^ (n % 131) = (2 : ZMod 263) ^ n := by
  have hdiv : 131 * (n / 131) + n % 131 = n := Nat.div_add_mod n 131
  calc
    (2 : ZMod 263) ^ (n % 131)
        = 1 * (2 : ZMod 263) ^ (n % 131) := (one_mul _).symm
    _ = ((2 : ZMod 263) ^ 131) ^ (n / 131) * (2 : ZMod 263) ^ (n % 131) := by
          rw [rPow_131, one_pow]
    _ = (2 : ZMod 263) ^ (131 * (n / 131)) * (2 : ZMod 263) ^ (n % 131) := by
          rw [pow_mul]
    _ = (2 : ZMod 263) ^ (131 * (n / 131) + n % 131) := (pow_add _ _ _).symm
    _ = (2 : ZMod 263) ^ n := by rw [hdiv]

theorem rPow_add (y₁ y₂ : ZMod 131) : rPow (y₁ + y₂) = rPow y₁ * rPow y₂ := by
  simp only [rPow_eq_pow, ZMod.val_add]
  rw [rPow_nat_mod, pow_add]

instance : One FrobElem := ⟨⟨0, 0⟩⟩
instance : Mul FrobElem := ⟨fun a b => ⟨a.x + rPow a.y * b.x, a.y + b.y⟩⟩
instance : Inv FrobElem := ⟨fun a => ⟨-(rPow (-a.y) * a.x), -a.y⟩⟩

@[simp] theorem one_x : (1 : FrobElem).x = 0 := rfl
@[simp] theorem one_y : (1 : FrobElem).y = 0 := rfl
@[simp] theorem mul_x (a b : FrobElem) : (a * b).x = a.x + rPow a.y * b.x := rfl
@[simp] theorem mul_y (a b : FrobElem) : (a * b).y = a.y + b.y := rfl
@[simp] theorem inv_x (a : FrobElem) : (a⁻¹).x = -(rPow (-a.y) * a.x) := rfl
@[simp] theorem inv_y (a : FrobElem) : (a⁻¹).y = -a.y := rfl

instance : Nonempty FrobElem := ⟨1⟩

instance : Group FrobElem where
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

/-- Equivalence between `FrobElem` and `ZMod 263 × ZMod 131`. -/
def equivProd : FrobElem ≃ ZMod 263 × ZMod 131 where
  toFun a := (a.x, a.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype FrobElem :=
  Fintype.ofEquiv (ZMod 263 × ZMod 131) equivProd.symm

theorem card_eq : Fintype.card FrobElem = 34453 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card, ZMod.card]

/-- Decode a natural number `n` as `(n / 131, n % 131)` in `FrobElem`. -/
def ofNat (n : ℕ) : FrobElem :=
  ⟨(n / 131 : ℕ), (n % 131 : ℕ)⟩

@[simp]
theorem pure_x_pow (a : ZMod 263) (k : ℕ) :
    (⟨a, 0⟩ : FrobElem) ^ k = ⟨k * a, 0⟩ := by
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
theorem pow_y (g : FrobElem) (k : ℕ) : (g ^ k).y = k * g.y := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_y, ih, Nat.cast_add, Nat.cast_one]
      ring

end FrobElem

end TruthMines.Results.CageUpperBounds
