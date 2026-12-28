module

public import Mathlib.Tactic.IntervalCases
public import TruthMines.Results.InverseGaloisOverQ.SL2F17

/-!
# Finite 7-Relation Steinberg–Bruhat Presentation of `SL₂(𝔽₁₇)`

This file constructs a group homomorphism `mkHom : SL2F17 →* G` into any group `G` from three
elements `(τ, σ, δ)` satisfying seven finite algebraic relations corresponding to the unipotent
generator `T = matT 1`, the Weyl element `S = matS`, and the primitive diagonal torus generator
`D(3) = matD u3` (`3` has multiplicative order `16` modulo `17`):

1. `τ ^ 17 = 1`
2. `δ ^ 16 = 1`
3. `σ ^ 2 = δ ^ 8`
4. `σ * δ * σ⁻¹ = δ⁻¹`
5. `δ * τ * δ⁻¹ = τ ^ 9`
6. `σ * τ * σ = τ ^ 16 * σ * τ ^ 16`
7. `σ * τ ^ 3 * σ = τ ^ 11 * σ * δ * τ ^ 11`

Every proof is purely algebraic (`0 sorry`, `0 decide`, `0 native_decide`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Matrix Matrix.SpecialLinearGroup

/-! ## Primitive Root `3 ∈ (ℤ/17ℤ)ˣ` and Discrete Logarithm -/

private lemma cast_seventeen_eq_zero : (17 : ZMod 17) = 0 :=
  CharP.cast_eq_zero (ZMod 17) 17

/-- The primitive root `3 ∈ (ℤ/17ℤ)ˣ` of multiplicative order `16`, with inverse `6`. -/
def u3 : (ZMod 17)ˣ where
  val := 3
  inv := 6
  val_inv := by linear_combination cast_seventeen_eq_zero
  inv_val := by linear_combination cast_seventeen_eq_zero

@[simp] lemma coe_u3 : ((u3 : (ZMod 17)ˣ) : ZMod 17) = 3 := rfl
@[simp] lemma coe_u3_inv : (((u3⁻¹ : (ZMod 17)ˣ) : ZMod 17)) = 6 := rfl

/-- Discrete logarithm lookup table base `3` on `{1, …, 16} ⊂ ℕ`. -/
def dlog3Nat : ℕ → ℕ
  | 1 => 0
  | 2 => 14
  | 3 => 1
  | 4 => 12
  | 5 => 5
  | 6 => 15
  | 7 => 11
  | 8 => 10
  | 9 => 2
  | 10 => 3
  | 11 => 7
  | 12 => 13
  | 13 => 4
  | 14 => 9
  | 15 => 6
  | 16 => 8
  | _ => 0

/-- Discrete logarithm base `3` on `(ℤ/17ℤ)ˣ`, taking values in `{0, …, 15}`. -/
def dlog3 (u : (ZMod 17)ˣ) : ℕ := dlog3Nat (u : ZMod 17).val

lemma u3_pow_sixteen : u3 ^ 16 = 1 := by
  ext
  simp only [Units.val_pow_eq_pow_val, coe_u3, Units.val_one]
  linear_combination 2532160 * cast_seventeen_eq_zero

lemma u3_pow_eight : u3 ^ 8 = (-1 : (ZMod 17)ˣ) := by
  ext
  simp only [Units.val_pow_eq_pow_val, coe_u3, Units.val_neg, Units.val_one]
  linear_combination 386 * cast_seventeen_eq_zero

lemma u3_pow_dlog3 (u : (ZMod 17)ˣ) : u3 ^ dlog3 u = u := by
  unfold dlog3
  have hlt : (u : ZMod 17).val < 17 := ZMod.val_lt (u : ZMod 17)
  have hcast : (((u : ZMod 17).val : ℕ) : ZMod 17) = (u : ZMod 17) :=
    ZMod.natCast_zmod_val (u : ZMod 17)
  set n : ℕ := (u : ZMod 17).val
  interval_cases n
  · exfalso
    apply u.ne_zero
    rw [← hcast, Nat.cast_zero]
  · ext; rw [← hcast]; simp [dlog3Nat]
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 281351 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp [dlog3Nat]
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 31261 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 14 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 844053 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 10420 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 3473 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]; norm_num
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 1 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 128 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 93783 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 4 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 1157 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 42 * cast_seventeen_eq_zero
  · ext; rw [← hcast]; simp only [dlog3Nat, Units.val_pow_eq_pow_val, coe_u3]
    linear_combination 385 * cast_seventeen_eq_zero

private lemma val_zmod17_of_lt (m : ℕ) (hm : m < 17) (x : ZMod 17) (hx : x = (m : ZMod 17)) :
    x.val = m := by
  rw [hx]
  exact ZMod.val_natCast_of_lt hm

lemma dlog3_lt (u : (ZMod 17)ˣ) : dlog3 u < 16 := by
  unfold dlog3
  have hlt : (u : ZMod 17).val < 17 := ZMod.val_lt (u : ZMod 17)
  set n : ℕ := (u : ZMod 17).val
  interval_cases n <;> simp [dlog3Nat]

lemma dlog3_u3_pow (k : ℕ) : dlog3 (u3 ^ k) = k % 16 := by
  have hk : k = 16 * (k / 16) + k % 16 := (Nat.div_add_mod k 16).symm
  conv_lhs => rw [hk, pow_add, pow_mul, u3_pow_sixteen, one_pow, one_mul]
  have hlt : k % 16 < 16 := Nat.mod_lt k (by omega)
  set r : ℕ := k % 16
  interval_cases r <;> unfold dlog3
  · rw [val_zmod17_of_lt 1 (by omega) _ (by simp)]; rfl
  · rw [val_zmod17_of_lt 3 (by omega) _ (by simp)]; rfl
  · rw [val_zmod17_of_lt 9 (by omega) _ (by simp; norm_num)]; rfl
  · rw [val_zmod17_of_lt 10 (by omega) _ (by simp; linear_combination 1 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 13 (by omega) _ (by simp; linear_combination 4 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 5 (by omega) _ (by simp; linear_combination 14 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 15 (by omega) _ (by simp; linear_combination 42 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 11 (by omega) _ (by simp; linear_combination 128 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 16 (by omega) _ (by simp; linear_combination 385 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 14 (by omega) _ (by simp; linear_combination 1157 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 8 (by omega) _ (by simp; linear_combination 3473 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 7 (by omega) _ (by simp; linear_combination 10420 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 4 (by omega) _ (by simp; linear_combination 31261 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 12 (by omega) _ (by simp; linear_combination 93783 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 2 (by omega) _ (by simp; linear_combination 281351 * cast_seventeen_eq_zero)]; rfl
  · rw [val_zmod17_of_lt 6 (by omega) _ (by simp; linear_combination 844053 * cast_seventeen_eq_zero)]; rfl

lemma dlog3_mul (u v : (ZMod 17)ˣ) : dlog3 (u * v) = (dlog3 u + dlog3 v) % 16 := by
  conv_lhs => rw [← u3_pow_dlog3 u, ← u3_pow_dlog3 v, ← pow_add]
  exact dlog3_u3_pow (dlog3 u + dlog3 v)

/-! ## The 7-Relation Generator Package for `SL₂(𝔽₁₇)` -/

/-- Three elements `(τ, σ, δ)` in a group `G` satisfying the seven Steinberg–Bruhat relations
of `SL₂(𝔽₁₇)` corresponding to `T = matT 1`, `S = matS`, and `D(3) = matD u3`. -/
structure SL2F17Generators (G : Type*) [Group G] where
  τ : G
  σ : G
  δ : G
  τ_pow : τ ^ 17 = 1
  δ_pow : δ ^ 16 = 1
  σ_sq : σ ^ 2 = δ ^ 8
  σ_conj_δ : σ * δ * σ⁻¹ = δ⁻¹
  δ_conj_τ : δ * τ * δ⁻¹ = τ ^ 9
  steinberg_one : σ * τ * σ = τ ^ 16 * σ * τ ^ 16
  steinberg_three : σ * τ ^ 3 * σ = τ ^ 11 * σ * δ * τ ^ 11

namespace SL2F17Generators

variable {G : Type*} [Group G] (P : SL2F17Generators G)

private lemma pow_mod_eq_pow {g : G} {m : ℕ} (hm : g ^ m = 1) (k : ℕ) :
    g ^ (k % m) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hm, one_pow, one_mul]

/-- Unipotent subgroup image `x ↦ τ ^ x.val` on `ℤ/17ℤ`. -/
def φT (x : ZMod 17) : G := P.τ ^ x.val

/-- Diagonal torus subgroup image `u ↦ δ ^ (dlog3 u)` on `(ℤ/17ℤ)ˣ`. -/
def φD (u : (ZMod 17)ˣ) : G := P.δ ^ dlog3 u

lemma φT_natCast (k : ℕ) : P.φT (k : ZMod 17) = P.τ ^ k := by
  unfold φT
  rw [ZMod.val_natCast]
  exact pow_mod_eq_pow P.τ_pow k

lemma φT_zero : P.φT 0 = 1 := by
  simpa using P.φT_natCast 0

lemma φT_one : P.φT 1 = P.τ := by
  simpa using P.φT_natCast 1

lemma φT_add (x y : ZMod 17) : P.φT (x + y) = P.φT x * P.φT y := by
  unfold φT
  rw [ZMod.val_add, pow_mod_eq_pow P.τ_pow, pow_add]

lemma φT_neg (x : ZMod 17) : P.φT (-x) = (P.φT x)⁻¹ := by
  apply mul_left_cancel (a := P.φT x)
  rw [mul_inv_cancel, ← P.φT_add, add_neg_cancel, P.φT_zero]

lemma φD_u3_pow (k : ℕ) : P.φD (u3 ^ k) = P.δ ^ k := by
  unfold φD
  rw [dlog3_u3_pow]
  exact pow_mod_eq_pow P.δ_pow k

lemma φD_one : P.φD 1 = 1 := by
  simpa using P.φD_u3_pow 0

lemma φD_u3 : P.φD u3 = P.δ := by
  simpa using P.φD_u3_pow 1

lemma φD_neg_one : P.φD (-1) = P.δ ^ 8 := by
  rw [← u3_pow_eight, P.φD_u3_pow]

lemma φD_mul (u v : (ZMod 17)ˣ) : P.φD (u * v) = P.φD u * P.φD v := by
  unfold φD
  rw [dlog3_mul, pow_mod_eq_pow P.δ_pow, pow_add]

lemma φD_inv (u : (ZMod 17)ˣ) : P.φD u⁻¹ = (P.φD u)⁻¹ := by
  apply mul_left_cancel (a := P.φD u)
  rw [mul_inv_cancel, ← P.φD_mul, mul_inv_cancel, P.φD_one]

lemma σ_mul_δ : P.σ * P.δ = P.δ⁻¹ * P.σ := by
  calc P.σ * P.δ = (P.σ * P.δ * P.σ⁻¹) * P.σ := by group
    _ = P.δ⁻¹ * P.σ := by rw [P.σ_conj_δ]

lemma σ_mul_δ_pow (k : ℕ) : P.σ * P.δ ^ k = (P.δ ^ k)⁻¹ * P.σ := by
  induction k with
  | zero => simp
  | succ n ih =>
    calc P.σ * P.δ ^ (n + 1) = (P.σ * P.δ ^ n) * P.δ := by rw [pow_succ, mul_assoc]
      _ = (P.δ ^ n)⁻¹ * (P.σ * P.δ) := by rw [ih, mul_assoc]
      _ = (P.δ ^ n)⁻¹ * (P.δ⁻¹ * P.σ) := by rw [P.σ_mul_δ]
      _ = (P.δ ^ (n + 1))⁻¹ * P.σ := by rw [pow_succ]; group

lemma σ_mul_φD (u : (ZMod 17)ˣ) : P.σ * P.φD u = P.φD u⁻¹ * P.σ := by
  rw [P.φD_inv]
  exact P.σ_mul_δ_pow (dlog3 u)

lemma φD_mul_σ (u : (ZMod 17)ˣ) : P.φD u * P.σ = P.σ * P.φD u⁻¹ := by
  have h := P.σ_mul_φD u⁻¹
  rw [inv_inv] at h
  exact h.symm

private lemma conj_pow_nat {g h : G} (n : ℕ) : g * h ^ n * g⁻¹ = (g * h * g⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc g * h ^ (k + 1) * g⁻¹ = (g * h ^ k * g⁻¹) * (g * h * g⁻¹) := by
          rw [pow_succ]
          group
      _ = (g * h * g⁻¹) ^ (k + 1) := by rw [ih, ← pow_succ]

lemma δ_conj_φT (x : ZMod 17) : P.δ * P.φT x * P.δ⁻¹ = P.φT (9 * x) := by
  have hx : x = ((x.val : ℕ) : ZMod 17) := (ZMod.natCast_zmod_val x).symm
  have h9x : (9 * x : ZMod 17) = (((9 * x.val : ℕ) : ZMod 17)) := by
    push_cast
    rw [← hx]
  rw [h9x, P.φT_natCast]
  unfold φT
  calc P.δ * P.τ ^ x.val * P.δ⁻¹ = (P.δ * P.τ * P.δ⁻¹) ^ x.val := conj_pow_nat x.val
    _ = (P.τ ^ 9) ^ x.val := by rw [P.δ_conj_τ]
    _ = P.τ ^ (9 * x.val) := by rw [← pow_mul]

lemma δ_pow_conj_φT (k : ℕ) (x : ZMod 17) :
    P.δ ^ k * P.φT x * (P.δ ^ k)⁻¹ = P.φT ((((u3 ^ k : (ZMod 17)ˣ) : ZMod 17)) ^ 2 * x) := by
  induction k with
  | zero => simp
  | succ n ih =>
    calc P.δ ^ (n + 1) * P.φT x * (P.δ ^ (n + 1))⁻¹
        = P.δ * (P.δ ^ n * P.φT x * (P.δ ^ n)⁻¹) * P.δ⁻¹ := by
            rw [pow_succ']
            group
      _ = P.δ * P.φT ((((u3 ^ n : (ZMod 17)ˣ) : ZMod 17)) ^ 2 * x) * P.δ⁻¹ := by rw [ih]
      _ = P.φT (9 * ((((u3 ^ n : (ZMod 17)ˣ) : ZMod 17)) ^ 2 * x)) := P.δ_conj_φT _
      _ = P.φT ((((u3 ^ (n + 1) : (ZMod 17)ˣ) : ZMod 17)) ^ 2 * x) := by
            congr 1
            simp only [pow_succ', Units.val_mul, Units.val_pow_eq_pow_val, coe_u3]
            ring

lemma φD_conj_φT (u : (ZMod 17)ˣ) (x : ZMod 17) :
    P.φD u * P.φT x * (P.φD u)⁻¹ = P.φT ((u : ZMod 17) ^ 2 * x) := by
  unfold φD
  rw [P.δ_pow_conj_φT (dlog3 u) x, u3_pow_dlog3 u]

lemma φD_mul_φT (u : (ZMod 17)ˣ) (x : ZMod 17) :
    P.φD u * P.φT x = P.φT ((u : ZMod 17) ^ 2 * x) * P.φD u := by
  calc P.φD u * P.φT x = (P.φD u * P.φT x * (P.φD u)⁻¹) * P.φD u := by group
    _ = P.φT ((u : ZMod 17) ^ 2 * x) * P.φD u := by rw [P.φD_conj_φT]

lemma φT_mul_φD (u : (ZMod 17)ˣ) (x : ZMod 17) :
    P.φT x * P.φD u = P.φD u * P.φT (((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) ^ 2 * x) := by
  rw [P.φD_mul_φT]
  congr 2
  have hu : (u : ZMod 17) * ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 1 := Units.mul_inv u
  calc x = 1 ^ 2 * x := by ring
    _ = ((u : ZMod 17) * ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17)) ^ 2 * x := by rw [hu]
    _ = (u : ZMod 17) ^ 2 * (((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) ^ 2 * x) := by ring

private lemma steinberg_step (w : (ZMod 17)ˣ)
    (hw : P.σ * P.φT (w : ZMod 17) * P.σ =
      P.φT (-((w⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * P.σ * P.φD w *
        P.φT (-((w⁻¹ : (ZMod 17)ˣ) : ZMod 17))) :
    P.σ * P.φT (((u3 ^ 2 * w : (ZMod 17)ˣ) : ZMod 17)) * P.σ =
      P.φT (-(((u3 ^ 2 * w)⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * P.σ * P.φD (u3 ^ 2 * w) *
        P.φT (-(((u3 ^ 2 * w)⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
  have h_inv_coe :
      (-(((u3 ^ 2 * w)⁻¹ : (ZMod 17)ˣ) : ZMod 17)) =
        (((u3⁻¹ : (ZMod 17)ˣ) : ZMod 17)) ^ 2 * (-((w⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
    simp only [sq, _root_.mul_inv_rev, Units.val_mul]
    ring
  have hL : P.σ * P.φD u3 = P.φD u3⁻¹ * P.σ := P.σ_mul_φD u3
  have hR' : (P.φD u3)⁻¹ * P.σ = P.σ * P.φD u3 := by
    rw [← P.φD_inv]
    simpa [inv_inv] using P.φD_mul_σ u3⁻¹
  have hmid : P.φD u3⁻¹ * P.σ * P.φD w * P.φD u3 = P.σ * P.φD (u3 ^ 2 * w) := by
    have h1 : P.φD u3⁻¹ * P.σ = P.σ * P.φD u3 := by
      simpa [inv_inv] using P.φD_mul_σ u3⁻¹
    have h2 : u3 * w * u3 = u3 ^ 2 * w := by
      rw [sq, mul_assoc, mul_comm w u3, ← mul_assoc]
    calc P.φD u3⁻¹ * P.σ * P.φD w * P.φD u3
        = P.σ * ((P.φD u3 * P.φD w) * P.φD u3) := by rw [h1]; group
      _ = P.σ * P.φD (u3 * w * u3) := by rw [← P.φD_mul, ← P.φD_mul]
      _ = P.σ * P.φD (u3 ^ 2 * w) := by rw [h2]
  calc P.σ * P.φT (((u3 ^ 2 * w : (ZMod 17)ˣ) : ZMod 17)) * P.σ
      = P.σ * P.φT ((u3 : ZMod 17) ^ 2 * (w : ZMod 17)) * P.σ := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    _ = P.σ * (P.φD u3 * P.φT (w : ZMod 17) * (P.φD u3)⁻¹) * P.σ := by
          rw [← P.φD_conj_φT]
    _ = (P.σ * P.φD u3) * P.φT (w : ZMod 17) * ((P.φD u3)⁻¹ * P.σ) := by group
    _ = P.φD u3⁻¹ * (P.σ * P.φT (w : ZMod 17) * P.σ) * P.φD u3 := by
          rw [hL, hR']
          group
    _ = (P.φD u3⁻¹ * P.φT (-((w⁻¹ : (ZMod 17)ˣ) : ZMod 17))) *
          (P.σ * P.φD w) * (P.φT (-((w⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * P.φD u3) := by
          rw [hw]
          group
    _ = P.φT (-(((u3 ^ 2 * w)⁻¹ : (ZMod 17)ˣ) : ZMod 17)) *
          (P.φD u3⁻¹ * P.σ * P.φD w * P.φD u3) *
          P.φT (-(((u3 ^ 2 * w)⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
          rw [P.φD_mul_φT u3⁻¹, P.φT_mul_φD u3, ← h_inv_coe]
          group
    _ = P.φT (-(((u3 ^ 2 * w)⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * P.σ * P.φD (u3 ^ 2 * w) *
          P.φT (-(((u3 ^ 2 * w)⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
          rw [hmid]
          group

lemma steinberg_unit (u : (ZMod 17)ˣ) :
    P.σ * P.φT (u : ZMod 17) * P.σ =
      P.φT (-((u⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * P.σ * P.φD u *
        P.φT (-((u⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
  have h_even : ∀ m : ℕ,
      P.σ * P.φT (((u3 ^ (2 * m) : (ZMod 17)ˣ) : ZMod 17)) * P.σ =
        P.φT (-(((u3 ^ (2 * m))⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * P.σ * P.φD (u3 ^ (2 * m)) *
          P.φT (-(((u3 ^ (2 * m))⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, Units.val_one, inv_one, P.φD_one, mul_one]
      have hm1 : (-1 : ZMod 17) = ((16 : ℕ) : ZMod 17) := by
        push_cast; linear_combination -cast_seventeen_eq_zero
      rw [P.φT_one, hm1, P.φT_natCast 16]
      exact P.steinberg_one
    | succ k ih =>
      have hpow : u3 ^ (2 * (k + 1)) = u3 ^ 2 * u3 ^ (2 * k) := by
        rw [Nat.mul_succ, add_comm, pow_add]
      rw [hpow]
      exact P.steinberg_step (u3 ^ (2 * k)) ih
  have h_odd : ∀ m : ℕ,
      P.σ * P.φT (((u3 ^ (2 * m + 1) : (ZMod 17)ˣ) : ZMod 17)) * P.σ =
        P.φT (-(((u3 ^ (2 * m + 1))⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * P.σ * P.φD (u3 ^ (2 * m + 1)) *
          P.φT (-(((u3 ^ (2 * m + 1))⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.mul_zero, zero_add, pow_one, coe_u3, coe_u3_inv, P.φD_u3]
      have h3 : (3 : ZMod 17) = ((3 : ℕ) : ZMod 17) := by norm_num
      have hm6 : (-6 : ZMod 17) = ((11 : ℕ) : ZMod 17) := by
        push_cast; linear_combination -cast_seventeen_eq_zero
      rw [h3, P.φT_natCast 3, hm6, P.φT_natCast 11]
      exact P.steinberg_three
    | succ k ih =>
      have hpow : u3 ^ (2 * (k + 1) + 1) = u3 ^ 2 * u3 ^ (2 * k + 1) := by
        have hk : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
        rw [hk, pow_add]
      rw [hpow]
      exact P.steinberg_step (u3 ^ (2 * k + 1)) ih
  rw [← u3_pow_dlog3 u]
  rcases Nat.even_or_odd' (dlog3 u) with ⟨m, hm | hm⟩
  · rw [hm]; exact h_even m
  · rw [hm]; exact h_odd m

/-! ## Bruhat Normal Form Map and Multiplicativity on `SL₂(𝔽₁₇)` -/

/-- Explicit Bruhat normal-form evaluation map `SL₂(𝔽₁₇) → G` attached to `(τ, σ, δ)`. -/
noncomputable def toFun (A : SL2F17) : G :=
  if hc : (A : Mat2F17) 1 0 = 0 then
    have had : (A : Mat2F17) 0 0 * (A : Mat2F17) 1 1 = 1 := by
      have hd := sl2_det A
      rw [hc, mul_zero, sub_zero] at hd
      exact hd
    P.φD (Units.mk0 ((A : Mat2F17) 0 0) (left_ne_zero_of_mul_eq_one had)) *
      P.φT (((A : Mat2F17) 0 0)⁻¹ * (A : Mat2F17) 0 1)
  else
    P.φT ((A : Mat2F17) 0 0 * ((A : Mat2F17) 1 0)⁻¹) * P.σ *
      P.φD (Units.mk0 ((A : Mat2F17) 1 0) hc) *
      P.φT (((A : Mat2F17) 1 0)⁻¹ * (A : Mat2F17) 1 1)

lemma toFun_of_c_eq_zero {A : SL2F17} (hc : (A : Mat2F17) 1 0 = 0)
    (ha : (A : Mat2F17) 0 0 ≠ 0) :
    P.toFun A =
      P.φD (Units.mk0 ((A : Mat2F17) 0 0) ha) *
        P.φT (((A : Mat2F17) 0 0)⁻¹ * (A : Mat2F17) 0 1) := by
  simp only [toFun, hc, ↓reduceDIte]

lemma toFun_of_c_ne_zero {A : SL2F17} (hc : (A : Mat2F17) 1 0 ≠ 0) :
    P.toFun A =
      P.φT ((A : Mat2F17) 0 0 * ((A : Mat2F17) 1 0)⁻¹) * P.σ *
        P.φD (Units.mk0 ((A : Mat2F17) 1 0) hc) *
        P.φT (((A : Mat2F17) 1 0)⁻¹ * (A : Mat2F17) 1 1) := by
  simp only [toFun, hc, ↓reduceDIte]

lemma toFun_one : P.toFun 1 = 1 := by
  have hc : ((1 : SL2F17) : Mat2F17) 1 0 = 0 := by simp
  have ha : ((1 : SL2F17) : Mat2F17) 0 0 ≠ 0 := by simp
  rw [P.toFun_of_c_eq_zero hc ha]
  have hu : Units.mk0 (((1 : SL2F17) : Mat2F17) 0 0) ha = 1 := by ext; simp
  have ht : (((1 : SL2F17) : Mat2F17) 0 0)⁻¹ * ((1 : SL2F17) : Mat2F17) 0 1 = 0 := by simp
  rw [hu, ht, P.φD_one, P.φT_zero, mul_one]

lemma toFun_matT_mul (x : ZMod 17) (Y : SL2F17) :
    P.toFun (matT x * Y) = P.φT x * P.toFun Y := by
  let a : ZMod 17 := (Y : Mat2F17) 0 0
  let b : ZMod 17 := (Y : Mat2F17) 0 1
  let c : ZMod 17 := (Y : Mat2F17) 1 0
  let d : ZMod 17 := (Y : Mat2F17) 1 1
  have had : a * d - b * c = 1 := sl2_det Y
  have h00 : ((matT x * Y : SL2F17) : Mat2F17) 0 0 = a + x * c := by
    simp [a, c, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : ((matT x * Y : SL2F17) : Mat2F17) 0 1 = b + x * d := by
    simp [b, d, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((matT x * Y : SL2F17) : Mat2F17) 1 0 = c := by
    simp [c, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((matT x * Y : SL2F17) : Mat2F17) 1 1 = d := by
    simp [d, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hc : c = 0
  · have had0 : a * d = 1 := by rw [hc, mul_zero, sub_zero] at had; exact had
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had0
    have hc' : ((matT x * Y : SL2F17) : Mat2F17) 1 0 = 0 := by rw [h10, hc]
    have ha' : ((matT x * Y : SL2F17) : Mat2F17) 0 0 ≠ 0 := by
      rw [h00, hc, mul_zero, add_zero]; exact ha
    rw [P.toFun_of_c_eq_zero hc' ha', P.toFun_of_c_eq_zero hc ha]
    have hu : Units.mk0 (((matT x * Y : SL2F17) : Mat2F17) 0 0) ha' = Units.mk0 a ha := by
      ext; simp [h00, hc]
    have hd_eq : d = a⁻¹ := by
      apply mul_left_cancel₀ ha
      rw [had0, mul_inv_cancel₀ ha]
    have h_arg : (((matT x * Y : SL2F17) : Mat2F17) 0 0)⁻¹ *
        ((matT x * Y : SL2F17) : Mat2F17) 0 1 =
        (((Units.mk0 a ha)⁻¹ : (ZMod 17)ˣ) : ZMod 17) ^ 2 * x + a⁻¹ * b := by
      rw [h00, h01, hc, mul_zero, add_zero, hd_eq, Units.val_inv_eq_inv_val, Units.val_mk0]
      ring
    rw [hu, h_arg, P.φT_add, ← mul_assoc, ← P.φT_mul_φD]
    dsimp only [a, b]
    group
  · have hc' : ((matT x * Y : SL2F17) : Mat2F17) 1 0 ≠ 0 := by rw [h10]; exact hc
    rw [P.toFun_of_c_ne_zero hc', P.toFun_of_c_ne_zero hc]
    have hu : Units.mk0 (((matT x * Y : SL2F17) : Mat2F17) 1 0) hc' = Units.mk0 c hc := by
      ext; exact h10
    have h_arg : ((matT x * Y : SL2F17) : Mat2F17) 0 0 *
        (((matT x * Y : SL2F17) : Mat2F17) 1 0)⁻¹ = x + a * c⁻¹ := by
      rw [h00, h10]
      calc (a + x * c) * c⁻¹ = a * c⁻¹ + x * (c * c⁻¹) := by ring
        _ = x + a * c⁻¹ := by rw [mul_inv_cancel₀ hc, mul_one, add_comm]
    rw [hu, h_arg, h10, h11, P.φT_add]
    dsimp only [a, c, d]
    group

lemma toFun_matD_mul (u : (ZMod 17)ˣ) (Y : SL2F17) :
    P.toFun (matD u * Y) = P.φD u * P.toFun Y := by
  let a : ZMod 17 := (Y : Mat2F17) 0 0
  let b : ZMod 17 := (Y : Mat2F17) 0 1
  let c : ZMod 17 := (Y : Mat2F17) 1 0
  let d : ZMod 17 := (Y : Mat2F17) 1 1
  have had : a * d - b * c = 1 := sl2_det Y
  have h00 : ((matD u * Y : SL2F17) : Mat2F17) 0 0 = (u : ZMod 17) * a := by
    simp only [a, coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  have h01 : ((matD u * Y : SL2F17) : Mat2F17) 0 1 = (u : ZMod 17) * b := by
    simp only [b, coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  have h10 : ((matD u * Y : SL2F17) : Mat2F17) 1 0 = ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) * c := by
    simp only [c, coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
  have h11 : ((matD u * Y : SL2F17) : Mat2F17) 1 1 = ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) * d := by
    simp only [d, coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
  by_cases hc : c = 0
  · have had0 : a * d = 1 := by rw [hc, mul_zero, sub_zero] at had; exact had
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had0
    have hc' : ((matD u * Y : SL2F17) : Mat2F17) 1 0 = 0 := by rw [h10, hc, mul_zero]
    have ha' : ((matD u * Y : SL2F17) : Mat2F17) 0 0 ≠ 0 := by
      rw [h00]; exact mul_ne_zero u.ne_zero ha
    rw [P.toFun_of_c_eq_zero hc' ha', P.toFun_of_c_eq_zero hc ha]
    have hu_eq : Units.mk0 (((matD u * Y : SL2F17) : Mat2F17) 0 0) ha' = u * Units.mk0 a ha := by
      ext; simp only [h00, Units.val_mk0, Units.val_mul]
    have h_arg : (((matD u * Y : SL2F17) : Mat2F17) 0 0)⁻¹ *
        ((matD u * Y : SL2F17) : Mat2F17) 0 1 = a⁻¹ * b := by
      rw [h00, h01, _root_.mul_inv_rev]
      calc a⁻¹ * (u : ZMod 17)⁻¹ * ((u : ZMod 17) * b)
          = a⁻¹ * ((u : ZMod 17)⁻¹ * (u : ZMod 17)) * b := by ring
        _ = a⁻¹ * 1 * b := by rw [inv_mul_cancel₀ u.ne_zero]
        _ = a⁻¹ * b := by ring
    rw [hu_eq, h_arg, P.φD_mul, mul_assoc]
  · have hc' : ((matD u * Y : SL2F17) : Mat2F17) 1 0 ≠ 0 := by
      rw [h10]; exact mul_ne_zero u⁻¹.ne_zero hc
    rw [P.toFun_of_c_ne_zero hc', P.toFun_of_c_ne_zero hc]
    have hu_eq : Units.mk0 (((matD u * Y : SL2F17) : Mat2F17) 1 0) hc' = u⁻¹ * Units.mk0 c hc := by
      ext; simp only [h10, Units.val_mk0, Units.val_mul]
    have hu_inv : (((u⁻¹ : (ZMod 17)ˣ) : ZMod 17))⁻¹ = (u : ZMod 17) := by
      rw [Units.val_inv_eq_inv_val, inv_inv]
    have h_arg1 : ((matD u * Y : SL2F17) : Mat2F17) 0 0 *
        (((matD u * Y : SL2F17) : Mat2F17) 1 0)⁻¹ = (u : ZMod 17) ^ 2 * (a * c⁻¹) := by
      rw [h00, h10, _root_.mul_inv_rev, hu_inv]
      ring
    have h_arg2 : (((matD u * Y : SL2F17) : Mat2F17) 1 0)⁻¹ *
        ((matD u * Y : SL2F17) : Mat2F17) 1 1 = c⁻¹ * d := by
      rw [h10, h11, _root_.mul_inv_rev]
      calc c⁻¹ * ((((u⁻¹ : (ZMod 17)ˣ) : ZMod 17))⁻¹) * ((((u⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * d)
          = c⁻¹ * ((((u⁻¹ : (ZMod 17)ˣ) : ZMod 17))⁻¹ * (((u⁻¹ : (ZMod 17)ˣ) : ZMod 17))) * d := by
              ring
        _ = c⁻¹ * 1 * d := by rw [inv_mul_cancel₀ u⁻¹.ne_zero]
        _ = c⁻¹ * d := by ring
    rw [hu_eq, h_arg1, h_arg2, P.φD_mul]
    dsimp only [a, c, d]
    calc P.φT ((u : ZMod 17) ^ 2 * ((Y : Mat2F17) 0 0 * ((Y : Mat2F17) 1 0)⁻¹)) * P.σ *
            (P.φD u⁻¹ * P.φD (Units.mk0 ((Y : Mat2F17) 1 0) hc)) *
            P.φT (((Y : Mat2F17) 1 0)⁻¹ * (Y : Mat2F17) 1 1)
        = P.φT ((u : ZMod 17) ^ 2 * ((Y : Mat2F17) 0 0 * ((Y : Mat2F17) 1 0)⁻¹)) *
            (P.σ * P.φD u⁻¹) * P.φD (Units.mk0 ((Y : Mat2F17) 1 0) hc) *
            P.φT (((Y : Mat2F17) 1 0)⁻¹ * (Y : Mat2F17) 1 1) := by group
      _ = (P.φT ((u : ZMod 17) ^ 2 * ((Y : Mat2F17) 0 0 * ((Y : Mat2F17) 1 0)⁻¹)) * P.φD u) *
            P.σ * P.φD (Units.mk0 ((Y : Mat2F17) 1 0) hc) *
            P.φT (((Y : Mat2F17) 1 0)⁻¹ * (Y : Mat2F17) 1 1) := by
            rw [P.σ_mul_φD u⁻¹, inv_inv]
            group
      _ = P.φD u * (P.φT ((Y : Mat2F17) 0 0 * ((Y : Mat2F17) 1 0)⁻¹) * P.σ *
            P.φD (Units.mk0 ((Y : Mat2F17) 1 0) hc) *
            P.φT (((Y : Mat2F17) 1 0)⁻¹ * (Y : Mat2F17) 1 1)) := by
            rw [← P.φD_mul_φT]
            group

lemma toFun_matS_mul (Y : SL2F17) :
    P.toFun (matS * Y) = P.σ * P.toFun Y := by
  let a : ZMod 17 := (Y : Mat2F17) 0 0
  let b : ZMod 17 := (Y : Mat2F17) 0 1
  let c : ZMod 17 := (Y : Mat2F17) 1 0
  let d : ZMod 17 := (Y : Mat2F17) 1 1
  have had : a * d - b * c = 1 := sl2_det Y
  have h00 : ((matS * Y : SL2F17) : Mat2F17) 0 0 = -c := by
    simp [c, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : ((matS * Y : SL2F17) : Mat2F17) 0 1 = -d := by
    simp [d, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((matS * Y : SL2F17) : Mat2F17) 1 0 = a := by
    simp [a, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((matS * Y : SL2F17) : Mat2F17) 1 1 = b := by
    simp [b, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hc : c = 0
  · have had0 : a * d = 1 := by rw [hc, mul_zero, sub_zero] at had; exact had
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had0
    have hc' : ((matS * Y : SL2F17) : Mat2F17) 1 0 ≠ 0 := by rw [h10]; exact ha
    rw [P.toFun_of_c_ne_zero hc', P.toFun_of_c_eq_zero hc ha]
    have hu : Units.mk0 (((matS * Y : SL2F17) : Mat2F17) 1 0) hc' = Units.mk0 a ha := by
      ext; exact h10
    have h_arg1 : ((matS * Y : SL2F17) : Mat2F17) 0 0 *
        (((matS * Y : SL2F17) : Mat2F17) 1 0)⁻¹ = 0 := by
      rw [h00, hc, neg_zero, zero_mul]
    rw [hu, h_arg1, h10, h11, P.φT_zero, one_mul, mul_assoc]
  · by_cases ha : a = 0
    · have hc_neg : -c ≠ 0 := neg_ne_zero.mpr hc
      have hc' : ((matS * Y : SL2F17) : Mat2F17) 1 0 = 0 := by rw [h10, ha]
      have ha' : ((matS * Y : SL2F17) : Mat2F17) 0 0 ≠ 0 := by rw [h00]; exact hc_neg
      rw [P.toFun_of_c_eq_zero hc' ha', P.toFun_of_c_ne_zero hc]
      have hu : Units.mk0 (((matS * Y : SL2F17) : Mat2F17) 0 0) ha' = -Units.mk0 c hc := by
        ext; simp [h00]
      have h_arg1 : (Y : Mat2F17) 0 0 * ((Y : Mat2F17) 1 0)⁻¹ = 0 := by
        change a * c⁻¹ = 0; rw [ha, zero_mul]
      have h_arg2 : (((matS * Y : SL2F17) : Mat2F17) 0 0)⁻¹ *
          ((matS * Y : SL2F17) : Mat2F17) 0 1 = c⁻¹ * d := by
        rw [h00, h01, inv_neg, neg_mul_neg]
      have h_neg_u : -Units.mk0 c hc = (-1 : (ZMod 17)ˣ) * Units.mk0 c hc := by ext; simp
      rw [hu, h_neg_u, h_arg1, h_arg2, P.φT_zero, one_mul, P.φD_mul, P.φD_neg_one, ← P.σ_sq, sq]
      dsimp only [c, d]
      group
    · have hc' : ((matS * Y : SL2F17) : Mat2F17) 1 0 ≠ 0 := by rw [h10]; exact ha
      rw [P.toFun_of_c_ne_zero hc', P.toFun_of_c_ne_zero hc]
      let ua : (ZMod 17)ˣ := Units.mk0 a ha
      let uc : (ZMod 17)ˣ := Units.mk0 c hc
      let uw : (ZMod 17)ˣ := ua * uc⁻¹
      have hu_a : Units.mk0 (((matS * Y : SL2F17) : Mat2F17) 1 0) hc' = uw * uc := by
        ext
        simp only [h10, uw, ua, uc, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        exact (inv_mul_cancel_right₀ hc a).symm
      have hw_coe : (uw : ZMod 17) = a * c⁻¹ := by
        simp [uw, ua, uc, Units.val_inv_eq_inv_val]
      have hwinv_coe : -(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17)) = -c * a⁻¹ := by
        simp only [uw, ua, uc, _root_.mul_inv_rev, inv_inv, Units.val_mul,
          Units.val_inv_eq_inv_val, Units.val_mk0]
        ring
      have hab : a⁻¹ * b = -a⁻¹ * c⁻¹ + c⁻¹ * d := by
        apply mul_right_cancel₀ hc
        calc (a⁻¹ * b) * c = a⁻¹ * (b * c) := by ring
          _ = a⁻¹ * (a * d - 1) := by congr 1; linear_combination -had
          _ = (a⁻¹ * a) * d - a⁻¹ := by ring
          _ = d - a⁻¹ := by rw [inv_mul_cancel₀ ha, one_mul]
          _ = -a⁻¹ * (c⁻¹ * c) + (c⁻¹ * c) * d := by rw [inv_mul_cancel₀ hc]; ring
          _ = (-a⁻¹ * c⁻¹ + c⁻¹ * d) * c := by ring
      have huc_inv_sq :
          (((uc⁻¹ : (ZMod 17)ˣ) : ZMod 17)) ^ 2 * (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17))) =
            -a⁻¹ * c⁻¹ := by
        rw [hwinv_coe]
        simp only [uc, Units.val_inv_eq_inv_val, Units.val_mk0]
        calc c⁻¹ ^ 2 * (-c * a⁻¹) = -a⁻¹ * c⁻¹ * (c * c⁻¹) := by ring
          _ = -a⁻¹ * c⁻¹ := by rw [mul_inv_cancel₀ hc, mul_one]
      have h00_mul : ((matS * Y : SL2F17) : Mat2F17) 0 0 *
          (((matS * Y : SL2F17) : Mat2F17) 1 0)⁻¹ = -(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
        rw [h00, h10, hwinv_coe]
      have h11_mul : (((matS * Y : SL2F17) : Mat2F17) 1 0)⁻¹ *
          ((matS * Y : SL2F17) : Mat2F17) 1 1 = -a⁻¹ * c⁻¹ + c⁻¹ * d := by
        rw [h10, h11, hab]
      rw [hu_a, h00_mul, h11_mul, P.φT_add, P.φD_mul]
      change P.φT (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17))) * P.σ * (P.φD uw * P.φD uc) *
          (P.φT (-a⁻¹ * c⁻¹) * P.φT (c⁻¹ * d)) =
        P.σ * (P.φT (a * c⁻¹) * P.σ * P.φD uc * P.φT (c⁻¹ * d))
      rw [← hw_coe, ← huc_inv_sq]
      calc P.φT (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17))) * P.σ * (P.φD uw * P.φD uc) *
              (P.φT ((((uc⁻¹ : (ZMod 17)ˣ) : ZMod 17)) ^ 2 *
                (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17)))) * P.φT (c⁻¹ * d))
          = P.φT (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17))) * P.σ * P.φD uw *
              (P.φD uc * P.φT ((((uc⁻¹ : (ZMod 17)ˣ) : ZMod 17)) ^ 2 *
                (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17))))) * P.φT (c⁻¹ * d) := by group
        _ = (P.φT (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17))) * P.σ * P.φD uw *
              P.φT (-(((uw⁻¹ : (ZMod 17)ˣ) : ZMod 17)))) * P.φD uc * P.φT (c⁻¹ * d) := by
              rw [← P.φT_mul_φD uc]
              group
        _ = (P.σ * P.φT (uw : ZMod 17) * P.σ) * P.φD uc * P.φT (c⁻¹ * d) := by
              rw [P.steinberg_unit uw]
        _ = P.σ * (P.φT (uw : ZMod 17) * P.σ * P.φD uc * P.φT (c⁻¹ * d)) := by group

private lemma bruhat_decomp_c_eq_zero {X : SL2F17} (hc : (X : Mat2F17) 1 0 = 0)
    (ha : (X : Mat2F17) 0 0 ≠ 0) :
    X = matD (Units.mk0 ((X : Mat2F17) 0 0) ha) *
      matT (((X : Mat2F17) 0 0)⁻¹ * (X : Mat2F17) 0 1) := by
  have had : (X : Mat2F17) 0 0 * (X : Mat2F17) 1 1 = 1 := by
    have hd := sl2_det X
    rw [hc, mul_zero, sub_zero] at hd
    exact hd
  apply sl2_ext
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [coe_mul, coe_matD, coe_matT, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0,
      zero_mul, add_zero]
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · simp [hc, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [coe_mul, coe_matD, coe_matT, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_inv_eq_inv_val, Units.val_mk0, zero_mul, zero_add, mul_one]
    apply mul_left_cancel₀ ha
    rw [had, mul_inv_cancel₀ ha]

private lemma bruhat_decomp_c_ne_zero {X : SL2F17} (hc : (X : Mat2F17) 1 0 ≠ 0) :
    X = matT ((X : Mat2F17) 0 0 * ((X : Mat2F17) 1 0)⁻¹) *
      (matS * (matD (Units.mk0 ((X : Mat2F17) 1 0) hc) *
        matT (((X : Mat2F17) 1 0)⁻¹ * (X : Mat2F17) 1 1))) := by
  have had := sl2_det X
  apply sl2_ext
  · simp only [coe_mul, coe_matT, coe_matS, coe_matD, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    exact (inv_mul_cancel_right₀ hc ((X : Mat2F17) 0 0)).symm
  · simp only [coe_mul, coe_matT, coe_matS, coe_matD, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_inv_eq_inv_val, Units.val_mk0,
      zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul]
    apply mul_right_cancel₀ hc
    calc (X : Mat2F17) 0 1 * (X : Mat2F17) 1 0
        = (X : Mat2F17) 0 0 * (X : Mat2F17) 1 1 - 1 := by linear_combination -had
      _ = ((X : Mat2F17) 0 0 * (((X : Mat2F17) 1 0)⁻¹ * (X : Mat2F17) 1 0) *
            (X : Mat2F17) 1 1 - 1) * (((X : Mat2F17) 1 0)⁻¹ * (X : Mat2F17) 1 0) := by
            rw [inv_mul_cancel₀ hc, mul_one, mul_one]
      _ = (-((X : Mat2F17) 1 0)⁻¹ + (X : Mat2F17) 0 0 * ((X : Mat2F17) 1 0)⁻¹ *
            ((X : Mat2F17) 1 0 * (((X : Mat2F17) 1 0)⁻¹ * (X : Mat2F17) 1 1))) *
            (X : Mat2F17) 1 0 := by ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [coe_mul, coe_matT, coe_matS, coe_matD, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0,
      zero_mul, add_zero, zero_add, one_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- The group homomorphism `SL₂(𝔽₁₇) →* G` induced by a 7-relation generator package. -/
noncomputable def mkHom : SL2F17 →* G where
  toFun := P.toFun
  map_one' := P.toFun_one
  map_mul' X Y := by
    by_cases hc : (X : Mat2F17) 1 0 = 0
    · have had : (X : Mat2F17) 0 0 * (X : Mat2F17) 1 1 = 1 := by
        have hd := sl2_det X
        rw [hc, mul_zero, sub_zero] at hd
        exact hd
      have ha : (X : Mat2F17) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
      conv_lhs => rw [bruhat_decomp_c_eq_zero hc ha, mul_assoc]
      rw [P.toFun_matD_mul, P.toFun_matT_mul, P.toFun_of_c_eq_zero hc ha, mul_assoc]
    · conv_lhs => rw [bruhat_decomp_c_ne_zero hc, mul_assoc, mul_assoc, mul_assoc]
      rw [P.toFun_matT_mul, P.toFun_matS_mul, P.toFun_matD_mul, P.toFun_matT_mul,
        P.toFun_of_c_ne_zero hc]
      group

@[simp] lemma mkHom_matT (x : ZMod 17) : P.mkHom (matT x) = P.φT x := by
  change P.toFun (matT x) = P.φT x
  rw [← mul_one (matT x), P.toFun_matT_mul, P.toFun_one, mul_one]

@[simp] lemma mkHom_matT_one : P.mkHom (matT 1) = P.τ := by
  rw [P.mkHom_matT, P.φT_one]

@[simp] lemma mkHom_matS : P.mkHom matS = P.σ := by
  change P.toFun matS = P.σ
  rw [← mul_one matS, P.toFun_matS_mul, P.toFun_one, mul_one]

@[simp] lemma mkHom_matD (u : (ZMod 17)ˣ) : P.mkHom (matD u) = P.φD u := by
  change P.toFun (matD u) = P.φD u
  rw [← mul_one (matD u), P.toFun_matD_mul, P.toFun_one, mul_one]

@[simp] lemma mkHom_matD_u3 : P.mkHom (matD u3) = P.δ := by
  rw [P.mkHom_matD, P.φD_u3]

lemma mkHom_neg_one : P.mkHom (-1 : SL2F17) = P.δ ^ 8 := by
  rw [← matD_neg_one, P.mkHom_matD, P.φD_neg_one]

end SL2F17Generators

end TruthMines.Results.InverseGaloisOverQ
