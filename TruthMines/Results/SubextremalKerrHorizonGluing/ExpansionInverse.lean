module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionScalar

/-!
# Reciprocal factors and their higher derivative codes
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Finset
namespace Scalar

lemma inverse_derivative {f g : A} (h : f*g = 1) (n : ℕ) :
    higher (n+1) f =
      -(∑ i ∈ range (n+1), ((n+1).choose i:A) * higher i f * higher (n+1-i) g) * f := by
  have he := leibniz (n+1) f g
  rw [h, higher_shift, D_one, higher_vanish, sum_range_succ, Nat.choose_self,
    Nat.cast_one, one_mul, Nat.sub_self, higher_zero] at he
  linear_combination -f * he - (higher (n+1) f)*h

def inverseCode (c : Code) (p : ℕ → Code) : ℕ → ℕ → Code
  | _, 0 => c
  | 0, _+1 => 0
  | d+1, n+1 => -(total (fun i => chooseScale (n+1) i (inverseCode c p d i) *
      p (n+1-i)) (n+1)) * c

lemma inverse_represents (e : Data) {x : A} {a : Code} (p : Scalar)
    (h : x*p.val e = 1) (hx : Code.represents e x a) (d n : ℕ) (hn : n ≤ d) :
    Code.represents e (higher n x) (inverseCode a p.code d n) := by
  induction d generalizing n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact hx
  | succ d ih =>
    cases n with
    | zero => exact hx
    | succ n =>
      rw [inverse_derivative h, inverseCode]
      exact (code_sum _ (fun i hi =>
        (match_choose (ih i (by omega)) _ _).mul (p.valid e _))).neg.mul hx

def inverse (p : Scalar) (x : Data → A) (i : Slot)
    (hv : ∀ e, p.val e = factors e i) (hx : ∀ e, x e * p.val e = 1) : Scalar where
  val := x
  code n := inverseCode (.reciprocal i) p.code n n
  valid e n := inverse_represents e p (hx e)
    (.inverse i (by rw [← hv]; exact hx _)) n n le_rfl

def inverseConst (x : Data → A) (i : Slot) (hx : ∀ e, x e * factors e i = 1)
    (hd : ∀ e, D (x e) = 0) : Scalar :=
  const x (.reciprocal i) (fun e => .inverse i (hx e)) hd

def half := inverseConst (fun _ => C (2:ℂ)⁻¹) 0
  (fun _ => by
    change C (2:ℂ)⁻¹ * 2 = 1
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one])
  (fun _ => D_C _)

def third := inverseConst (fun _ => C (3:ℂ)⁻¹) 1
  (fun _ => by
    change C (3:ℂ)⁻¹ * 3 = 1
    rw [← map_ofNat C 3, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one])
  (fun _ => D_C _)

def invH := inverseConst (fun e => C (h e.b)⁻¹) 2
  (fun e => by
    change C (h e.b)⁻¹ * (1+C e.b*C e.b) = 1
    rw [show 1+C e.b*C e.b = C (h e.b) by simp [h_eq, pow_two], ← map_mul,
      inv_mul_cancel₀ (h_ne _), map_one])
  (fun _ => D_C _)

def invGap := inverseConst (fun e => C ((1-e.b^2 : ℝ) : ℂ)⁻¹) 3
  (fun e => by
    let d := ((1-e.b^2 : ℝ) : ℂ)
    have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith [(abs_lt.mp e.sub).1,
      (abs_lt.mp e.sub).2])
    change C d⁻¹ * (1-C e.b*C e.b) = 1
    rw [show 1-C e.b*C e.b = C d by simp [d, pow_two], ← map_mul,
      inv_mul_cancel₀ hd, map_one])
  (fun _ => D_C _)

def radialInv := inverse (1-latitude*latitude) (fun _ => invR) 4
  (fun e => by change (1-latitude*latitude).val e = radial; simp [radial])
  (fun e => by
    simp only [val_sub, val_one, val_mul, val_lat]
    exact (mul_comm _ radial).trans (recip_cancel radial_ne))

def plusInv := inverse (1+imaginary*spinVar*latitude) (fun e => invT e.b) 5
  (fun e => by change _ = T e.b; simp [T, spin])
  (fun e => by
    simp only [val_add, val_one, val_mul, val_lat, val_i, val_spin]
    rw [← map_mul, mul_comm]
    exact recip_cancel (T_ne e.b))

def minusInv := inverse (1+imaginary*(-spinVar)*latitude) (fun e => invT (-e.b)) 6
  (fun e => by change _ = T (-e.b); simp [T, spin]; ring)
  (fun e => by
    simp only [val_add, val_one, val_mul, val_neg, val_lat, val_i, val_spin]
    rw [← map_neg, ← Complex.ofReal_neg, ← map_mul, mul_comm]
    exact recip_cancel (T_ne (-e.b)))

end Scalar

end TruthMines.SubextremalKerrHorizonGluing.Expansion
