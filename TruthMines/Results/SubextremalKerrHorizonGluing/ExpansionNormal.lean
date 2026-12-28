module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionModels
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeElementary

/-!
# The two recurrences needed by the inverse metric and the lapse
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Values Finset

namespace Jet

def invStep (a : SJ) (s : Scalar) : ℕ → ℕ → Scalar
  | _, 0 => s
  | 0, _+1 => 0
  | d+1, n+1 => -total (fun i => timesNat ((n+1).choose i)
    (invStep a s d i * a.atOrder (n+1-i))) (n+1) * s

def inverse (a : SJ) (s : Scalar) : SJ := ⟨fun n => some (invStep a s n n)⟩

def expStep (a : SJ) : ℕ → ℕ → Scalar
  | _, 0 => 1
  | 0, _+1 => 0
  | d+1, n+1 => total (fun i => timesNat (n.choose i)
      (expStep a d i * a.atOrder (n-i+1))) (n+1)

def exponential (a : SJ) : SJ := ⟨fun n => some (expStep a n n)⟩

end Jet

namespace Models
variable {e : Data} {a : SJ} {p : ModeJet.Profile}

lemma invStep (ha : Models e a p) {s : Scalar}
    (hs : ∀ z : inside, ev z (s.val e) = (p 0 z)⁻¹) (d n : ℕ) (hn : n ≤ d) (z : inside) :
    ev z (get e (Jet.invStep a s d n)) = ModeJet.reciprocal p n z := by
  induction d generalizing n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [ModeJet.reciprocal]; exact hs z
  | succ d ih =>
    cases n with
    | zero => rw [ModeJet.reciprocal]; exact hs z
    | succ n =>
      rw [Jet.invStep, ModeJet.reciprocal, Compatible.product_val, neg_val, map_mul,
        map_neg, eval_total, ← Fin.sum_univ_eq_sum_range, get_scalar e s, hs, div_eq_mul_inv]
      congr 2
      refine sum_congr rfl fun i _ => ?_
      simp only [eval_scale, Compatible.product_val, map_mul, ih _ (by omega : i.val ≤ d),
        mul_assoc]
      rw [ha]

lemma inverse (ha : Models e a p) {s : Scalar}
    (hs : ∀ z : inside, ev z (s.val e) = (p 0 z)⁻¹) :
    Models e (a.inverse s) (ModeJet.reciprocal p) :=
  fun n z => ha.invStep hs n n le_rfl z

lemma expStep (ha : Models e a p) (h : ∀ z : inside, p 0 z = 0)
    (d n : ℕ) (hn : n ≤ d) (z : inside) :
    ev z (get e (Jet.expStep a d n)) = ModeJet.exponential p n z := by
  induction d generalizing n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [ModeJet.exponential, h, Complex.exp_zero]; exact map_one (ev z)
  | succ d ih =>
    cases n with
    | zero => rw [ModeJet.exponential, h, Complex.exp_zero]; exact map_one (ev z)
    | succ n =>
      rw [Jet.expStep, ModeJet.exponential, eval_total, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      simp only [eval_scale, Compatible.product_val, map_mul, ih _ (by omega : i.val ≤ d),
        mul_assoc]
      rw [ha]

lemma exponential (ha : Models e a p) (h : ∀ z : inside, p 0 z = 0) :
    Models e a.exponential (ModeJet.exponential p) :=
  fun n z => ha.expStep h n n le_rfl z

end Models

end TruthMines.SubextremalKerrHorizonGluing.Expansion
