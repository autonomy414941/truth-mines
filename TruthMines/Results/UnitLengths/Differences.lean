module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Low degree flags in prime characteristic

The translate by one lowers the degree by exactly one on taking
differences, up to the characteristic. A space invariant under this
translation contains the full polynomial flag up to any degree it sees.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def values (P : (ZMod p)[X]) : ZMod p → ZMod p := fun x => eval x P

lemma cancel_leading {n : ℕ} {P Q : (ZMod p)[X]}
    (hP : P.natDegree ≤ n + 1) (hQ : Q.natDegree ≤ n + 1)
    (h : P.coeff (n + 1) = Q.coeff (n + 1)) :
    (P - Q).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub, sub_eq_zero]
  rcases Nat.eq_or_lt_of_le hi with he | ht
  · exact he ▸ h
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt ht),
      coeff_eq_zero_of_natDegree_lt (hQ.trans_lt ht)]

lemma difference_degree (P : (ZMod p)[X]) {n : ℕ}
    (hd : P.natDegree = n + 1) (hlt : n + 1 < p) :
    (taylor 1 P - P).natDegree = n := by
  refine le_antisymm (cancel_leading (by rw [natDegree_taylor, hd]) hd.le ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [← hd, coeff_taylor_natDegree, leadingCoeff]
  have h : (hasseDeriv n P).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P n).trans (by omega)
  rw [coeff_sub, taylor_coeff, eq_X_add_C_of_natDegree_le_one h, eval_add, eval_mul,
    eval_C, eval_C, eval_X, hasseDeriv_coeff, hasseDeriv_coeff, Nat.add_comm 1,
    Nat.choose_succ_self_right, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    mul_one, add_sub_cancel_right]
  refine mul_ne_zero (fun he => (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
    ((ZMod.natCast_eq_zero_iff _ _).mp he)) ?_
  rw [← hd]
  exact leadingCoeff_ne_zero.mpr (fun he => by simp [he] at hd)

structure Flag (p : ℕ) [Fact p.Prime] where
  mem : (ZMod p → ZMod p) → Prop
  const (c) : mem (fun _ => c)
  sub {u v} : mem u → mem v → mem (fun x => u x - v x)
  smul (c) {u} : mem u → mem (fun x => c * u x)
  shift {u} : mem u → mem (fun x => u (x+1))

namespace Flag

theorem lower (W : Flag p) {n : ℕ} (h : n < p) {P : (ZMod p)[X]}
    (hd : P.natDegree = n) (hP : W.mem (values P)) {Q : (ZMod p)[X]}
    (hQ : Q.natDegree ≤ n) : W.mem (values Q) := by
  induction n generalizing P Q with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)]
    unfold values
    simpa using W.const (Q.coeff 0)
  | succ n ih =>
    have step {R : (ZMod p)[X]} (hr : R.natDegree ≤ n) : W.mem (values R) := by
      refine ih (by omega) (difference_degree P hd h) ?_ hr
      unfold values
      simpa only [values, eval_sub, taylor_eval] using W.sub (W.shift hP) hP
    let a := Q.coeff (n + 1) / P.coeff (n + 1)
    have hne : P.coeff (n + 1) ≠ 0 := by
      rw [← hd]
      exact leadingCoeff_ne_zero.mpr (fun he => by simp [he] at hd)
    have hr : (C a * P - Q).natDegree ≤ n := by
      refine cancel_leading ((natDegree_C_mul_le a P).trans hd.le) hQ ?_
      rw [coeff_C_mul]
      exact div_mul_cancel₀ _ hne
    have H := W.sub (W.smul a hP) (step hr)
    unfold values
    simpa only [values, eval_sub, eval_mul, eval_C, sub_sub_cancel] using H

end Flag
end TruthMines.Results.UnitLengths
