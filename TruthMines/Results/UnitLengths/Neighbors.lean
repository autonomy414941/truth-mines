module

public import TruthMines.Results.UnitLengths.Affine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A nontrivial translation graph forces affine symmetries

For a set of steps D take the sum of the forward differences along D.
If the first moment vanishes we use its kernel. Otherwise we allow
a constant output. Both spaces contain the coordinate function.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] (D : Finset (ZMod p))

def jump (u : ZMod p → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ d ∈ D, (u (x+d) - u x)

def harmonic : Flag p where
  mem u := ∃ c : ZMod p, ∀ x, jump D u x = c * ∑ d ∈ D, d
  const c := ⟨0,fun _ => by simp [jump]⟩
  sub := by
    rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a-b, fun x => ?_⟩
    rw [sub_mul, ← ha x, ← hb x]
    unfold jump
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  smul c := by
    rintro u ⟨a,ha⟩
    refine ⟨c*a, fun x => ?_⟩
    rw [mul_assoc, ← ha x]
    simp only [jump, mul_sub, Finset.mul_sum]
  shift := by
    rintro u ⟨a,ha⟩
    refine ⟨a, fun x => ?_⟩
    rw [← ha (x+1)]
    exact Finset.sum_congr rfl fun _ _ => by dsimp; rw [add_right_comm]

lemma jump_affine (h0 : 0 ∉ D) (hne : D.Nonempty) (hD : 2*D.card < p)
    (f : Equiv.Perm (ZMod p))
    (hf : ∀ x y, f y - f x ∈ D ↔ y - x ∈ D) :
    ∃ a b, ∀ x, f x = a*x + b := by
  have preserve : ∀ u, (harmonic D).mem u → (harmonic D).mem (u ∘ f) := by
    rintro u ⟨c,hc⟩
    refine ⟨c,fun x => ?_⟩
    rw [← hc (f x)]
    refine Finset.sum_bij (fun d _ => f (x+d) - f x) ?_ ?_ ?_ ?_
    · intro d hd
      rwa [hf, add_sub_cancel_left]
    · intro d _ e _ h
      exact add_left_cancel (f.injective (sub_left_inj.mp h))
    · intro d hd
      let y := f.symm (f x + d)
      have hy : f y - f x = d := by simp [y]
      exact ⟨y - x, (hf x y).mp (hy.symm ▸ hd), by simpa using hy⟩
    · intro d _
      simp
  have hX : (harmonic D).mem id := ⟨1,fun x => by simp [jump]⟩
  have hk := Finset.card_pos.mpr hne
  by_cases hm : (∑ d ∈ D, d) = 0
  · let Q := ∏ d ∈ D, (X - C d)
    refine (harmonic D).affine hX Q ?_ ?_ f preserve
    · rintro ⟨c,hc⟩
      have hh := hc 0
      have he : ∀ d ∈ D, values Q (0+d) = 0 := by
        intro d hd
        rw [zero_add, values, show Q = _ from rfl, eval_prod]
        exact Finset.prod_eq_zero hd (by simp)
      have hn : values Q 0 ≠ 0 := by
        simp only [values,Q,eval_prod,eval_sub,eval_X,eval_C,zero_sub]
        exact Finset.prod_ne_zero_iff.mpr fun d hd => neg_ne_zero.mpr (by rintro rfl; exact h0 hd)
      have hd : (D.card : ZMod p) ≠ 0 := fun h =>
        Nat.not_dvd_of_pos_of_lt hk (by omega : D.card < p) ((ZMod.natCast_eq_zero_iff _ _).mp h)
      rw [jump, Finset.sum_sub_distrib, Finset.sum_eq_zero he, Finset.sum_const,
        nsmul_eq_mul, hm, mul_zero, sub_eq_zero] at hh
      exact mul_ne_zero hd hn hh.symm
    · rw [show Q.natDegree = D.card from natDegree_finsetProd_X_sub_C_eq_card D id]
      omega
  · refine (harmonic D).affine hX (X^2) ?_ (by rw [natDegree_X_pow]; omega) f preserve
    rintro ⟨c,hc⟩
    have hh := congrArg₂ (· - ·) (hc 1) (hc 0)
    rw [sub_self,jump,jump,← Finset.sum_sub_distrib] at hh
    have ht : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 from fun h =>
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p)
          ((ZMod.natCast_eq_zero_iff _ _).mp h))
    apply mul_ne_zero ht hm
    rw [Finset.mul_sum, ← hh]
    exact Finset.sum_congr rfl fun _ _ => by simp only [values, eval_pow, eval_X]; ring

end TruthMines.Results.UnitLengths
