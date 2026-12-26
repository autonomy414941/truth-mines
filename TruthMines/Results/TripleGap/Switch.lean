module

public import TruthMines.Results.TripleGap.Moment
public import TruthMines.Results.TripleGap.Quadrature

/-!
# Changing a single suffix phase and modulating by a sign
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {a b : ℕ}

def toggle (k : Fin b) (p : Probe a b) : Probe a b :=
  (p.1, fun l ↦ if l = k then !(p.2 l) else p.2 l)

def turn (k : Fin b) (p : Probe a b) : ℂ :=
  if p.2 k then -Complex.I else Complex.I

theorem toggle_twice (k : Fin b) : Involutive (toggle (a := a) k) := by
  intro p
  refine Prod.ext rfl ?_
  funext l
  by_cases h : l = k <;> simp [toggle, h]

theorem turn_wave (f : A → Word a) (g : A → Word b) (p : Probe a b)
    (k : Fin b) (x : A) :
    wave f g (toggle k p) x = if g x k then turn k p * wave f g p x else wave f g p x := by
  have he (v : Word b) : spinChar v (toggle k p).2 =
      turn k p ^ (v k).toNat * spinChar v p.2 := by
    unfold spinChar
    rw [← mul_prod_erase _ _ (mem_univ k),
      ← mul_prod_erase _ (fun i ↦ rotor (p.2 i) ^ (v i).toNat) (mem_univ k)]
    have hh : ∏ i ∈ univ.erase k, rotor ((toggle k p).2 i) ^ (v i).toNat =
        ∏ i ∈ univ.erase k, rotor (p.2 i) ^ (v i).toNat := by
      apply prod_congr rfl
      intro i hi
      simp only [toggle, ite_eq_right (mem_erase.mp hi).1]
    rw [hh]
    have hx : rotor ((toggle k p).2 k) = turn k p * rotor (p.2 k) := by
      simpa only [toggle, turn, ite_true] using rotor_step (p.2 k)
    rw [hx, mul_pow, mul_assoc]
  rw [wave,wave,he]
  change char (f x) p.1 * _ = _
  cases g x k <;> simp [mul_left_comm]

def parity (d : Bool) : ℝ := if d then -1 else 1

variable [Fintype A]

def shifted (f : A → Word a) (g : A → Word b) (k : Fin b) (p : Probe a b) :=
  ∑ x, (parity (g x k) : ℂ) * wave f g p x

theorem toggle_compare (f : A → Word a) (g : A → Word b) (k : Fin b) (p : Probe a b) :
    (3-4*r)*(‖signal f g p‖^4 + ‖signal f g (toggle k p)‖^4) ≤
    (3+4*r)*(‖shifted f g k p‖^4 + ‖shifted f g k (toggle k p)‖^4) := by
  let u := ∑ x, if g x k then (0:ℂ) else wave f g p x
  let v := ∑ x, if g x k then wave f g p x else (0:ℂ)
  have he : signal f g p = u+v ∧ signal f g (toggle k p) = u+turn k p*v ∧
      shifted f g k p = u-v ∧ shifted f g k (toggle k p) = u-turn k p*v := by
    simp only [signal, shifted, u,v,mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
      turn_wave]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro x _ <;> cases g x k <;> simp [parity]
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2]
  exact perpendicular_sign (p.2 k) u v

theorem parity_bound (f : A → Word a) (g : A → Word b) (k : Fin b) :
    (3-4*r) * Q f g ≤
      (3+4*r) * ∑ u ∈ hits 2 f, (∏ i, parity (g (u i) k)) * value g u := by
  apply le_of_mul_le_mul_left _ (size_pos a b)
  rw [mul_left_comm, fourth, mul_left_comm (size a b), marked_sum f g (fun x ↦ parity (g x k))]
  have hh (h : Probe a b → ℂ) : ∑ p, ‖h (toggle k p)‖^4 = ∑ p, ‖h p‖^4 :=
    Equiv.sum_comp ((toggle_twice k).toPerm) (fun p ↦ ‖h p‖^4)
  have he := sum_le_sum (s := univ) (fun p _ ↦ toggle_compare f g k p)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, hh, hh] at he
  unfold shifted at he
  linarith

end TruthMines.Results.TripleGap
