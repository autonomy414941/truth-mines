module

public import TruthMines.IsingGap.Marking
public import TruthMines.IsingGap.History
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extending the site weights

The bound on the sum of all possible toggles at a site is uniform
in the degree. Take the least path potential over compatible histories,
capped at the largest site weight. The cap supplies a finite value
even for supports that cannot be reached from any singleton. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Controlled (J : Bonds V) (W : Weight V) : Prop where
  pos : ∀ S, 0 < W S
  toggle : ∀ (S : Finset V) (i : V),
    (∑ j, strength J i j * W (S ∆ {i} ∆ {j})) ≤ 1 / 17 * W S

/-- A fixed bound on the maximum row sum of the influence parameters. -/
def Weak (J : Bonds V) : Prop := ∀ i, ∑ j, strength J i j ≤ 1 / 1024

variable {J : Bonds V} {w : V → ℝ} {W : Weight V}

theorem Controlled.nonneg (h : Controlled J W) (S : Finset V) : 0 ≤ W S := (h.pos S).le

theorem Controlled.translate (h : Controlled J W) (j : V) :
    Controlled J (fun S => W (S ∆ {j}) / W {j}) := by
  refine ⟨fun S => div_pos (h.pos _) (h.pos _), ?_⟩
  intro S k
  simp only [symmDiff_right_comm (S ∆ {k}) _ {j}, symmDiff_right_comm S {k} {j},
    div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.toggle _ _) (inv_nonneg.mpr (h.pos _).le)

theorem flat_controlled (h : Weak J) : Controlled J (fun _ => 1) := by
  refine ⟨fun _ => one_pos, fun S i => ?_⟩
  simp only [mul_one]
  linarith [h i]

theorem extend_weight [Nonempty V] (hJ : Ferromagnetic J) (h : Weak J)
    (hw : ∀ i, 0 < w i) (hflow : ∀ i, (∑ j, strength J i j * w j) ≤ 1 / 128 * w i) :
    ∃ B, Controlled J B ∧ ∀ i, w i ≤ B {i} ∧ B {i} ≤ 7 / 5 * w i := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ w univ_nonempty
  let choices (S : Finset V) : Finset ℝ := insert (w m)
    ((univ.filter (fun p : History V × V => Compatible p.1 p.2 S)).image
      (fun p => cost J w p.1 p.2))
  have hn (S : Finset V) : (choices S).Nonempty := insert_nonempty _ _
  let B : Weight V := fun S => (choices S).min' (hn S)
  have he (S : Finset V) :
      B S = w m ∨ ∃ E x, Compatible E x S ∧ B S = cost J w E x := by
    rcases mem_insert.mp (min'_mem _ (hn S)) with hh | hh
    · exact Or.inl hh
    obtain ⟨⟨E, x⟩, ha, hb⟩ := mem_image.mp hh
    exact Or.inr ⟨E, x, (mem_filter.mp ha).2, hb.symm⟩
  have hc {E : History V} {x : V} {S : Finset V} (ha : Compatible E x S) :
      B S ≤ cost J w E x :=
    min'_le (choices S) _ (mem_insert_of_mem (mem_image.mpr
      ⟨(E, x), mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩))
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro S
    rcases he S with hS | ⟨E, x, _, hS⟩ <;> rw [hS]
    · exact hw m
    · exact paths_pos hJ hw ..
  · intro S i
    rcases he S with hS | ⟨E, x, ha, hS⟩
    · rw [hS]
      have hb (T : Finset V) : B T ≤ w m := min'_le (choices T) _ (mem_insert_self ..)
      have hh := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
        (hb (S ∆ {i} ∆ {j})) (hJ.strength_nonneg i j))
      rw [← sum_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [h i]) (hw m).le)
    · rw [hS]
      exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (hc (ha.toggle i j)) (hJ.strength_nonneg i j))).trans
        (paths_mark hJ hw (h i) E _ (notMem_erase x univ))
  · intro i
    constructor
    · rcases he {i} with hS | ⟨E, x, ha, hS⟩ <;> rw [hS]
      · exact hm i (mem_univ i)
      · exact ha.singleton hJ hw
    · have ha : Compatible ∅ i {i} := by intro z _; simp
      exact (hc ha).trans (paths_empty hJ hw hflow ..)

end TruthMines.IsingGap
