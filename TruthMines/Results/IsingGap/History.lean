module

public import TruthMines.Results.IsingGap.Paths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parity and path certificates

If the spins agree across each marked edge, toggling its two endpoints
does not change a spin product. A singleton obtainable from x must
therefore lie in the same component of marked edges as x. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [DecidableEq V]

def Compatible (E : History V) (x : V) (S : Finset V) : Prop :=
  ∀ z : State V, (∀ a b, (a, b) ∈ E → z a = z b) → word S z = spin x z

variable {E : History V} {x y : V} {S : Finset V}

theorem Compatible.toggle (h : Compatible E x S) (i j : V) :
    Compatible (insert (i, j) E) x (S ∆ {i} ∆ {j}) := by
  intro z hz
  have he : spin i z = spin j z := by simp [spin, hz i j (mem_insert_self ..)]
  simp [word_toggle, he, mul_assoc, h z (fun a b hab => hz a b (mem_insert_of_mem hab))]

private def reach (E : History V) (A : Finset V) :=
  Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ linked E a b)

private theorem leave {R : Finset V} (h : reach E (insert x R) x y) :
    y = x ∨ ∃ z ∈ R, linked E x z ∧ reach E R z y := by
  unfold reach at *
  induction h with
  | refl => exact Or.inl rfl
  | @tail a b _ hab ih =>
    by_cases h : b = x
    · exact Or.inl h
    have hb := (mem_insert.mp hab.2.1).resolve_left h
    by_cases h' : a = x
    · subst a
      exact Or.inr ⟨b, hb, hab.2.2, .refl⟩
    obtain ⟨z, hz, he, hr⟩ := ih.resolve_left h'
    exact Or.inr ⟨z, hz, he, hr.tail ⟨(mem_insert.mp hab.1).resolve_left h', hb, hab.2.2⟩⟩

private theorem affordable {J : Bonds V} {w : V → ℝ}
    (hJ : Ferromagnetic J) (hw : ∀ i, 0 < w i) {n : ℕ} {R : Finset V}
    (hn : R.card ≤ n) (h : reach E (insert x R) x y) :
    w y ≤ paths J w E n R x := by
  induction n generalizing R x with
  | zero =>
    rcases leave h with rfl | ⟨z, hz, _⟩
    · exact le_rfl
    · exact (not_lt_of_ge hn (card_pos.mpr ⟨z, hz⟩)).elim
  | succ n ih =>
    rcases leave h with rfl | ⟨z, hz, he, hr⟩
    · exact paths_lower hJ hw ..
    have hc : (R.erase z).card ≤ n := by rw [card_erase_of_mem hz]; omega
    rw [← insert_erase hz] at hr
    refine (ih hc hr).trans ?_
    rw [paths]
    refine le_trans ?_ (le_add_of_nonneg_left (hw x).le)
    refine le_trans ?_ (single_le_sum (f := fun a =>
      factor J E x a * paths J w E n (R.erase a) a)
      (fun a _ => mul_nonneg (factor_lower hJ ..) (paths_pos hJ hw ..).le) hz)
    exact le_mul_of_one_le_left (paths_pos hJ hw ..).le (factor_marked hJ he)

variable [Fintype V]

omit [DecidableEq V] in
private theorem reaches (h : Compatible E x {y}) : reach E univ x y := by
  let z : State V := fun a => decide (reach E univ x a)
  have he (a b : V) (hab : (a, b) ∈ E) : z a = z b := by
    have hh : reach E univ x a ↔ reach E univ x b :=
      ⟨fun ha => Relation.ReflTransGen.tail ha ⟨mem_univ _, mem_univ _, Or.inl hab⟩,
       fun hb => Relation.ReflTransGen.tail hb ⟨mem_univ _, mem_univ _, Or.inr hab⟩⟩
    simp [z, hh]
  have hr : reach E univ x x := .refl
  by_contra hn
  have hh := h z he
  norm_num [z, spin, hn, hr] at hh

def cost (J : Bonds V) (w : V → ℝ) (E : History V) (x : V) :=
  paths J w E (Fintype.card V) (univ.erase x) x

theorem Compatible.singleton {J : Bonds V} {w : V → ℝ}
    (h : Compatible E x {y}) (hJ : Ferromagnetic J) (hw : ∀ i, 0 < w i) :
    w y ≤ cost J w E x := by
  apply affordable hJ hw (card_le_univ _)
  rw [insert_erase (mem_univ _)]
  exact reaches h

end TruthMines.Results.IsingGap
