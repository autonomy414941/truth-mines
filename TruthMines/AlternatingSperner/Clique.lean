module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fin.Tuple.Basic

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.AlternatingSperner


/-! Transitive clique number of a directed OR power, as in
Csonka and Simonyi, Definitions 8 and 9. -/

variable {V : Type} {D : V → V → Prop} {d e : ℕ}

def TransitiveCode (D : V → V → Prop) (d n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I) (w : I → Fin d → V),
    Fintype.card I = n ∧ ∀ i j, i < j → ∃ t, D (w i t) (w j t)

def transitiveNumber (D : V → V → Prop) (d : ℕ) : ℕ :=
  sSup {n | TransitiveCode D d n}

theorem singleton_code [Nonempty V] (D : V → V → Prop) (d : ℕ) :
    TransitiveCode D d 1 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ => Classical.arbitrary V, by simp, ?_⟩
  intro i j h
  exact (h.ne (Subsingleton.elim _ _)).elim

theorem TransitiveCode.append {m n : ℕ} (a : TransitiveCode D d m) (b : TransitiveCode D e n) :
    TransitiveCode D (d+e) (m*n) := by
  obtain ⟨I, fI, lI, u, hu, ha⟩ := a
  obtain ⟨J, fJ, lJ, v, hv, hb⟩ := b
  refine ⟨I ×ₗ J, inferInstance, inferInstance, fun z =>
    Fin.addCases (u (ofLex z).1) (v (ofLex z).2), ?_, ?_⟩
  · rw [Fintype.card_lex, Fintype.card_prod, hu, hv]
  · intro i j h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨_,h⟩
    · obtain ⟨t, ht⟩ := ha _ _ h
      exact ⟨Fin.castAdd e t, by simpa using ht⟩
    · obtain ⟨t, ht⟩ := hb _ _ h
      exact ⟨Fin.natAdd d t, by simpa using ht⟩

variable [Fintype V]

private theorem bounded (hd : ∀ v, ¬ D v v) (d : ℕ) :
    ∀ n, TransitiveCode D d n → n ≤ Fintype.card V ^ d := by
  rintro n ⟨I, fI, lI, w, rfl, hw⟩
  have hn {i j : I} (h : i < j) : w i ≠ w j := by
    obtain ⟨t, ht⟩ := hw _ _ h
    intro he
    rw [he] at ht
    exact hd _ ht
  have hi : Function.Injective w := by
    intro i j he
    exact le_antisymm (le_of_not_gt (fun h => hn h he.symm))
      (le_of_not_gt (fun h => hn h he))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective w hi

theorem TransitiveCode.le {n : ℕ} (hc : TransitiveCode D d n) (hd : ∀ v, ¬ D v v) :
    n ≤ transitiveNumber D d :=
  le_csSup (s := {n | TransitiveCode D d n}) ⟨_, fun n h => bounded hd d n h⟩ hc

variable [Nonempty V]

theorem maximum (hd : ∀ v, ¬ D v v) (d : ℕ) :
    TransitiveCode D d (transitiveNumber D d) :=
  Nat.sSup_mem (s := {n | TransitiveCode D d n}) ⟨1, singleton_code D d⟩
    ⟨_, fun n h => bounded hd d n h⟩

theorem number_pos (hd : ∀ v, ¬ D v v) (d : ℕ) : 0 < transitiveNumber D d :=
  (singleton_code D d).le hd

theorem number_le (hd : ∀ v, ¬ D v v) (d : ℕ) :
    transitiveNumber D d ≤ Fintype.card V ^ d :=
  bounded hd d _ (maximum hd d)

theorem supermultiplicative (hd : ∀ v, ¬ D v v) (d e : ℕ) :
    transitiveNumber D d * transitiveNumber D e ≤ transitiveNumber D (d+e) :=
  ((maximum hd d).append (maximum hd e)).le hd

end TruthMines.AlternatingSperner
