module

public import TruthMines.FregeLowerBounds.ActiveSubformula
public import Mathlib.Tactic.Linarith

/-!
# The quadratic size lower bound for Frege proofs of negation towers

For any basis containing a negation connective `¬` and any tautology `T`, the towers
`¬¬ ⋯ ¬ T` with `2n` negations are tautologies of size `|T| + 2n` all of whose `2n + 1` suffixes
`¬ʲ T` are essential. By the active-subformula bound, every proof `π` of the tower in a Frege
system `F` has at least `(2n + 1) / c_F` lines and at least `2n² / c_F` symbols
(`FregeSystem.quadratic_lower_bound`), where `c_F` is the total symbol size of the rules of `F`.

This is the classical `Ω(n)` line / `Ω(n²)` symbol bound for unrestricted Frege systems
(Krajíček, *Bounded Arithmetic, Propositional Logic and Complexity Theory*, §4.4; Buss, *Some
remarks on lengths of propositional proofs*, 1995). No better bound is known.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-- A connective applied to a constant family of arguments; for a unary connective `o` this is
`o A`. -/
def Formula.un (o : B.Op) (A : Formula B) : Formula B := .app o fun _ => A

/-- The tower `o (o (⋯ (o T)))` with `n` applications of `o`. -/
def tower (o : B.Op) (T : Formula B) (n : ℕ) : Formula B := (Formula.un o)^[n] T

theorem tower_succ (o : B.Op) (T : Formula B) (n : ℕ) :
    tower o T (n + 1) = Formula.un o (tower o T n) :=
  Function.iterate_succ_apply' _ _ _

theorem Formula.size_un (o : B.Op) (h1 : B.arity o = 1) (A : Formula B) :
    (Formula.un o A).size = A.size + 1 := by
  simp [Formula.un, Formula.size, h1, add_comm]

theorem size_tower (o : B.Op) (h1 : B.arity o = 1) (T : Formula B) (n : ℕ) :
    (tower o T n).size = T.size + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower_succ, Formula.size_un o h1, ih, add_assoc]

theorem eval_tower (o : B.Op) (hneg : ∀ b : Bool, B.interp o (fun _ => b) = !b)
    (T : Formula B) (n : ℕ) (v : ℕ → Bool) :
    (tower o T n).eval v = (not)^[n] (T.eval v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower_succ, Function.iterate_succ_apply', ← ih, ← hneg]
    rfl

theorem tower_injective (o : B.Op) (h1 : B.arity o = 1) (T : Formula B) :
    Function.Injective (tower o T) := fun a b h => by
  have := congrArg Formula.size h
  rw [size_tower o h1, size_tower o h1] at this
  exact Nat.add_left_cancel this

/-- Abstracting the suffix `oʲ T` of the tower `o^(j+d) T` leaves the tower `oᵈ q`. -/
theorem repl_tower (o : B.Op) (h1 : B.arity o = 1) (T : Formula B) (q j d : ℕ) :
    (tower o T (j + d)).repl (tower o T j) q = tower o (.var q) d := by
  induction d with
  | zero => exact Formula.repl_self _ _
  | succ d ih =>
    have hne : Formula.app o (fun _ => tower o T (j + d)) ≠ tower o T j := fun h => by
      have := congrArg Formula.size h
      have h2 : (Formula.app o fun _ => tower o T (j + d)).size = (tower o T (j + d)).size + 1 :=
        Formula.size_un o h1 _
      rw [h2, size_tower o h1, size_tower o h1] at this
      omega
    rw [← add_assoc, tower_succ, tower_succ]
    change (Formula.app o fun _ => tower o T (j + d)).repl _ q = _
    rw [Formula.repl_app_of_ne q hne]
    simp only [ih]
    rfl

private theorem exists_iterate_not_eq_false (m : ℕ) : ∃ b : Bool, (not)^[m] b = false := by
  induction m with
  | zero => exact ⟨false, rfl⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨!b, by rw [Function.iterate_succ_apply, Bool.not_not, hb]⟩

private theorem iterate_not_two_mul (n : ℕ) (b : Bool) : (not)^[2 * n] b = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (not)^[2 * n + 1 + 1] b = b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Bool.not_not]

theorem not_tautology_tower_var (o : B.Op) (hneg : ∀ b : Bool, B.interp o (fun _ => b) = !b)
    (q m : ℕ) : ¬ (tower o (.var q : Formula B) m).Tautology := fun h => by
  obtain ⟨b, hb⟩ := exists_iterate_not_eq_false m
  have := h fun _ => b
  rw [eval_tower o hneg] at this
  simp [Formula.eval, hb] at this

theorem tautology_tower_even (o : B.Op) (hneg : ∀ b : Bool, B.interp o (fun _ => b) = !b)
    {T : Formula B} (hT : T.Tautology) (n : ℕ) : (tower o T (2 * n)).Tautology := fun v => by
  rw [eval_tower o hneg, iterate_not_two_mul]
  exact hT v

private theorem sq_le_two_mul_sum_range (c m : ℕ) :
    m * m ≤ 2 * ((List.range m).map fun j => c + j).sum + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    nlinarith [ih]

/-- **The quadratic lower bound** (Krajíček; Buss). Let `F` be a Frege system over a basis with a
negation connective `o`, and let `T` be a tautology. The tower `τₙ = o^(2n) T` is a tautology of
size `|T| + 2n`, and every `F`-proof `π` of `τₙ` satisfies
`2n + 1 ≤ c_F · (number of lines)` and `2n² ≤ c_F · (number of symbols)`,
where `c_F = ruleWeight F.rules`. -/
theorem FregeSystem.quadratic_lower_bound (F : FregeSystem B) (o : B.Op) (h1 : B.arity o = 1)
    (hneg : ∀ b : Bool, B.interp o (fun _ => b) = !b) (T : Formula B) (hT : T.Tautology)
    (n : ℕ) :
    (tower o T (2 * n)).Tautology ∧ (tower o T (2 * n)).size = T.size + 2 * n ∧
      ∀ π, F.Proves π (tower o T (2 * n)) →
        2 * n + 1 ≤ ruleWeight F.rules * π.length ∧
          2 * n ^ 2 ≤ ruleWeight F.rules * proofSize π := by
  refine ⟨tautology_tower_even o hneg hT n, size_tower o h1 T _, fun π hπ => ?_⟩
  have hE : ((List.range (2 * n + 1)).map (tower o T)).Nodup :=
    List.nodup_range.map (tower_injective o h1 T)
  have hess : ∀ σ ∈ (List.range (2 * n + 1)).map (tower o T),
      ¬ ((tower o T (2 * n)).repl σ 0).Tautology := by
    intro σ hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hσ
    have hj' : j ≤ 2 * n := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj'
    rw [hd, repl_tower o h1]
    exact not_tautology_tower_var o hneg 0 d
  obtain ⟨hlen, hsum⟩ := F.essential_bound hπ 0 _ hE hess
  refine ⟨by simpa using hlen, le_trans ?_ hsum⟩
  have hmap : ((List.range (2 * n + 1)).map (tower o T)).map Formula.size =
      (List.range (2 * n + 1)).map fun j => T.size + j := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => size_tower o h1 T j
  rw [hmap]
  have := sq_le_two_mul_sum_range T.size (2 * n + 1)
  nlinarith [this]

end TruthMines.FregeLowerBounds
