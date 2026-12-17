module

public import TruthMines.FractionalSpectrum.Pentagon
public import TruthMines.CapacityLift.Route
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum

/-! The basic nonattainment example: a pentagon joined to one vertex
in distinguishability notation (disjoint union in confusability notation). -/

@[expose] public noncomputable section

open scoped Classical
open Finset Real SimpleGraph TruthMines.FractionalSpectrum
namespace TruthMines.CapacityLift

namespace Wheel

abbrev Point := Option Site

def graph : SimpleGraph Point where
  Adj
    | none, none => False
    | some _, none | none, some _ => True
    | some i, some j => Near i j
  symm.symm x y := by
    cases x <;> cases y <;> try exact id
    exact Or.symm
  loopless.irrefl x := by
    cases x with
    | none => exact id
    | some i => exact fun e => near_ne i i e rfl

def label : Point → Bool := Option.isSome

theorem sep : Separates graph label := by
  intro x y he
  cases x <;> cases y <;> first | exact True.intro | exact (he rfl).elim

def size (a : Bool) : ℝ := if a then √5 else 1

def Msg : Bool → Type
  | false => Unit
  | true => Site

instance msgFinite (a : Bool) : Fintype (Msg a) := by
  cases a <;> unfold Msg <;> infer_instance
instance msgInhabited (a : Bool) : Nonempty (Msg a) := by
  cases a <;> unfold Msg <;> infer_instance

def inner : ∀ a, Msg a → Fin 2 → Point
  | false, _, _ => none
  | true, x, i => some (if i = 0 then x else 2*(show Site from x))

theorem labels : ∀ a x i, label (inner a x i) = a := by
  intro a x i
  cases a <;> rfl

theorem code (a : Bool) : IsCode graph (inner a) := by
  cases a
  · intro x y ne
    exact (ne (Subsingleton.elim (α := Unit) _ _)).elim
  · intro x y ne
    have e : ∀ i j : Site, i ≠ j → Near i j ∨ Near (2*i) (2*j) := by decide
    rcases e x y ne with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem ge_one (a : Bool) : 1 ≤ size a := by
  cases a
  · exact le_rfl
  change 1 ≤ √5
  nlinarith [sqrt_nonneg 5, sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem count_msg (a : Bool) : (Fintype.card (Msg a) : ℝ) = size a ^ 2 := by
  cases a
  · change (Fintype.card Unit : ℝ) = 1^2
    norm_num
  · change (Fintype.card (Fin 5) : ℝ) = (√5)^2
    norm_num

theorem sum_size : (∑ a, size a) = 1 + √5 := by
  rw [Fintype.sum_bool,add_comm]
  rfl

theorem power (n : ℕ) : ∃ a b : ℕ, 0 < b ∧
    (1+√5)^(n+1) = a + b*√5 := by
  induction n with
  | zero => exact ⟨1,1,by decide,by norm_num⟩
  | succ n ih =>
    obtain ⟨a,b,hb,h⟩ := ih
    refine ⟨a+5*b,a+b,by omega,?_⟩
    rw [pow_succ,h]
    push_cast
    linear_combination (b:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

theorem no_integer (n : ℕ) (hn : 0 < n) (m : ℕ) : (1+√5)^n ≠ (m : ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a,b,hb,h⟩ := power k
  rw [h]
  have irr : Irrational (√5) := by
    simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide)
  exact ((irr.natCast_mul hb.ne').natCast_add a).ne_nat m

end Wheel

end TruthMines.CapacityLift
