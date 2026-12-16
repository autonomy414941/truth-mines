import TruthMines.CernyCubicResetBound.AutomataAndCorank
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Attaching a path to a distinguished position

A and B permute positions, with B fixing the distinguished position
`none`. Replace that position by a path of k steps traversed by B.
A sends all its points except the absorbing endpoint back to the same
ordinary position.
-/

open Finset Function TruthMines.CernyCubicResetBound

namespace TruthMines.BinarySinkReset

structure Body (X : Type) extends Automaton (Option X) Bool where
  inj : ∀ b, Injective (fun x => step x b)
  fixed : step none true = none
  fourth : ∀ x, step (step (step (step x true) true) true) true = x

abbrev State (X : Type) (k : ℕ) := X ⊕ Fin (k+1)

def bs (j : ℕ) := List.replicate j true

@[simp] lemma bs_zero : bs 0 = [] := rfl
@[simp] lemma bs_length (j : ℕ) : (bs j).length = j := List.length_replicate ..

lemma bs_add (i j : ℕ) : bs (i+j) = bs i ++ bs j := List.replicate_add ..

variable {X : Type} {k : ℕ}

def home (k : ℕ) : Option X → State X k
  | none => .inr 0
  | some x => .inl x

def level (i : ℕ) (h : i ≤ k) : State X k := .inr ⟨i,by omega⟩

def sink (X : Type) (k : ℕ) : State X k := level k le_rfl

namespace Body

variable (G : Body X)

def machine (k : ℕ) : Automaton (State X k) Bool where
  step s b := match s with
    | .inl x => home k (G.step (some x) b)
    | .inr i =>
      if h : i.val = k then sink X k
      else if b then level (i.val+1) (by omega)
      else home k (G.step none false)

@[simp] lemma sink_step (b : Bool) : (G.machine k).step (sink X k) b = sink X k := by
  simp [machine,sink,level]

@[simp] lemma sink_eval (w : List Bool) : (G.machine k).eval (sink X k) w = sink X k := by
  induction w <;> simp_all

lemma injective (w : List Bool) : Injective (fun x => G.eval x w) := by
  induction w with
  | nil => exact injective_id
  | cons b w ih => exact fun _ _ he => G.inj b (ih he)

lemma fourth_power (hk : 4 ∣ k) (x : Option X) : G.eval x (bs k) = x := by
  obtain ⟨j,rfl⟩ := hk
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,bs_add,Automaton.eval_append,ih]
    exact G.fourth x

lemma path (i : ℕ) (hi : i ≤ k) :
    (G.machine k).eval (home k none) (bs i) = level i hi := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [bs_add,Automaton.eval_append,ih (by omega)]
    change (G.machine k).step (level i _) true = _
    simp [machine,level,show i ≠ k by omega]

lemma ordinary (k : ℕ) (i : ℕ) (x : X) :
    (G.machine k).eval (home k (some x)) (bs i) = home k (G.eval (some x) (bs i)) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have hn : G.step (some x) true ≠ none :=
      fun he => Option.some_ne_none _ (G.inj true (he.trans G.fixed.symm))
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hn
    rw [show bs (i+1) = true::bs i from List.replicate_succ ..]
    change (G.machine k).eval (home k (G.step (some x) true)) (bs i) =
      home k (G.eval (G.step (some x) true) (bs i))
    rw [hy,ih]

lemma short (x : Option X) {i : ℕ} (hi : i < k) :
    (G.machine k).eval (home k x) (bs i ++ [false]) =
      home k (G.eval x (bs i ++ [false])) := by
  rw [Automaton.eval_append,Automaton.eval_append,Automaton.eval_singleton,
    Automaton.eval_singleton]
  cases x with
  | some x =>
    rw [G.ordinary]
    cases G.eval (some x) (bs i) with
    | some y => rfl
    | none => simp [machine,home,show 0 ≠ k by omega]
  | none =>
    have h (j : ℕ) : G.eval none (bs j) = none := by
      induction j with
      | zero => rfl
      | succ j ih => rw [bs_add,Automaton.eval_append,ih]; exact G.fixed
    rw [G.path i hi.le,h]
    simp [machine,level,hi.ne]

end Body

end TruthMines.BinarySinkReset
