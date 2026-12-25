module

public import TruthMines.Results.PairedTrees.Collision
public import TruthMines.Results.PairedTrees.Candidates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Non-vacuity with all cross-intersections nonempty and genuine
two-state matchings. Take three inverse pairs, and six triples, each
consisting of a whole pair and one letter of the next. Double each
vertex type, using ports to enforce bipartite matching. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

namespace SixLetters

abbrev L := Letter (Fin 3)
abbrev Types := L × Bool

def carries (x : L) (s : L) : Prop :=
  s.2 = x.2 ∨ (s.2 = x.2 + 1 ∧ s.1 = x.1)

def visible (x : Types) (s : L) (p : Bool) : Prop :=
  carries x.1 s ∧ p = (x.2 != s.1)

local instance (x : Types) (s : L) (p : Bool) : Decidable (visible x s p) := by
  unfold visible carries
  infer_instance

theorem intersecting : ∀ x y : Types, ∃ s : L, ∃ p q, visible x s p ∧ visible y s q := by
  unfold visible carries
  decide +kernel

theorem three : ∀ (s : L) (p : Bool), (∑ x : Types, if visible x s p then 1 else 0 : ℕ) = 3 := by
  decide +kernel

def model : Model Types (fun _ : Fin 3 => Bool) where
  sees := fun x s i => visible x s i
  thin _ _ _ _ hi hj := hi.2.trans hj.2.symm
  mass _ := Real.sqrt (1 / 12)
  pos _ := by positivity
  total := by norm_num [Real.sq_sqrt, Types, L, Letter, Fintype.card_prod]
  width _ _ := 1 / 2
  wide _ _ := by norm_num
  balance s i := by
    have hc : (∑ x : Types, if visible x s i then (1 : ℝ) else 0) = 3 := by
      exact_mod_cast three s i
    rw [show (1 / 2 : ℝ) ^ 2 = 3 * (1 / 12) by norm_num, ← hc, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split <;> norm_num

def count (s u : L) : ℕ := if s.2 = u.2 then 2 else 1

set_option maxHeartbeats 800000 in
private theorem count_turns : ∀ (s u : L), u ≠ rev s → ∀ k : Bool,
    (∑ x : Types, ∑ i : Bool, if visible x (rev s) i ∧ visible x u k then 1 else 0 : ℕ) =
      count s u := by
  decide +kernel

private theorem sum_turns : ∀ s : L, ∑ u ∈ univ.erase (rev s), count s u ^ 2 = 8 := by
  decide +kernel

theorem advance_constant (s u : L) (hu : u ≠ rev s) (c : ℝ) :
    model.advance s u (fun _ => c) = fun _ => count s u * (c / 3) := by
  funext k
  have hc : (∑ x : Types, ∑ i : Bool,
      if visible x (rev s) i ∧ visible x u k then (1 : ℝ) else 0) = count s u := by
    exact_mod_cast count_turns s u hu k
  rw [← hc]
  simp only [Finset.sum_mul, Model.advance]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  by_cases hx : visible x (rev s) i <;> by_cases hy : visible x u k <;>
    simp [Model.entry, model, hx, hy]
  have hs : (Real.sqrt 12)⁻¹ ^ 2 = 1 / 12 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  linear_combination 4 * c * hs

theorem collision_constant (n : ℕ) (s : L) (c : ℝ) :
    model.collision n s (fun _ => c) = (8 / 9 : ℝ) ^ n * c ^ 2 := by
  induction n generalizing s c with
  | zero =>
    rw [Model.collision]
    simp [model]
    ring
  | succ n ih =>
    rw [Model.collision]
    have hs : ∑ u ∈ univ.erase (rev s), (count s u : ℝ) ^ 2 = 8 := by
      exact_mod_cast sum_turns s
    calc
      _ = ∑ u ∈ univ.erase (rev s), (count s u : ℝ) ^ 2 * ((8 / 9 : ℝ) ^ n * (c / 3) ^ 2) := by
        refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun u hu => ?_
        rw [advance_constant s u (mem_erase.mp hu).1, ih]
        ring
      _ = _ := by rw [← Finset.sum_mul, hs]; ring

/-- This example has minimum degree three. Its observed squared word
mass decays even with the two vertex colours forced to alternate. -/
theorem wordDecay : model.WordDecay := by
  intro s
  change Summable fun n => model.collision n s (fun _ => (1 / 2 : ℝ))
  simp_rw [collision_constant]
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 8 / 9)
    (by norm_num)).mul_right _

end SixLetters

namespace SixLetters

/-- Flip the choice of the third letter and the bipartition colour. -/
def flip (x : Types) : Types := ((!(x.1.1), x.1.2), !x.2)

theorem flip_back (x : Types) : flip (flip x) = x := by simp [flip]

theorem flip_visible : ∀ (x : Types) (s : L) (i : Bool),
    visible x s i → visible (flip x) (rev s) i := by
  unfold visible carries flip rev
  decide +kernel

/-- Nonempty configuration spaces at arbitrarily large population sizes. -/
def matching (n : ℕ) : Matching model (Prod.fst : Types × Fin n → Types) := by
  let m := fun (x : Types × Fin n) (s : L) =>
    if ∃ i, visible x.1 s i then (flip x.1, x.2) else x
  refine ⟨m, ?_⟩
  constructor
  · intro x s i hi
    change visible x.1 s i at hi
    have hh := flip_visible x.1 s i hi
    simp only [m, ite_eq_left (show ∃ i, visible x.1 s i from ⟨i, hi⟩),
      ite_eq_left (show ∃ i, visible (flip x.1) (rev s) i from ⟨i, hh⟩), flip_back]
  · intro x s i hi
    change visible x.1 s i at hi
    change visible (m x s).1 (rev s) i
    simpa only [m, ite_eq_left (show ∃ i, visible x.1 s i from ⟨i, hi⟩)] using flip_visible x.1 s i hi
  · intro x s hi
    change ∀ i, ¬visible x.1 s i at hi
    simp [m, hi]

def copies (n : ℕ) : Population model model (Types × Fin n) (Types × Fin n) :=
  ⟨Prod.fst, Prod.fst⟩

theorem populated (k : ℕ) :
    (copies (4 * k + 2)).Enough (1 / 24) k ∧ Nonempty (copies (4 * k + 2)).Config := by
  let n := 4 * k + 2
  have hs : Population.Stock (Prod.fst : Types × Fin n → Types) (1 / 24) k := by
    intro x
    have he : (univ.filter fun z : Types × Fin n => z.1 = x) =
        ({x} : Finset Types) ×ˢ (univ : Finset (Fin n)) := by
      ext z
      simp only [mem_filter, mem_product, mem_univ, mem_singleton, true_and, and_true]
    suffices h : (1 / 24 : ℝ) * Fintype.card (Types × Fin n) + (2 * k + 1) ≤
        ((univ.filter fun z : Types × Fin n => z.1 = x).card : ℝ) by
      convert h using 1
      congr 3
    rw [he, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
    norm_num [n, Fintype.card_prod, Types, L, Letter]
    linarith
  exact ⟨⟨hs, hs⟩, ⟨matching n, matching n⟩⟩

end SixLetters

end TruthMines.Results.PairedTrees
