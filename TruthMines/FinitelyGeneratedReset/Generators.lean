import TruthMines.FinitelyGeneratedReset.Machine

/-!
# A finite list of reset factors

A run of at least d A's before B puts the image in the middle/end
pair. Two B's separated by fewer than d-1 A's do the same, whereas
exactly d-1 A's in the gap gives the extra/end pair.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.FinitelyGeneratedReset

def two (j : ℕ) := [true] ++ gap j

def generators (d : ℕ) : Finset (List Bool) :=
  insert (gap d ++ runA (2*d))
    (((range (d-1)).image (fun j => two j ++ runA (2*d))) ∪
      ((Ico d (2*d)).image (fun j => two (d-1) ++ gap j)))

def Covered (d : ℕ) (w : List Bool) := ∃ g ∈ generators d, g <:+: w

variable {d j : ℕ} {g w : List Bool}

lemma mem_generators : g ∈ generators d ↔
    g = gap d ++ runA (2*d) ∨ (∃ j, j+1 < d ∧ g = two j ++ runA (2*d)) ∨
    (∃ j, (d ≤ j ∧ j < 2*d) ∧ g = two (d-1) ++ gap j) := by
  simp only [generators,mem_insert,mem_union,mem_image,mem_range,mem_Ico,
    show ∀ j, j < d-1 ↔ j+1 < d from fun _ => by omega]
  simp only [eq_comm]

lemma length_generator (hd : 0 < d) (hg : g ∈ generators d) :
    2*d+2 ≤ g.length ∧ g.length ≤ 3*d+1 := by
  rcases mem_generators.mp hg with rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;> simp [two] <;> omega

private lemma first_B (x : State d) :
    (dfa d).step x true = middle d ∨ (dfa d).step x true = last d ∨
    (dfa d).step x true = none := by
  cases x with
  | none => exact .inr (.inl rfl)
  | some i =>
    change jump d i.val = _ ∨ jump d i.val = _ ∨ jump d i.val = _
    unfold jump
    split_ifs <;> simp

private lemma from_pair (u : List Bool)
    (hu : ∀ x, (dfa d).eval x u = middle d ∨ (dfa d).eval x u = last d) :
    (dfa d).IsResetWord (u ++ runA (2*d)) := by
  refine ⟨some 0,fun x => ?_⟩
  rw [Automaton.eval_append]
  rcases hu x with he|he <;> rw [he] <;>
    simp [middle,last,chain_run,Fin.ext_iff]
  omega

private lemma small_gap (hj : j+1 < d) (x : State d) :
    (dfa d).eval x (two j) = middle d ∨ (dfa d).eval x (two j) = last d := by
  simp only [two,Automaton.eval_append,Automaton.eval_singleton]
  rcases first_B x with he|he|he <;>
    simp [he,middle_gap,last_gap,show j < d by omega,show j+1 ≠ d by omega,
      show ¬ d ≤ j by omega]

private lemma special_gap (hd : 0 < d) (x : State d) :
    (dfa d).eval x (two (d-1)) = none ∨ (dfa d).eval x (two (d-1)) = last d := by
  simp only [two,Automaton.eval_append,Automaton.eval_singleton]
  rcases first_B x with he|he|he <;>
    simp [he,middle_gap,last_gap,show d-1 < d by omega,show d-1+1 = d by omega]

lemma reset_generator (hd : 0 < d) (hg : g ∈ generators d) : (dfa d).IsResetWord g := by
  rcases mem_generators.mp hg with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · apply from_pair
    rintro (_|x)
    · exact .inr (extra_gap ..)
    rw [chain_gap]
    simp [jump,show x.val-d ≤ d by omega]
    by_cases h : x.val-d = 0 <;> simp [h]
  · exact from_pair _ (small_gap hi)
  refine ⟨last d,fun x => ?_⟩
  rw [Automaton.eval_append]
  rcases special_gap hd x with he|he
  · rw [he,extra_gap]
  rw [he,last_gap,ite_eq_right (by omega),ite_eq_left hi]

lemma reset_of_covered (hd : 0 < d) (h : Covered d w) : (dfa d).IsResetWord w := by
  obtain ⟨g,hg,u,v,rfl⟩ := h
  obtain ⟨q,hq⟩ := reset_generator hd hg
  exact ⟨(dfa d).eval q v,fun x => by simp [hq]⟩

end TruthMines.FinitelyGeneratedReset
