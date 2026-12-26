module

public import TruthMines.Results.GeometricFractions.Control

/-!
# Polynomial growth in the height of the moving point
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

variable {a : ℤ} {K I : Type} [Field K] {r : Root a K} {U : ℕ → ℝ} {f g : ℕ → K}

def Moderate (r : Root a K) (U : ℕ → ℝ) (f : ℕ → K) :=
  ∃ k : ℕ, Control r (fun n => U n ^ k) f

namespace Moderate

theorem const (hr : Generated r) (U : ℕ → ℝ) (x : K) :
    Moderate r U (fun _ => x) :=
  ⟨0,by simpa using Control.const hr x⟩

theorem mul (h : Moderate r U f) (h' : Moderate r U g) :
    Moderate r U (fun n => f n * g n) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,by simpa only [pow_add] using hp.mul hq⟩

theorem add (h : Moderate r U f) (h' : Moderate r U g) (hu : ∀ n, 1 ≤ U n) :
    Moderate r U (fun n => f n + g n) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  refine ⟨p+q, Control.add (hp.mono ?_) (hq.mono ?_)⟩
  · exact Eventually.of_forall fun n => pow_le_pow_right₀ (hu n) (Nat.le_add_right p q)
  · exact Eventually.of_forall fun n => pow_le_pow_right₀ (hu n) (Nat.le_add_left q p)

theorem sum (hu : ∀ n, 1 ≤ U n) (S : Finset I) {F : ℕ → I → K}
    (h : ∀ i, Moderate r U (fun n => F n i)) : Moderate r U (fun n => ∑ i ∈ S, F n i) := by
  choose p hp using h
  refine ⟨∑ i ∈ S, p i, Control.sum (fun i hi => (hp i).mono ?_)⟩
  exact Eventually.of_forall fun n => pow_le_pow_right₀ (hu n)
    (single_le_sum (fun j _ => Nat.zero_le (p j)) hi)

theorem prod (hr : Generated r) (S : Finset I) {F : ℕ → I → K}
    (h : ∀ i, Moderate r U (fun n => F n i)) : Moderate r U (fun n => ∏ i ∈ S, F n i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using Moderate.const hr U 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

theorem uniform [Fintype I] (hu : ∀ n, 1 ≤ U n) {F : ℕ → I → K}
    (h : ∀ i, Moderate r U (fun n => F n i)) :
    ∃ B : ℕ, ∀ i, Control r (fun n => U n ^ B) (fun n => F n i) := by
  choose p hp using h
  refine ⟨∑ i, p i,fun i => (hp i).mono ?_⟩
  exact Eventually.of_forall fun n => pow_le_pow_right₀ (hu n)
    (single_le_sum (fun j _ => Nat.zero_le (p j)) (mem_univ i))

end Moderate

end TruthMines.GeometricFractions
