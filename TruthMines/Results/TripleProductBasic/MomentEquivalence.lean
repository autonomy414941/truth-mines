/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PieceRelations

/-!
# Equivalent descriptions of the constraints at finite places
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {v}

@[expose] public def agreeAt (F G : Base → ℤ → ℂ) : Prop :=
  ∀ s : Label, ∀ n, lower s ≤ n → (∑ x ∈ members s, F x n) = ∑ x ∈ members s, G x n

variable {f g : Section v} (hf : Admissible f) (hg : Admissible g)
include hf hg

public lemma moments_of_observations {ξ : Scale v}
    (h : agreeAt (observation v ξ f) (observation v ξ g)) :
    agreeAt (moment v f) (moment v g) := by
  intro s n hn
  let P (m : ℤ) := lower s ≤ m →
    (∑ x ∈ members s, moment v f x m) = ∑ x ∈ members s, moment v g x m
  have h₀ (m : ℤ) (hm : ceilingAt s ≤ m) : P m := fun hl => by
    rw [sum_end m hf ξ hm,sum_end m hg ξ hm,h s m hl]
  by_cases he : ceilingAt s ≤ n
  · exact h₀ n he hn
  · refine (descent (P := P) (h₀ _ le_rfl) ?_ (le_of_not_ge he)) hn
    intro e _ ih hl
    apply mul_left_cancel₀ (q_ne_zero v)
    have ht := sum_step e hf ξ s
    rw [ih (by omega),h s e hl,← sum_step e hg ξ s] at ht
    exact sub_left_inj.mp ht

public lemma pieces_of_moments (h : agreeAt (moment v f) (moment v g)) :
    agreeAt (piece v f) (piece v g) := by
  intro s n hn
  rw [sum_piece n hf,sum_piece n hg,h s n hn]
  split
  · rfl
  · rw [h s _ (by omega)]

public lemma moments_of_pieces (h : agreeAt (piece v f) (piece v g)) :
    agreeAt (moment v f) (moment v g) := by
  intro s n hn
  induction n using Int.inductionOn' (b := lower s) with
  | zero =>
    have ht := h s _ le_rfl
    simpa only [sum_piece _ hf,sum_piece _ hg,ite_true,sub_zero] using ht
  | succ k hk ih =>
    have ht := h s _ hn
    rw [sum_piece _ hf,sum_piece _ hg,ite_eq_right (show k+1 ≠ lower s by omega),
      ite_eq_right (show k+1 ≠ lower s by omega),add_sub_cancel_right,ih hk] at ht
    exact sub_left_inj.mp ht
  | pred _ _ _ => omega

public lemma observations_of_moments (ξ : Scale v)
    (h : agreeAt (moment v f) (moment v g)) :
    agreeAt (observation v ξ f) (observation v ξ g) := by
  intro s n hn
  apply mul_left_cancel₀ (q_sub_ne v)
  rw [← sum_step n hf ξ,← sum_step n hg ξ,h s n hn,h s (n+1) (by omega)]

public theorem observation_iff (ξ : Scale v) :
    agreeAt (observation v ξ f) (observation v ξ g) ↔ agreeAt (piece v f) (piece v g) :=
  ⟨fun h => pieces_of_moments hf hg (moments_of_observations hf hg h),
    fun h => observations_of_moments hf hg ξ (moments_of_pieces hf hg h)⟩

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
