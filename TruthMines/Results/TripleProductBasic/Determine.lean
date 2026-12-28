/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrequencyFibers
public import TruthMines.Results.TripleProductBasic.SeparateSchur
public import TruthMines.Results.TripleProductBasic.LeastNorm

/-!
# The periods determine the projection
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

variable {v} {ξ : Scale v} {f g : Section v}

public theorem determine (hf : Admissible f) (hg : Admissible g) (he : matched ξ f g) :
    agreeAt (observation v ξ f) (observation v ξ g) := by
  intro s n hn
  by_cases h : (members s).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hs : ∀ i, Antitone (rows s n i) := by
      have h₀ := active_frequency hx hn
      have h₁ := rows_sorted h₀.1 h₀.2
      change ∀ i, Antitone (rows (tag (atFrequency n x)).1 (tag (atFrequency n x)).2 i) at h₁
      rwa [tagged,(mem_members.mp hx).2] at h₁
    have ha := isolate_schur (blockAt (charge s n)) (fun j => rows (tag j).1 (tag j).2)
      (gapAt ξ f g) (fun j hj =>
        rows_sorted (mem_block.mp hj).1 (mem_block.mp hj).2.1)
      (fun _ hD => block_schurs hf hg he hD _) hs
    rw [← sum_filter,packet_eq hn,sum_packet] at ha
    simp only [gapAt,atFrequency,tag,frequency,orderAt,sub_add_cancel,
      sum_sub_distrib] at ha
    exact sub_eq_zero.mp ha
  · simp [not_nonempty_iff_eq_empty.mp h]

public theorem determine_pieces (hf : Admissible f) (hg : Admissible g) (he : matched ξ f g) :
    agreeAt (piece v f) (piece v g) :=
  (observation_iff hf hg ξ).mp (determine hf hg he)

public theorem minimum_from_tests (C : StratumValues) (hf : Admissible f)
    (he : matched ξ f (assemble v C)) (hfin : (∑' x, term v (assemble v C) x) ≠ ⊤) :
    (∑' x, term v (assemble v C) x) ≤ (∑' x, term v f x) ∧
      ((∑' x, term v f x) = (∑' x, term v (assemble v C) x) → f = assemble v C) :=
  least_norm C hf (determine_pieces hf (admissible_assemble v C) he) hfin

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
