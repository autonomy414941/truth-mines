/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Monomials
public import TruthMines.Core.Analysis.FiniteProductSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Absolute expansion of all Euler factors

Use a common radius strictly inside the domain of convergence. This
will also control all Schur polynomials after alternation.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open TruthMines.Core.Analysis Finset

public theorem table_sum {F : Type} [NormedField F] [CompleteSpace F] (u : Letter → F)
    (h : ∀ a, ‖u a‖ < 1) :
    HasSum (fun t : Table => ∏ a, u a ^ t a) (∏ a, (1 - u a)⁻¹) := by
  have hg a := hasSum_geometric_of_norm_lt_one (h a)
  have hs : ∀ a, Summable fun n : ℕ => ‖u a ^ n‖ := by
    intro a
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (h a)
  obtain ⟨hu,he⟩ := summable_norm_prod_and_tsum (fun a (n : ℕ) => u a ^ n) hs
  simp_rw [(hg _).tsum_eq] at he
  exact he ▸ hu.of_norm.hasSum

public lemma hasSum_times {I J : Type} {f : I → ℂ} {g : J → ℂ} {a b : ℂ}
    (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun p : I × J => f p.1 * g p.2) (a*b) := by
  have hf := h.summable.norm
  have hg := k.summable.norm
  rw [← h.tsum_eq,← k.tsum_eq,tsum_mul_tsum_of_summable_norm hf hg]
  exact (hf.mul_norm hg).of_norm.hasSum

namespace Parameters

variable {P : Parameters} {S : ℂ} (A : Weights) {R : ℝ}

public structure Envelope (P : Parameters) (S : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  tensor : ‖P.X‖ * R ^ 3 < 1
  simple : ∀ i, ‖P.Y i‖ * R < 1
  pair : ∀ i, ‖P.Z S i‖ * R ^ 2 < 1

private lemma max_bound (h : ∀ i a, ‖P.D i a‖ ≤ R) (i : B) (s : Finset B) :
    ‖∏ a ∈ s, P.D i a‖ ≤ R ^ s.card := by
  rw [norm_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ => h i a

public lemma small_letter (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R)
    (a : Letter) : ‖P.letter S A a‖ < 1 := by
  rw [letter,norm_mul]
  rcases a with c | ⟨i,a⟩ | ⟨i,a⟩
  · apply lt_of_le_of_lt _ hc.tensor
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖∏ i, P.D i (c i)‖ ≤ _
    rw [norm_prod]
    have he := prod_le_prod₀ (s := univ) (f := fun i => ‖P.D i (c i)‖)
      (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun i _ => hD i _)
    simpa [B] using he
  · change ‖P.Y i * A.standard i‖ * ‖P.D i a‖ < 1
    rw [norm_mul]
    exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (A.small i))
      (hD i a) (norm_nonneg _) (norm_nonneg _)).trans_lt (hc.simple i)
  · change ‖P.Z S i * A.rankin i‖ * ‖P.exterior i a‖ < 1
    rw [norm_mul]
    have he : ‖P.exterior i a‖ ≤ R ^ 2 := by
      simpa [exterior,card_erase_of_mem (mem_univ a),B] using max_bound hD i (univ.erase a)
    exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (A.bounded i))
      he (norm_nonneg _) (norm_nonneg _)).trans_lt (hc.pair i)

public theorem euler_sum (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R) :
    HasSum (fun t => P.scalar S A t * powers P.D t.count) (P.euler S A) := by
  rw [← prod_letter]
  exact (table_sum _ (small_letter A hc hD)).congr_fun fun t => (table_term P S A t).symm

end Parameters

end TruthMines.Results.TripleProductBasic
