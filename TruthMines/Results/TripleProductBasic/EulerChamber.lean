/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Geometric
public import TruthMines.Results.TripleProductBasic.WeylSum

/-!
# From the Euler product to Schur characters

Start with distinct roots so the Vandermonde factors can be cancelled.
No assumption of distinctness will remain in the expansion.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Parameters

variable (P : Parameters) (S : ℂ) (A : Weights)

@[expose] public def coefficient (r : Raw) := P.scalar S A r.1 * parity r.2

@[expose] public def summand (r : Raw) : ℂ :=
  if h : r.ordered then P.coefficient S A r * r.schurs P.D h else 0

private lemma coeff_permute (τ : Weyl) (r : Raw) :
    P.coefficient S A (Raw.permute τ r) = P.coefficient S A r * parity τ := by
  change P.scalar S A (Table.reindex τ r.1) * parity (r.2 * τ) = _
  simp only [coefficient,scalar,frequency,Table.reindex_n,Table.reindex_k,Table.reindex_l,
    parity_mul,mul_assoc]

private lemma add_shift (r : Raw) :
    powers P.D r.wt =
      powers P.D r.1.count * powers P.D (shuffle (fun _ => descentExponents) r.2) := by
  simp only [powers,shuffle,Raw.wt,pow_add,Finset.prod_mul_distrib]

variable {P S} {R : ℝ}

private theorem signed_sum (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R) :
    HasSum (fun r : Raw => P.coefficient S A r * powers P.D r.wt)
      (P.euler S A * vand P.D) := by
  rw [vand,alt_sum]
  apply (hasSum_times (euler_sum A hc hD) (hasSum_fintype _)).congr_fun
  intro r
  rw [coefficient,add_shift,mul_mul_mul_comm]

public theorem sum_distinct (hc : P.Envelope S R) (hD : ∀ i a, ‖P.D i a‖ ≤ R)
    (hi : ∀ i, Function.Injective (P.D i)) :
    HasSum (P.summand S A) (P.euler S A) := by
  have h := chamber_sum P.D _ (P.coeff_permute S A) (signed_sum A hc hD)
  have hn := vand_ne_zero hi
  have he := h.div_const (vand P.D)
  rw [mul_div_cancel_right₀ _ hn] at he
  refine he.congr_fun fun r => ?_
  by_cases hr : r.ordered
  · simp only [summand,dite_eq_left hr,ite_eq_left hr,Raw.alt_schurs _ hr]
    rw [mul_left_comm _ (vand P.D) _,mul_div_cancel_left₀ _ hn]
  · simp [summand,hr]

end Parameters

end TruthMines.Results.TripleProductBasic
