/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Domination
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The full absolutely summable Schur expansion

Move all three root systems off their diagonals inside a fixed smaller
polydisc. The finite product and the alternating expansion have the
same limit, without a genericity condition on the Satake roots.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg Filter Topology

namespace Parameters

variable {P : Parameters} {S : ℂ} (A : Weights) {R : ℝ}

private lemma summand_limit {d : ℕ → Roots}
    (h : ∀ i, Tendsto (fun m => d m i) atTop (𝓝 (P.D i))) (r : Raw) :
    Tendsto (fun m => ({P with D := d m} : Parameters).summand S A r)
      atTop (𝓝 (P.summand S A r)) := by
  by_cases hr : r.ordered
  · simp only [summand,dite_eq_left hr,Raw.schurs]
    apply Tendsto.mul (tendsto_const_nhds (x := P.coefficient S A r))
    apply tendsto_finsetProd
    intro i _
    exact ((MvPolynomial.continuous_eval _).tendsto _).comp (h i)
  · simp only [summand,dite_eq_right hr]
    exact tendsto_const_nhds

private lemma letter_limit {d : ℕ → Roots}
    (h : ∀ i, Tendsto (fun m => d m i) atTop (𝓝 (P.D i))) (a : Letter) :
    Tendsto (fun m => ({P with D := d m} : Parameters).letter S A a)
      atTop (𝓝 (P.letter S A a)) := by
  apply Tendsto.mul (tendsto_const_nhds (x := P.arguments S A a))
  rcases a with c|⟨i,b⟩|⟨i,b⟩
  · exact tendsto_finsetProd _ fun i _ => tendsto_pi_nhds.mp (h i) (c i)
  · exact tendsto_pi_nhds.mp (h i) b
  · exact tendsto_finsetProd (Finset.univ.erase b) fun j _ => tendsto_pi_nhds.mp (h i) j

private lemma product_limit (hc : P.Envelope S R) (hd : ∀ i a, ‖P.D i a‖ ≤ R)
    {d : ℕ → Roots} (h : ∀ i, Tendsto (fun m => d m i) atTop (𝓝 (P.D i))) :
    Tendsto (fun m => ({P with D := d m} : Parameters).euler S A)
      atTop (𝓝 (P.euler S A)) := by
  simp_rw [← prod_letter]
  apply tendsto_finsetProd
  intro a _
  apply (tendsto_const_nhds.sub (letter_limit A h a)).inv₀
  intro he
  have hs := small_letter A hc hd a
  rw [← sub_eq_zero.mp he,norm_one] at hs
  exact lt_irrefl _ hs

public theorem expansion (hc : P.cone S) :
    HasSum (P.summand S A) (P.euler S A) := by
  obtain ⟨_,_,r,R,hr,hrR,hD,ht,hy,hz⟩ := hc
  have he : P.Envelope S R := ⟨hr.trans_lt hrR,ht,hy,hz⟩
  obtain ⟨ρ,hl,hu⟩ := exists_between hrR
  obtain ⟨b,hb,hbd⟩ := majorant A he (hr.trans hl.le) hu
  choose d hi hd hlm using fun i => exists_injective_approx (P.D i) (hD i) hl
  let D : ℕ → Roots := fun m i => d i m
  have hh : ∀ i, Tendsto (fun m => D m i) atTop (𝓝 (P.D i)) := hlm
  have hf := hbd P.D (fun i j => (hD i j).trans hl.le)
  rw [(hb.of_norm_bounded hf).hasSum_iff]
  have hs : Tendsto (fun m => ∑' r, ({P with D := D m} : Parameters).summand S A r)
      atTop (𝓝 (∑' r, P.summand S A r)) :=
    tendsto_tsum_of_dominated_convergence hb (summand_limit A hh)
      (.of_forall fun m => hbd (D m) (fun i => hd i m))
  apply tendsto_nhds_unique hs
  refine (product_limit A he (fun i j => (hD i j).trans hrR.le) hh).congr ?_
  intro m
  exact (sum_distinct (P := {P with D := D m}) (S := S) (R := R) A
    ⟨he.pos,ht,hy,hz⟩ (fun i j => (hd i m j).trans hu.le) (fun i => hi i m)).tsum_eq.symm

end Parameters

end TruthMines.Results.TripleProductBasic
