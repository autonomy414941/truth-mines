/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SchurExpansion
public import TruthMines.Results.TripleProductBasic.Adjustment

/-!
# Cancellation of all tables without room for integral support

Choose a failing block from the set of failures alone. Since the
adjustment preserves this entire set, even simultaneous failures
cancel in pairs.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Raw

private def pick (p : B → Prop) : B := if h : ∃ i, p i then h.choose else 0

private def failed (r : Raw) : B → Prop := fun i => r.room i < r.u i

private lemma failure {r : Raw} (h : ¬r.fits) :
    r.room (pick (failed r)) < r.u (pick (failed r)) := by
  unfold fits at h
  push Not at h
  have he : ∃ i, failed r i := h
  change failed r _
  rw [pick,dite_eq_left he]
  exact he.choose_spec

private def pairUp (r : Raw) : Raw :=
  if r.ordered ∧ ¬r.fits then r.adjust (pick (failed r)) else r

private lemma twice : Function.Involutive pairUp := by
  intro r
  by_cases h : r.ordered ∧ ¬r.fits
  · have hi := failure h.2
    have he : failed (r.adjust (pick (failed r))) = failed r :=
      funext fun i => propext (adjust_failure h.1 hi i)
    have hn : ¬(r.adjust (pick (failed r))).fits :=
      fun hf => not_lt.mpr (hf _) ((adjust_failure h.1 hi _).mpr hi)
    conv_lhs => arg 1; rw [pairUp,ite_eq_left h]
    rw [pairUp,ite_eq_left ⟨adjust_ordered h.1 hi,hn⟩,he]
    exact adjust_twice h.1 hi
  · simp [pairUp,h]

private lemma adjust_neg (P : Parameters) (S : ℂ) (A : Weights)
    {r : Raw} {i : B} (h : r.ordered) (hi : r.room i < r.u i) :
    P.summand S A (r.adjust i) = -P.summand S A r := by
  have ho := adjust_ordered h hi
  have he : (r.adjust i).schurs P.D ho = r.schurs P.D h := by
    unfold schurs
    apply Finset.prod_congr rfl
    intro j _
    have hp : (r.adjust i).partition ho j = r.partition h j :=
      Subtype.ext (by change (r.adjust i).shape j = r.shape j
                      unfold shape
                      rw [adjust_wt h hi])
    rw [hp]
  have hs : P.scalar S A (r.adjust i).1 = P.scalar S A r.1 := by
    simp only [Parameters.scalar,frequency,adjust_n h hi,adjust_k,adjust_l]
  rw [Parameters.summand,Parameters.summand,dite_eq_left ho,dite_eq_left h,he,
    Parameters.coefficient,Parameters.coefficient,hs,show (r.adjust i).2 = r.2 * exchange i from rfl,
    parity_mul,exchange_parity]
  simp

end Raw

public abbrev Good := {r : Raw // r.ordered ∧ r.fits}

open Raw

public theorem good_sum {P : Parameters} {S : ℂ} (A : Weights) (hc : P.cone S) :
    HasSum (fun g : Good => P.summand S A g.val) (P.euler S A) := by
  let e : Equiv.Perm Raw := Function.Involutive.toPerm pairUp twice
  have hs := Parameters.expansion A hc
  have ha := (hs.add (e.hasSum_iff.mpr hs)).div_const 2
  rw [add_self_div_two] at ha
  change HasSum (P.summand S A ∘ (Subtype.val : Good → Raw)) (P.euler S A)
  apply (hasSum_subtype_iff_indicator (s := {r : Raw | r.ordered ∧ r.fits})).mpr
  refine ha.congr_fun fun r => ?_
  change _ = (P.summand S A r + P.summand S A (pairUp r)) / 2
  by_cases ho : r.ordered
  · by_cases hf : r.fits
    · simp [Set.indicator,ho,hf,pairUp,add_self_div_two]
    · rw [pairUp,ite_eq_left ⟨ho,hf⟩,adjust_neg P S A ho (failure hf)]
      simp [Set.indicator,hf]
  · simp [Set.indicator,pairUp,Parameters.summand,ho]

end TruthMines.Results.TripleProductBasic
