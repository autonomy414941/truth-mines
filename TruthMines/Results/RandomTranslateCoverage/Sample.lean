module

public import TruthMines.Results.RandomTranslateCoverage.Privacy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite sampling identity for the complex test

Sample each shift independently with probability t. In the first sum of the
test we exclude b even on outcomes where it was sampled. The second sum always
uses the actual sample. This makes the expectation exact without conditioning
on b. For an unsampled b the score is computable from a common function on G.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset
open scoped Pointwise

variable {ι : Type} [DecidableEq ι]

/-- Mass of a particular subset S under independent retention from B. -/
noncomputable def subsetMass (B S : Finset ι) (t : ℝ) : ℝ :=
  t ^ S.card * (1 - t) ^ (B \ S).card

lemma subsetMass_pgf (B : Finset ι) (p : ι → Prop) [DecidablePred p]
    (t : ℝ) (z : ℂ) :
    ∑ S ∈ B.powerset, (subsetMass B S t : ℂ) * z ^ (S.filter p).card =
      (1 - t + t * z : ℂ) ^ (B.filter p).card := by
  let f (i : ι) : ℂ := if p i then z else 1
  have he (S : Finset ι) :
      ∏ i ∈ S, (t : ℂ) * f i = (t : ℂ) ^ S.card * z ^ (S.filter p).card := by
    rw [prod_mul_distrib, prod_const]
    simp [f, prod_ite]
  have h := prod_add (fun i => (t : ℂ) * f i) (fun _ => 1 - (t : ℂ)) B
  have he' (i : ι) : (t : ℂ) * f i + (1 - t) =
      if p i then 1 - t + t * z else 1 := by
    by_cases h : p i <;> simp [h, f]
    ring
  simp_rw [he, he'] at h
  simp only [prod_ite, prod_const, one_pow, mul_one] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  simp only [subsetMass, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P B : Finset (ZMod N)) (b : ZMod N)

omit [NeZero N] in
lemma hits_swap (x : ZMod N) : hits P B x = hits B P x := by
  unfold hits
  refine card_bij' (fun a _ => x - a) (fun a _ => x - a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha', hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hb, by simpa using ha'⟩
  · intro a ha
    obtain ⟨ha', hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hb, by simpa using ha'⟩
  · simp
  · simp

omit [NeZero N] in
lemma hits_erase (x : ZMod N) :
    hits P (B.erase b) x = (B.filter fun c => c ≠ b ∧ x - c ∈ P).card := by
  rw [hits_swap, hits]
  congr 1
  ext c
  simp only [mem_filter, mem_erase]
  tauto

omit [NeZero N] in
lemma thinned_hits (t : ℝ) (z : ℂ) (x : ZMod N) :
    ∑ S ∈ B.powerset, (subsetMass B S t : ℂ) * z ^ hits P S x =
      (1 - t + t * z : ℂ) ^ hits P B x := by
  simp_rw [hits_swap P _ x]
  exact subsetMass_pgf B (fun c => x - c ∈ P) t z

omit [NeZero N] in
lemma thinned_hits_erase (t : ℝ) (z : ℂ) (x : ZMod N) :
    ∑ S ∈ B.powerset, (subsetMass B S t : ℂ) * z ^ hits P (S.erase b) x =
      (1 - t + t * z : ℂ) ^ hits P (B.erase b) x := by
  simp_rw [hits_erase]
  exact subsetMass_pgf B (fun c => c ≠ b ∧ x - c ∈ P) t z

/-- Exact, unconditioned expectation of the observable with self-exclusion. -/
theorem thinned_discrepancy (k t : ℝ) (z : ℂ) :
    ∑ S ∈ B.powerset, (subsetMass B S t : ℂ) * discrepancy W P S b k z =
      discrepancy W P B b k (1 - t + t * z) := by
  unfold discrepancy
  simp_rw [← mul_div_assoc, mul_sub]
  rw [← sum_div, sum_sub_distrib]
  congr 2
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← thinned_hits_erase P B b, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    ring
  · simp_rw [← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← thinned_hits P B, mul_sum, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    ring

end TruthMines.Results.RandomTranslateCoverage
