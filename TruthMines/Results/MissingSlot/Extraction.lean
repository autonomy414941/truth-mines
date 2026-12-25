module

public import TruthMines.Results.MissingSlot.Race
public import TruthMines.Results.MissingSlot.Scores
public import TruthMines.Results.MissingSlot.Average
public import TruthMines.Results.MissingSlot.Condition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp missing-slot bound for adaptive proposals

A rank-event advantage yields a single-cell test. Saving even the last
proposal on every promised input yields an explicit fixed-context majority.
-/

@[expose] public section


set_option autoImplicit false

namespace TruthMines.Results.MissingSlot

open Finset
open scoped Classical

variable {s : ℕ} {X W Ω : Type}

/-- Resampling the owner cell gives two races using the same fixed
reply vector. Thus every event of the race is a one-cell test. -/
theorem row_gap [Fintype Ω] [Nonempty Ω] (P : Ω → Bool → X)
    (S : Student s X W) (w : X → W) (D : Finset (Candidate s)) (δ : ℚ)
    (weak : ∀ ctx, rate P (test S ctx) true ≤ rate P (test S ctx) false + δ)
    (σ : Order s) (j : Fin s) :
    avg (fun z => contest D S w σ (draw P σ z) j) ≤
    avg (fun z => contest D S w σ (blank P σ j z) j) + δ := by
  rw [← avg_put j (σ j.succ) (fun z => contest D S w σ (draw P σ z) j),
      ← avg_put j (σ j.succ) (fun z => contest D S w σ (blank P σ j z) j),
      ← avg_add_const]
  apply avg_le
  intro z
  let x := draw P σ z
  let r := replies σ w x
  let F (b : Bool) (u : Ω) :=
    race (S.rank (put x j (σ j.succ) (P u b)) r) (σ 0) (σ j.succ)
  have hb : ∀ E : Finset (Candidate s × Bool),
      avg (fun u => if F true u ∈ E then 1 else 0) ≤
      avg (fun u => if F false u ∈ E then 1 else 0) + δ := by
    intro E
    have h := weak (.trial j (σ 0) (σ j.succ) x r E)
    simpa only [rate, test, decide_eq_true_eq, F] using h
  have he (v : X) : contest D S w σ (put x j (σ j.succ) v) j =
      payoff D (race (S.rank (put x j (σ j.succ) v) r) (σ 0) (σ j.succ)) := by
    unfold contest
    rw [score_race D _ _ _ (owner_diff j σ), race_put S w σ j x v]
  simp_rw [draw_put, blank_put]
  change avg (fun u => contest D S w σ (put x j (σ j.succ) (P u true)) j) ≤
    avg (fun u => contest D S w σ (put x j (σ j.succ) (P u false)) j) + δ
  simp_rw [he]
  exact event_to_score _ _ (payoff D) (payoff_bounds D) δ hb

theorem contest_switch (S : Student s X W) (w : X → W)
    (D : Finset (Candidate s)) (σ : Order s) (j : Fin s) (x : Board s X) :
    contest D S w (switch j σ) x j = -contest D S w σ x j := by
  simp only [contest, switch_zero, switch_succ]
  rw [score_rev, score_race D _ _ _ (owner_diff j σ), race_switch,
    score_race D _ _ _ (owner_diff j σ)]

/-- On the board with one blank row the signed scores cancel in pairs.
The number of permutations does not enter the final bound. -/
theorem blank_avg [Fintype Ω] (P : Ω → Bool → X)
    (S : Student s X W) (w : X → W) (D : Finset (Candidate s)) (j : Fin s) :
    avg (fun σ => avg fun z => contest D S w σ (blank P σ j z) j) = 0 := by
  apply avg_vanish (switchPerm j)
  intro σ
  rw [← avg_neg]
  apply avg_congr
  intro z
  change contest D S w (switch j σ) (blank P (switch j σ) j z) j = _
  rw [blank_switch, contest_switch]

theorem contest_bound [Fintype Ω] [Nonempty Ω] (P : Ω → Bool → X)
    (S : Student s X W) (w : X → W) (D : Finset (Candidate s)) (δ : ℚ)
    (weak : ∀ ctx, rate P (test S ctx) true ≤ rate P (test S ctx) false + δ)
    (j : Fin s) :
    avg (fun σ => avg fun z => contest D S w σ (draw P σ z) j) ≤ δ := by
  have ht := avg_le (fun σ => row_gap P S w D δ weak σ j)
  rwa [avg_add_const, blank_avg, zero_add] at ht

/-- For every event D on ranks, the improvement over a uniform rank is
at most s times the largest distinguishing gap of a single-cell test.
Taking the complement gives the opposite inequality as well. -/
theorem rank_extraction_proof [Fintype Ω] [Nonempty Ω] (P : Ω → Bool → X)
    (S : Student s X W) (w : X → W) (D : Finset (Candidate s)) (δ : ℚ)
    (weak : ∀ ctx, rate P (test S ctx) true ≤ rate P (test S ctx) false + δ) :
    hitRate P S w D ≤ (D.card : ℚ) / (s + 1 : ℚ) + s * δ := by
  let f := fun (σ : Order s) (z : Board s Ω) (j : Fin s) =>
    contest D S w σ (draw P σ z) j
  have h : (∑ j : Fin s, avg fun σ => avg fun z => f σ z j) ≤ s * δ := by
    have he := sum_le_sum (s := univ) (fun j _ => contest_bound P S w D δ weak j)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using he
  have ht : (avg fun σ => avg fun z => ∑ j, f σ z j) ≤ s * δ := by
    simp_rw [avg_sum]
    exact h
  simp only [f, contest_sum, avg_sub_const] at ht
  unfold hitRate
  linarith

/-- A single pair of class-conditional multisets works simultaneously for
all numbers of candidates, witness functions, and students whose one-cell
tests belong to the prescribed family. This includes all fixed random tapes
when the test family is closed under fixing them. -/
theorem common_distribution_proof [Fintype X] [Nonempty X] {I : Type}
    (label : X → Bool) (P : I → X → Bool) {K n : ℕ} (hK : 2 ≤ K)
    (hn : Fintype.card X ≤ 2^n) (constants : ∀ b, ∃ i, P i = fun _ => b)
    (hard : ¬∃ l : List I, l.length = 2 * ((K^2-1)*(n+1)) ∧
      ∀ x, l.length < 2 * votes label P l x) :
    ∃ u : X → ℕ, Nonempty (Pairs u label) ∧
      ∀ (t : ℕ) (V : Type) (S : Student t X V),
        (∀ ctx, ∃ i, P i = test S ctx) → ∀ (w : X → V) (D : Finset (Candidate t)),
        hitRate (paired u label) S w D ≤
          (D.card : ℚ) / (t+1 : ℚ) + t * (2/((K : ℚ)-1)) := by
  have nh : ¬Advantage label P K := fun he => hard (strict_majority hK he hn)
  unfold Advantage at nh
  push Not at nh
  obtain ⟨u,hu,h⟩ := nh
  have hconst (b : Bool) : 2 * K * goodWeight u label (fun _ => b) ≤
      (K + 1) * ∑ x, u x := by
    obtain ⟨i,hi⟩ := constants b
    rw [← hi]
    exact h i
  have hc := classes_nonempty u label hK hu hconst
  let _ := hc true
  let _ := hc false
  refine ⟨u, inferInstance, ?_⟩
  intro t V S ok w D
  apply rank_extraction_proof
  intro ctx
  obtain ⟨i,hi⟩ := ok ctx
  rw [← hi]
  exact paired_gap u label hK hu hconst (P i) (h i)

theorem scale_bound (s : ℕ) : 2 ≤ scale s := by unfold scale; omega

/-- The chosen advantage makes the rank upper bound strictly less
than one when just the last rank is forbidden. -/
theorem scale_gap (s : ℕ) :
    (s : ℚ)/(s+1) + s * (2 / ((scale s : ℚ)-1)) < 1 := by
  have he : (scale s : ℚ) - 1 = 2 * s * (s+1) + 1 := by
    unfold scale
    push_cast
    ring
  rw [he]
  have hp : (0 : ℚ) < 2 * s * (s+1) + 1 := by positivity
  have hq : (0 : ℚ) < s + 1 := by positivity
  field_simp
  linarith

def early (s : ℕ) : Finset (Candidate s) := univ.erase (Fin.last s)

theorem early_card (s : ℕ) : (early s).card = s := by
  simp [early, Finset.card_erase_of_mem]

theorem early_certain [Fintype Ω] [Nonempty Ω] (P : Ω → Bool → X)
    (label : X → Bool) (w : X → W) (S : Student s X W)
    (hp : ∀ z b, label (P z b) = b)
    (win : ∀ σ x, Realizes label σ x → (hit S w σ x).val < s) :
    hitRate P S w (early s) = 1 := by
  have he (σ : Order s) (z : Board s Ω) : hit S w σ (draw P σ z) ∈ early s := by
    have hr : Realizes label σ (draw P σ z) := fun j c => hp _ _
    have h := win _ _ hr
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro e
    rw [e,Fin.val_last] at h
    exact lt_irrefl _ h
  simp only [hitRate, he, ite_true, avg_const]

/-- Any student guaranteed to save the last proposal on permutation
inputs gives a deterministic strict majority of fixed-context tests
which separates all positive and negative instances simultaneously. -/
theorem save_last_proof [Fintype X] [Nonempty X]
    {n : ℕ} (hn : Fintype.card X ≤ 2^n)
    (label : X → Bool) (w : X → W) (S : Student s X W)
    (win : ∀ σ x, Realizes label σ x → (hit S w σ x).val < s) :
    ∃ l : List (Context s X W), l.length = 2 * ((scale s ^ 2 - 1) * (n+1)) ∧
      ∀ x, l.length < 2 * votes label (test S) l x := by
  by_contra h
  obtain ⟨u,hu,H⟩ := common_distribution_proof label (test S) (scale_bound s) hn
    (fun b => ⟨.constant b, rfl⟩) h
  have hr := H s W S (fun ctx => ⟨ctx,rfl⟩) w (early s)
  rw [early_certain _ label w S (label_paired u label) win, early_card] at hr
  exact (not_le_of_gt (scale_gap s)) hr

end TruthMines.Results.MissingSlot
