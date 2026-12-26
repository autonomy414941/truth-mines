module

public import TruthMines.Results.AdderCorner.Potential
public import TruthMines.Results.AdderCorner.Balance

/-!
# A lower bound on mean log weight

The prior on the second codebook may be arbitrary. The function g keeps
track of the penalties for coordinates already queried. At the end,
Gibbs' inequality pays for the remaining posterior entropy.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real TruthMines.Core.InformationTheory
open scoped Classical

variable {I Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem initial (p : Law Ω) (g : Ω → ℝ) :
    p.entropy + p.mean g ≤ log (∑ a, exp (g a)) := by
  let z := ∑ a, exp (g a)
  have hz : 0 < z := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hh := p.gibbs (fun a ↦ exp (g a) / z) (fun _ ↦ by positivity)
    (by simp only [div_eq_mul_inv,← sum_mul]; exact (mul_inv_cancel₀ hz.ne').le) (fun _ _ ↦ by positivity)
  have he : (fun a ↦ -log (exp (g a) / z)) = fun a ↦ log z - g a := by
    funext a
    rw [log_div (exp_pos _).ne' hz.ne',log_exp,neg_sub]
  rw [he,Law.sub,Law.const] at hh
  exact le_sub_iff_add_le.mp hh

variable [Fintype I] (X : Ω → Word I)

def score (s : Finset I) (g : Ω → ℝ) : Word I → ℝ := fun x ↦
  log (∑ a, exp (g a - ∑ i ∈ s, penalty (x i) (X a i)))

omit [Nonempty Ω] [Fintype I] in
private theorem score_update {s : Finset I} {i : I} (hi : i ∉ s) (g : Ω → ℝ) (x : Word I)
    (z : Bool) :
    score X (insert i s) g (update x i z) =
    score X s (fun a ↦ g a - penalty z (X a i)) x := by
  unfold score
  congr 1
  apply sum_congr rfl
  intro a _
  rw [sum_insert hi,update_self,← sub_sub]
  have h (j : I) (hj : j ∈ s) : update x i z j = x j :=
    update_of_ne (by rintro rfl; contradiction) _ _
  rw [sum_congr rfl (fun j hj ↦ congrArg (fun w ↦ penalty w (X a j)) (h j hj))]

theorem partition_lower (s : Finset I) (p : Law Ω) (g : Ω → ℝ) :
    p.entropy + p.mean g + 0.8 * potential X p s ≤
      (fair I).mean (score X s g) + 0.76134 * s.card := by
  induction s using Finset.induction_on generalizing p g with
  | empty => unfold score; simpa using initial p g
  | @insert i s hi ih =>
    let b := fun a ↦ X a i
    have hu (z : Bool) := ih (query p b z) (fun a ↦ g a - penalty z (b a))
    have hh := fair_pair i (score X (insert i s) g)
    simp_rw [score_update X hi] at hh
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    unfold b at hu
    linarith only [hu true,hu false,hh,balance p (fun a ↦ X a i) g,potential_step X p hi]

def weight (x : Word I) : ℝ := ∑ a, exp (-(∑ i, penalty (x i) (X a i)))

theorem weight_pos (x : Word I) : 0 < weight X x :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

theorem weighted_projection :
    log (Fintype.card Ω) + 0.8 * potential X (Law.uniform Ω) univ ≤
      (fair I).mean (fun x ↦ log (weight X x)) + 0.76134 * Fintype.card I := by
  have h := partition_lower X univ (Law.uniform Ω) (fun _ ↦ 0)
  unfold score at h
  simpa only [Law.entropy_uniform,Law.const,add_zero,zero_sub,card_univ,weight] using
    h

end TruthMines.AdderCorner
