module

public import TruthMines.Results.MetricVoting.Five.Rows
import TruthMines.Results.MetricVoting.Four.Layers
import TruthMines.Results.MetricVoting.Four.Reduction
import TruthMines.Results.MetricVoting.Four.Scalar
import TruthMines.Results.MetricVoting.Four.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deletion from five candidates to four

We need the four-name inequalities for abstract biases, including ones
obtained by changing a zero set. We use the four-name layer estimate and
the lottery for the finite test rows directly.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

variable {V : Type} [Fintype V] {P : V → C → ℕ} {L : ℝ}

omit [Fintype V] in
private theorem restrict_ballots (hP : Valid P) (i : C) :
    ∃ (e : Four.C → C) (Q : V → Four.Rank), Valid Q ∧
      (∀ j, j ≠ i → ∃ k, e k = j) ∧
      ∀ v j k, Q v j ≤ Q v k → P v (e j) ≤ P v (e k) := by
  let s := univ.erase i
  have hc : Fintype.card Four.C = Fintype.card ↥s := by
    simp [Four.C,s,C,TwoLevel.Names]
  let g := Fintype.equivOfCardEq hc
  let e (j : Four.C) := (g j).val
  have he (j) : e j ≠ i := (mem_erase.mp (g j).property).1
  let Q (v : V) (j : Four.C) := P v (e j) - if P v i < P v (e j) then 1 else 0
  have hm (v j k) : Q v j ≤ Q v k → P v (e j) ≤ P v (e k) := by
    have := (hP v).1.ne (he j)
    have := (hP v).1.ne (he k)
    unfold Q
    split_ifs <;> omega
  refine ⟨e,Q,fun v => ⟨fun j k h => g.injective (Subtype.ext
    ((hP v).1 (le_antisymm (hm v j k h.le) (hm v k j h.ge)))),fun j => ?_⟩,?_,hm⟩
  · have hi := (hP v).2 i
    have hj := (hP v).2 (e j)
    have hne := (hP v).1.ne (he j)
    simp only [C,TwoLevel.Names,Fintype.card_sum,Fintype.card_fin] at hi hj
    simp only [Q,Four.C,Fintype.card_fin]
    split <;> omega
  intro j hj
  obtain ⟨k,hk⟩ := g.surjective ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
  exact ⟨k,congrArg Subtype.val hk⟩

private theorem lift_lottery (q : Lottery Four.C) (e : Four.C → C) :
    ∃ p : Lottery C, ∀ f : C → ℝ, ∑ j, p.prob j * f j = ∑ j, q.prob j * f (e j) := by
  let u (j : C) := ∑ k, if e k = j then q.prob k else 0
  have hu (j) : 0 ≤ u j := sum_nonneg fun k _ => by split <;> simp [q.nonneg]
  have he : ∑ j, u j = 1 := by unfold u; rw [sum_comm]; simpa using q.total
  refine ⟨⟨u,hu,he⟩,fun f => ?_⟩
  change ∑ j, u j * f j = _
  simp only [u,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

/-- Deleting a name works simultaneously for every test that retains a zero. -/
theorem deletion (hP : Valid P) (hL : (2.049574-1)/2 ≤ L) (i : C) :
    ∃ p : Lottery C, ∀ x : C → ℝ, (∀ j, 0 ≤ x j) →
      (∃ j, j ≠ i ∧ x j = 0) → Pass L P p x := by
  let l : ℝ := (2.049574-1)/2
  have hn : 0 ≤ l := by norm_num [l]
  obtain ⟨e,Q,hQ,he,hm⟩ := restrict_ballots hP i
  have hs := Four.responses_of_envelope (by norm_num) (Four.family_envelope Four.upper_decimal)
  obtain ⟨q,_,hq⟩ := Four.feasible hQ hn (Four.star_of_responses hs)
    (Four.mixed_of_lower (by norm_num [l])) univ univ_nonempty
  obtain ⟨p,hp⟩ := lift_lottery q e
  refine ⟨p,fun x hx hz => Pass.mono ?_ hL⟩
  obtain ⟨j,hji,hj⟩ := hz
  obtain ⟨k,hk⟩ := he j hji
  obtain ⟨a,b,c,d,A,B,D,hx'⟩ := Four.levels_exist (fun t => x (e t)) (fun _ => hx _)
    ⟨k,hk.symm ▸ hj⟩
  let δ := min A (D-B)
  have he' (j : Four.C) :
      score l P x (e j) ≤
        (A-δ) * Four.score l Q univ (.inl {a}) j +
        (B-A) * Four.score l Q univ (.inl {a,b}) j +
        (D-B-δ) * Four.score l Q univ (.inl (univ.erase d)) j +
        δ * Four.score l Q univ (.inr (a,d)) j := by
    simp only [score,Four.score,Four.test,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have hr : Four.Ordered (Q v) := by simpa [Valid,Four.Ordered,Four.C] using hQ v
    exact hx'.bound hr hn (drop_nonneg (P v) x)
      (fun a b hab => diff_le_drop x (hm v a b hab.le))
      (fun a ha => suffix_le x (hm v j a ha))
  have h₁ := hq (.inl {a}) ⟨singleton_nonempty _,subset_univ _⟩
  have h₂ := hq (.inl {a,b}) ⟨insert_nonempty _ _,subset_univ _⟩
  have h₃ := hq (.inl (univ.erase d)) ⟨⟨a,mem_erase.mpr ⟨hx'.had,mem_univ _⟩⟩,subset_univ _⟩
  have h₄ := hq (.inr (a,d)) ⟨rfl,hx'.had⟩
  unfold Pass
  rw [hp]
  refine (sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (he' j) (q.nonneg j))).trans ?_
  simp only [mul_add,mul_left_comm (q.prob _),sum_add_distrib,← mul_sum]
  exact add_nonpos (add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_left _ _)) h₁)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx'.hB) h₂))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_right _ _)) h₃))
    (mul_nonpos_of_nonneg_of_nonpos (le_min hx'.hA (sub_nonneg.mpr hx'.hD)) h₄)

/-- Voter thinning can create a unanimous comparison. If a dominated name
is the only zero, put a second zero at its dominator before deleting it. -/
theorem comparisons (hP : Valid P) (hL : (2.049574-1)/2 ≤ L) (hf : ¬ Feasible L P) :
    ∀ i j, i ≠ j → ∃ v, P v i < P v j := by
  intro i j hij
  by_contra! h
  obtain ⟨p,hp⟩ := deletion hP hL i
  refine hf ⟨p,fun x hx hz => ?_⟩
  by_cases he : x i = 0
  · let y (a : C) := if a = j then 0 else x a
    have hxy (a) : y a ≤ x a := by unfold y; split <;> simp [hx]
    have hn (a) : 0 ≤ y a := by unfold y; split <;> simp [hx]
    have hs (v a) : suffix (P v) x a ≤ suffix (P v) y a := by
      apply le_suffix
      intro b hb
      unfold y
      split
      · subst b
        exact (suffix_le x (hb.trans (h v))).trans_eq he
      exact suffix_le x hb
    have hd (v) : drop (P v) y ≤ drop (P v) x :=
      sup'_le _ _ fun a _ => (sub_le_sub (hxy a) (hs v a)).trans (le_drop _ _ a)
    have hnL : 0 ≤ L := by linarith
    refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun v _ => sub_le_sub (hs v a)
        (mul_le_mul_of_nonneg_left (hd v) hnL)) (p.nonneg a)) (hp y hn ⟨j,hij.symm,by simp [y]⟩)
  obtain ⟨k,hk⟩ := hz
  exact hp x hx ⟨k,fun hki => he (hki ▸ hk),hk⟩

end TruthMines.MetricVoting.Five
