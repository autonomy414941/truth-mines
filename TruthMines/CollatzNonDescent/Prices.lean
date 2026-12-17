module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Exponential weights on binary words

All prices use natural logarithms. A pair of words whose successive bits flip
together can pay a bonus for each disagreement, while still having total
weight at most one. This is the shifted-tree calculation of Hughes (Lemma 13)
in a form which also works for a subset of the leaves.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Finset Real
open scoped Classical

abbrev Word (b : ℕ) := Fin b → Bool

def digit (x : Bool) : ℕ := if x then 1 else 0

def spin (x : Bool) : ℝ := if x then 1 else -1

variable {b : ℕ} {α : Type}

def ones (u : Word b) : ℕ := ∑ i, digit (u i)

def gap (u v : Word b) : ℝ := ∑ i, (1 - spin (u i)*spin (v i))/2

/-- A bound on the mass of each binary split. -/
def Tilt (d w : ℝ) : Prop := exp (-d) + exp (w-d) ≤ 1

/-- A second bound applies to splits with opposite bits. -/
structure CoupledTilt (d w l : ℝ) : Prop where
  same : Tilt d w
  flip : 2 * exp (w/2-d+l) ≤ 1
  bonus : 0 ≤ l

theorem log_cost (S : Finset α) (f : α → ℝ) (L : ℝ)
    (h : ∑ x ∈ S, exp (f x) ≤ exp L) :
    ∑ x ∈ S, f x ≤ S.card * (L - log S.card) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have he : ∑ x ∈ S, (f x + (log S.card - L) + 1) ≤ (S.card : ℝ) := by
    refine le_trans (sum_le_sum fun x _ ↦ add_one_le_exp _) ?_
    simp only [exp_add,← sum_mul]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    rw [← exp_add,add_sub_cancel,exp_log hn]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  linarith

theorem log_card_bound (S : Finset α) (f : α → ℝ) (L D : ℝ) (hs : S.Nonempty)
    (hf : ∀ x ∈ S, -D ≤ f x) (h : ∑ x ∈ S, exp (f x) ≤ exp L) :
    log S.card ≤ L + D := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hh := (sum_le_sum hf).trans (log_cost S f L h)
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [le_of_mul_le_mul_left hh hn]

theorem tensor_weight (p : Fin b → Bool → ℝ)
    (hp : ∀ i, ∑ x, exp (p i x) ≤ 1) :
    ∑ u : Word b, exp (∑ i, p i (u i)) ≤ 1 := by
  simp only [exp_sum]
  rw [← Fintype.prod_sum (fun i x ↦ exp (p i x))]
  simpa only [prod_const_one] using
    (Finset.prod_le_prod₀ (s := univ) (fun i _ ↦ sum_nonneg fun _ _ ↦ (exp_pos _).le)
      (fun i _ ↦ hp i))

theorem tilt_sum {d w : ℝ} (t : Tilt d w) (b : ℕ) :
    ∑ u : Word b, exp (w * ones u - d*b) ≤ 1 := by
  have h := tensor_weight (b := b) (fun _ x ↦ w * digit x - d) (by
    intro i
    simpa [Fintype.sum_bool,digit,add_comm,Tilt] using t)
  simpa only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,ones,Nat.cast_sum,mul_comm (b : ℝ)] using h

theorem price_image {r : ℕ} (S : Finset α) (A : α → Word r)
    {d w : ℝ} (t : Tilt d w) (D : ℝ) (hs : S.Nonempty)
    (h : ∀ x ∈ S, d*r - w*ones (A x) ≤ D) :
    log (S.image A).card ≤ D := by
  rw [← zero_add D]
  refine log_card_bound _ (fun u ↦ w*ones u - d*r) _ _ (hs.image A) ?_ ?_
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    linarith only [h x hx]
  rw [exp_zero]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ (exp_pos _).le)).trans
    (tilt_sum t r)

/-- Once the first word is fixed through position `i-1`, the bit at
position `i` of the second word is the same bit or its complement,
with this choice fixed over all extensions. -/
def Paired (S : Finset α) (u v : α → Word b) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin b, (∀ j < i, u x j = u y j) →
    (u x i = u y i ↔ v x i = v y i)

def pairCost (d w l : ℝ) (u v : Word b) : ℝ :=
  w * ((ones u : ℝ) + ones v)/2 - d*b + l*gap u v

private def node (d w l : ℝ) (x y : Bool) : ℝ :=
  w * ((digit x : ℝ) + digit y)/2 - d + l*((1-spin x*spin y)/2)

private theorem pair_cons (d w l : ℝ) (u v : Word (b+1)) :
    pairCost d w l u v =
      pairCost d w l (Fin.tail u) (Fin.tail v) + node d w l (u 0) (v 0) := by
  simp only [pairCost,ones,gap,node,Fin.sum_univ_succ,Fin.tail,
    Nat.cast_add,Nat.cast_one]
  ring

private theorem node_sum {d w l : ℝ} (t : CoupledTilt d w l) (y : Bool) :
    exp (node d w l true y) + exp (node d w l false (!y)) ≤ 1 := by
  cases y
  · simpa [node,digit,spin,two_mul,show (1:ℝ) / 2 * w = w/2 by ring] using t.flip
  · simpa [node,digit,spin,add_comm,Tilt,show w*((1:ℝ)+1)/2=w by ring] using t.same

theorem paired_sum (S : Finset α) (u v : α → Word b)
    {d w l : ℝ} (t : CoupledTilt d w l) (hi : Set.InjOn u S) (hp : Paired S u v) :
    ∑ x ∈ S, exp (pairCost d w l (u x) (v x)) ≤ 1 := by
  induction b generalizing S with
  | zero =>
    have h : S.card ≤ 1 := card_le_one.mpr (fun x hx y hy ↦ hi hx hy (Subsingleton.elim _ _))
    simpa [pairCost,ones,gap] using (show (S.card : ℝ) ≤ 1 by exact_mod_cast h)
  | succ b ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · simp
    let flip := decide (u z 0 ≠ v z 0)
    have bit (x : α) (hx : x ∈ S) :
        v x 0 = (if u x 0 then !flip else flip) := by
      have hh := hp x hx z hz 0 (fun j hj ↦ (Fin.not_lt_zero _ hj).elim)
      unfold flip
      revert hh
      cases u x 0 <;> cases v x 0 <;> cases u z 0 <;> cases v z 0 <;> decide
    have split_bound (a : Bool) :
        ∑ x ∈ S with u x 0 = a, exp (pairCost d w l (u x) (v x)) ≤
          exp (node d w l a (if a then !flip else flip)) := by
      let F := S.filter fun x ↦ u x 0 = a
      have agree {x y : α} (hx : x ∈ F) (hy : y ∈ F) : u x 0 = u y 0 :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have hF := ih F (fun x ↦ Fin.tail (u x)) (fun x ↦ Fin.tail (v x)) (by
        intro x hx y hy hxy
        refine hi (mem_filter.mp hx).1 (mem_filter.mp hy).1 ?_
        funext i
        refine Fin.cases (agree hx hy) (fun j ↦ ?_) i
        exact congrFun hxy j) (by
        intro x hx y hy i hxy
        refine hp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 i.succ ?_
        intro j
        refine Fin.cases (fun _ ↦ agree hx hy) (fun k hk ↦ ?_) j
        exact hxy k (Fin.succ_lt_succ_iff.mp hk))
      refine le_trans ?_ (mul_le_of_le_one_left (exp_pos _).le hF)
      rw [sum_mul]
      refine sum_le_sum fun x hx ↦ ?_
      rw [pair_cons,exp_add,bit x (mem_filter.mp hx).1,(mem_filter.mp hx).2]
    have h := add_le_add (split_bound true) (split_bound false)
    rw [show S.filter (fun x ↦ u x 0 = false) = S.filter (fun x ↦ ¬ u x 0 = true) by
      ext; simp, sum_filter_add_sum_filter_not] at h
    exact h.trans (by simpa using node_sum t (!flip))

end TruthMines.CollatzNonDescent
