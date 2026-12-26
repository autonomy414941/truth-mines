module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination


/-!
# An averaging argument for restricted sums

A family of N linear forms on a finite module over a ring of size 2N+1
has a large joint image at some input if every pairwise difference attains
a unit. Greedy translation then fills the ring using logarithmically many
extra labels. All counting is over finite sets.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.CirculantBases

variable {G X A : Type} [Fintype G] [Fintype X] [Fintype A]

private lemma large_image [DecidableEq G] [Nonempty X]
    (f : A → X → G) (hN : 0 < Fintype.card A)
    (hG : Fintype.card G = 2 * Fintype.card A + 1)
    (h : ∀ a b, a ≠ b →
      #{x | f a x = f b x} * Fintype.card G ≤ Fintype.card X) :
    ∃ x, Fintype.card G ≤ 6 * #(univ.image (fun a => f a x)) := by
  classical
  let hit (x : X) (a b : A) := if a ≠ b ∧ f a x = f b x then 1 else 0
  let n := Fintype.card A
  have hp (a b : A) : (∑ x, hit x a b) * (2 * n) ≤ Fintype.card X := by
    by_cases hab : a = b
    · simp [hit, hab]
    · have h' := h a b hab
      rw [hG, card_filter] at h'
      simp only [hit, ne_eq, hab, not_false_eq_true, true_and]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) h'
  have hb : ∑ x, 2 * (∑ a, ∑ b, hit x a b) ≤ ∑ _ : X, n := by
    apply Nat.le_of_mul_le_mul_right _ hN
    rw [← mul_sum, sum_comm (s := (univ : Finset X)), mul_assoc, sum_mul]
    calc
      _ = ∑ a, ∑ b, (∑ x, hit x a b) * (2 * n) := by
        simp_rw [← sum_mul]
        simp_rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset A))]
        ring
      _ ≤ ∑ _ : A, ∑ _ : A, Fintype.card X := sum_le_sum fun a _ => sum_le_sum fun b _ => hp a b
      _ = _ := by simp [n]; ring
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty hb
  let good (a : A) := ∀ b, f a x = f b x → a = b
  let S := univ.filter good
  have hs : #(univ.filter (fun a => ¬ good a)) ≤ ∑ a, ∑ b, hit x a b := by
    rw [card_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · rename_i hbad
      simp only [good, not_forall] at hbad
      obtain ⟨b, heq, hne⟩ := hbad
      exact le_trans (show 1 ≤ hit x a b by simp [hit, heq, hne])
        (single_le_sum (f := hit x a) (fun _ _ => Nat.zero_le _) (mem_univ b))
    · exact Nat.zero_le _
  have hi : #S ≤ #(univ.image (fun a => f a x)) := by
    apply card_le_card_of_injOn (fun a => f a x)
    · exact fun a _ => mem_image.mpr ⟨a, mem_univ _, rfl⟩
    · exact fun a ha b _ he => (mem_filter.mp ha).2 b he
  have he : #S + #(univ.filter (fun a => ¬ good a)) = n :=
    (card_filter_add_card_filter_not good).trans card_univ
  refine ⟨x, ?_⟩
  unfold n at *
  omega

variable [CommRing G] [AddCommGroup X] [Module G X]

/-- Inject the collision set times the ring into the domain by moving
along a direction on which the two forms differ by a unit. -/
theorem forms_image [DecidableEq G] (f : A → X → G)
    (hN : 0 < Fintype.card A) (hG : Fintype.card G = 2 * Fintype.card A + 1)
    (lin : ∀ a x y c, f a (x + c • y) = f a x + c * f a y)
    (sep : ∀ a b, a ≠ b → ∃ y, IsUnit (f a y - f b y)) :
    ∃ x, Fintype.card G ≤ 6 * #(univ.image (fun a => f a x)) := by
  classical
  refine large_image f hN hG ?_
  intro a b hab
  obtain ⟨y, hy⟩ := sep a b hab
  let S := univ.filter fun x => f a x = f b x
  let g (p : S × G) := p.1.val + p.2 • y
  have hinj : Function.Injective g := by
    rintro ⟨⟨x,hx⟩,c⟩ ⟨⟨z,hz⟩,d⟩ he
    change x + c • y = z + d • y at he
    have ha := congrArg (f a) he
    have hb := congrArg (f b) he
    rw [lin, lin, (mem_filter.mp hx).2, (mem_filter.mp hz).2] at ha
    rw [lin, lin] at hb
    have hc : c = d := by
      apply hy.mul_left_inj.mp
      linear_combination ha - hb
    subst d
    have := add_right_cancel he
    subst z
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g hinj

/-- Cover a target set by r translates whenever the uncovered cardinality
after r greedy steps is bounded by a number strictly below one. -/
theorem translations [DecidableEq G] (S U : Finset G) (hd : Fintype.card G ≤ 6 * #S)
    (r : ℕ) (hr : #U * 5 ^ r < 6 ^ r) :
    ∃ t : Fin r → G, ∀ x ∈ U, ∃ i, x - t i ∈ S := by
  classical
  induction r generalizing U with
  | zero =>
    simp at hr
    subst U
    simp
  | succ r ih =>
    let V (t : G) := U.filter fun x => x - t ∉ S
    have he (x : G) : (∑ t : G, if x - t ∉ S then 1 else 0) = Fintype.card G - #S := by
      refine (Equiv.sum_comp (Equiv.subLeft x) (fun z => if z ∉ S then (1 : ℕ) else 0)).trans ?_
      rw [← card_filter]
      rw [show univ.filter (fun z => z ∉ S) = Sᶜ by ext; simp, card_compl]
    have hsum : ∑ t, 6 * #(V t) ≤ ∑ _ : G, 5 * #U := by
      simp only [V, card_filter, ← mul_sum]
      rw [sum_comm]
      simp_rw [he]
      simp only [sum_const, smul_eq_mul, card_univ]
      nlinarith [Nat.mul_le_mul_left (#U)
        (show 6 * (Fintype.card G - #S) ≤ 5 * Fintype.card G by omega)]
    obtain ⟨t, _, ht⟩ := exists_le_of_sum_le univ_nonempty hsum
    have hnext : #(V t) * 5 ^ r < 6 ^ r := by
      rw [pow_succ, pow_succ] at hr
      nlinarith [Nat.mul_le_mul_right (5 ^ r) ht]
    obtain ⟨u, hu⟩ := ih (V t) hnext
    refine ⟨Fin.cons t u, fun x hx => ?_⟩
    by_cases h : x - t ∈ S
    · exact ⟨0, by simpa⟩
    · obtain ⟨i, hi⟩ := hu x (mem_filter.mpr ⟨hx,h⟩)
      exact ⟨i.succ, by simpa⟩

end TruthMines.Results.CirculantBases
