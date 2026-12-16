import TruthMines.ExponentialRank.Probability

/-! Any predicate closed under subtraction in one slot at a time has
largest mass on the unshifted product of additive subgroups. Averaging over
all translates then compares the restricted mass to the unrestricted one. -/

namespace TruthMines.ExponentialRank
open Finset Function
open scoped Classical
noncomputable section

private theorem fiber {X : Type} [AddCommGroup X] [Fintype X] (p q : X → Prop)
    (h : ∀ a b, p a → p b → q (a-b)) :
    (∑ a, if p a then (1 : ℝ) else 0) ≤ ∑ a, if q a then (1 : ℝ) else 0 := by
  by_cases hp : ∃ b, p b
  · obtain ⟨b,hb⟩ := hp
    rw [← (Equiv.subRight b).sum_comp (fun a => if q a then (1 : ℝ) else 0)]
    apply sum_le_sum
    intro a _
    by_cases ha : p a
    · simp [ha, h a b ha hb]
    · simp [ha]; split <;> simp
  · push Not at hp
    simp [hp, sum_boole]

variable {S : Type} [DecidableEq S] {X Y : S → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

def Separate (p : (∀ i, X i) → Prop) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → p x → p y → p (update x i (x i - y i))

variable [Fintype S] [∀ i, Fintype (Y i)]
variable {p : (∀ i, X i) → Prop} (hp : Separate p)
variable (f : ∀ i, Y i →+ X i)
include hp

private theorem clear_slot (x : ∀ i, X i) (i : S) :
    (∑ y : ∀ i, Y i, if p (fun j => x j + f j (y j)) then (1 : ℝ) else 0) ≤
    ∑ y : ∀ i, Y i, if p (fun j => update x i 0 j + f j (y j)) then (1 : ℝ) else 0 := by
  let e := (Equiv.piSplitAt i Y).symm
  rw [← e.sum_comp, ← e.sum_comp (fun y =>
    if p (fun j => update x i 0 j + f j (y j)) then (1 : ℝ) else 0),
    Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (s := univ)
      (f := fun a b => if p (fun j => update x i 0 j + f j (e (a,b) j)) then (1 : ℝ) else 0)]
  apply sum_le_sum
  intro b _
  let z := fun a j => x j + f j (e (a,b) j)
  apply fiber
  intro u v hu hv
  have he : ∀ j, j ≠ i → z u j = z v j := by
    intro j hj
    simp [z, e, Equiv.piSplitAt_symm_apply, hj]
  have hs : update (z u) i (z u i - z v i) =
      fun j => update x i 0 j + f j (e (u-v,b) j) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [z, e, Equiv.piSplitAt_symm_apply, add_sub_add_left_eq_sub]
    · simp [z, e, Equiv.piSplitAt_symm_apply, hj]
  rw [← hs]
  exact hp i _ _ he hu hv

private theorem best_translate (x : ∀ i, X i) :
    (∑ y : ∀ i, Y i, if p (fun j => x j + f j (y j)) then (1 : ℝ) else 0) ≤
    ∑ y : ∀ i, Y i, if p (fun j => f j (y j)) then (1 : ℝ) else 0 := by
  suffices hh : ∀ s : Finset S, ∀ v : ∀ i, X i, (∀ j, j ∉ s → v j = 0) →
      (∑ y : ∀ i, Y i, if p (fun j => v j + f j (y j)) then (1 : ℝ) else 0) ≤
        ∑ y : ∀ i, Y i, if p (fun j => f j (y j)) then (1 : ℝ) else 0 from
    hh univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro v hv; simp at hv; simp [hv]
  | @insert i s hi ih =>
    intro v hv
    refine le_trans (clear_slot hp f v i) (ih (update v i 0) ?_)
    intro j hj
    by_cases h : j = i
    · subst j; exact update_self _ _ _
    · rw [update_of_ne h]
      exact hv j (by simp [h, hj])

theorem restrict_chance [∀ i, Fintype (X i)] :
    chance p ≤ chance (fun y : ∀ i, Y i => p (fun j => f j (y j))) := by
  unfold chance
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_pos)).mpr
  have h := sum_le_sum (s := (univ : Finset (∀ j, X j))) fun x _ => best_translate hp f x
  rw [sum_comm] at h
  have he : ∀ y : ∀ i, Y i,
      (∑ x : ∀ i, X i, if p (fun j => x j + f j (y j)) then (1 : ℝ) else 0) =
        ∑ x, if p x then (1 : ℝ) else 0 :=
    fun y => Equiv.sum_comp (Equiv.addRight (fun j => f j (y j))) (fun x => if p x then 1 else 0)
  simp_rw [he] at h
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using h

end
end TruthMines.ExponentialRank
