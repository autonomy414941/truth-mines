module

public import TruthMines.Results.BicyclicCoinvariants.Iteration

/-!
# Reduction to a linear cyclic recurrence
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {a b d n : ℕ}

section
variable {A : Type} [AddCommGroup A]

theorem end_mul (u v : AddMonoid.End A) (x : A) : (u*v) x = u (v x) := rfl

theorem end_sub (u v : AddMonoid.End A) (x : A) : (u-v) x = u x - v x := rfl

theorem end_add (u v : AddMonoid.End A) (x : A) : (u+v) x = u x + v x := rfl

theorem end_one (x : A) : (1 : AddMonoid.End A) x = x := rfl

theorem end_sum {ι : Type} (u : ι → AddMonoid.End A) (t : Finset ι) (x : A) :
    (∑ i ∈ t, u i) x = ∑ i ∈ t, u i x := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; rfl
  | @insert i t hi ih => rw [sum_insert hi, sum_insert hi, end_add, ih]

theorem unit_end {u : AddMonoid.End A} (h : IsUnit u) : Function.Injective u := by
  obtain ⟨v, hv⟩ := h.exists_left_inv
  intro x y he
  have H := congrArg v he
  rw [← end_mul, ← end_mul, hv] at H
  exact H

theorem commute_on {u v : AddMonoid.End A} (h : Commute u v) (x : A) :
    u (v x) = v (u x) := by
  rw [← end_mul, h.eq, end_mul]

private theorem equal_powers {u v : AddMonoid.End A} (h : Commute u v)
    {x : A} (he : u x = v x) (k : ℕ) : (u^k) x = (v^k) x := by
  induction k with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ u, end_mul, he, commute_on (h.pow_left k), ih, ← end_mul, ← pow_succ']

private theorem descend_nilpotent (u D v : AddMonoid.End A) (hu : ∃ k : ℕ, u^k = 0)
    (hc : Commute D u) (hv : Commute u v) (hs : ∀ x, u (u x) = v (u x) → (D x = 0 ↔ u x = v x))
    (x : A) : D x = 0 ↔ u x = v x := by
  refine ⟨fun hd ↦ ?_, fun he ↦ (hs x ?_).mpr he⟩
  · obtain ⟨k, hk⟩ := hu
    suffices ht : ∀ m, (u^m) x = 0 → u x = v x from ht k (by rw [hk]; rfl)
    intro m
    induction m generalizing x with
    | zero =>
      intro hm
      rw [pow_zero, end_one] at hm
      rw [hm, map_zero, map_zero]
    | succ m ih =>
      intro hm
      rw [pow_succ, end_mul] at hm
      exact (hs x (ih (u x) (by rw [commute_on hc, hd, map_zero]) hm)).mp hd
  · rw [← commute_on hv, he]
end

private theorem sub_one_comm {R : Type} [Ring R] {x z : R} (h : Commute x z) :
    Commute (x-1) z := h.sub_left (Commute.one_left _)

private theorem poly_comm {R : Type} [Ring R] (X T : R) (E : Fin d → R)
    (ht : Commute X T) (he : ∀ i, Commute X (E i)) :
    Commute (X - (T + ∑ i, E i * X^(i.val+2))) X :=
  (Commute.refl _).sub_left (ht.symm.add_left
    (Commute.sum_left _ _ _ (fun i _ ↦ (he i).symm.mul_left ((Commute.refl _).pow_left _))))

private theorem delta_comm (Z : Mat p s) :
    Commute (rotate p s a b n - 1) (blocks a b n Z) := by
  have h : Commute (rotate p s a b n) (blocks a b n Z) := by
    show _ * _ = _ * _
    rfl
  exact sub_one_comm (x := rotate p s a b n) (z := blocks a b n Z) h

private theorem rel_comm (T : Mat p s) (E : Fin d → Mat p s) :
    Commute (relation T E a b n) (rotate p s a b n - 1) := by
  exact poly_comm (rotate p s a b n - 1) (blocks a b n T) (fun i ↦ blocks a b n (E i))
    (delta_comm T) (fun i ↦ delta_comm (E i))

private theorem delta_step (T F : Mat p s) (E : Fin d → Mat p s)
    (f : Columns p s a b n) (h : (rotate p s a b n - 1) ((rotate p s a b n - 1) f) =
      blocks a b n F ((rotate p s a b n - 1) f)) :
    relation T E a b n f = blocks a b n (1 - correction E F) ((rotate p s a b n - 1) f)
      - blocks a b n T f := by
  let X := rotate p s a b n - 1
  have hi (i : Fin d) :
      (blocks a b n (E i) * X^(i.val+2)) f =
        blocks a b n (E i * F^(i.val+1)) (X f) := by
    rw [pow_succ X (i.val+1), end_mul, end_mul,
      equal_powers (delta_comm F) h, map_mul, map_pow, end_mul]
  change (X - (blocks a b n T + ∑ i, blocks a b n (E i) * X^(i.val+2))) f = _
  rw [end_sub, end_add, end_sum, correction, map_sub, map_one,
    map_sum, end_sub 1, end_one, end_sum, sum_congr rfl (fun i _ ↦ hi i)]
  unfold X
  abel

/-- On this finite module, the higher powers of the cyclic difference
can be eliminated without dividing by any group order. -/
theorem linearize (T F : Mat p s) (E : Fin d → Mat p s)
    (hz : residue F = 0)
    (he : act b n ((1 - correction E F)*F) = act b n T)
    (f : Columns p s a b n) :
    relation T E a b n f = 0 ↔ (rotate p s a b n - 1) f = blocks a b n F f := by
  apply descend_nilpotent _ _ _ ⟨_, nilpotent_rotate⟩ (rel_comm T E) (delta_comm F)
  intro g hg
  have hu : IsUnit (1 - correction E F) := unit_one (by simp [correction_zero E hz])
  rw [delta_step T F E g hg, sub_eq_zero, ← blocks_eq (a := a) he, map_mul, end_mul,
    (unit_end (hu.map (blocks a b n))).eq_iff]

end TruthMines.Results.BicyclicCoinvariants
