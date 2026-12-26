module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Mixed finite differences and their divisibilities. A difference in variable
`j` always gains `w j` powers. A product of `m` functions initially vanishing
to order `h` retains at least `m - s.card` of those factors after taking the
differences in `s`. -/

@[expose] public section

namespace TruthMines.Results.ReciprocalEulerInversion

open Finset

variable {R : Type*} [CommRing R]

def diff (f : Finset ℕ → R) (b s : Finset ℕ) : R :=
  ∑ u ∈ s.powerset, (-1 : R) ^ (s \ u).card * f (b ∪ u)

@[simp] theorem diff_empty (f : Finset ℕ → R) (b : Finset ℕ) :
    diff f b ∅ = f b := by simp [diff]

theorem diff_insert (f : Finset ℕ → R) (b s : Finset ℕ) (i : ℕ) (hi : i ∉ s) :
    diff f b (insert i s) = diff f (insert i b) s - diff f b s := by
  unfold diff
  rw [sum_powerset_insert hi, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  have h : i ∉ u := fun h ↦ hi (mem_powerset.mp hu h)
  have h' : i ∉ s \ u := fun h ↦ hi (mem_sdiff.mp h).1
  rw [insert_sdiff_of_notMem _ h, insert_sdiff_insert, sdiff_insert,
      erase_eq_of_notMem h', card_insert_of_notMem h', union_insert, insert_union, pow_succ]
  ring

theorem diff_mul (f g : Finset ℕ → R) (b s : Finset ℕ) :
    diff (fun u ↦ f u * g u) b s =
      ∑ v ∈ s.powerset, diff f b v * diff g (b ∪ v) (s \ v) := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i s hi ih =>
    rw [diff_insert _ _ _ _ hi, ih, ih, sum_powerset_insert hi, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun v hv ↦ ?_
    have h : i ∉ v := fun h ↦ hi (mem_powerset.mp hv h)
    have h' : i ∉ s \ v := fun h ↦ hi (mem_sdiff.mp h).1
    rw [insert_sdiff_of_notMem _ h, insert_sdiff_insert, sdiff_insert, erase_eq_of_notMem h',
      union_insert, insert_union, diff_insert _ _ _ _ h, diff_insert _ _ _ _ h']
    ring

theorem diff_const (c : R) (b s : Finset ℕ) (hs : s.Nonempty) :
    diff (fun _ ↦ c) b s = 0 := by
  obtain ⟨i, hi⟩ := hs
  conv_lhs => arg 3; rw [← insert_erase hi]
  rw [diff_insert _ _ _ _ (notMem_erase _ _)]
  simp [diff]

variable (π : R) (w : ℕ → ℕ) (h : ℕ) (t : Finset ℕ)

def orderBound (m : ℕ) (f : Finset ℕ → R) : Prop :=
  ∀ b s, b ∪ s ⊆ t → Disjoint b s →
    π ^ ((∑ i ∈ s, w i) + (m - s.card) * h) ∣ diff f b s

theorem orderBound_const (m : ℕ) (c : R) (hc : π ^ (m * h) ∣ c) :
    orderBound π w h t m (fun _ ↦ c) := by
  intro b s _ _
  rcases s.eq_empty_or_nonempty with he|hne
  · simpa [he] using hc
  · rw [diff_const _ _ _ hne]
    apply dvd_zero

theorem orderBound_add (m : ℕ) {f g : Finset ℕ → R}
    (hf : orderBound π w h t m f) (hg : orderBound π w h t m g) :
    orderBound π w h t m (fun u ↦ f u + g u) := by
  intro b s hs hd
  unfold diff
  simp only [mul_add, sum_add_distrib]
  exact dvd_add (hf b s hs hd) (hg b s hs hd)

theorem orderBound_mul (m n : ℕ) {f g : Finset ℕ → R}
    (hf : orderBound π w h t m f) (hg : orderBound π w h t n g) :
    orderBound π w h t (m + n) (fun u ↦ f u * g u) := by
  intro b s hs hd
  rw [diff_mul]
  refine dvd_sum fun v hv ↦ ?_
  have hv' := mem_powerset.mp hv
  have hf' := hf b v ((union_subset_union_right hv').trans hs) (hd.mono_right hv')
  have hg' := hg (b ∪ v) (s \ v) (by rw [union_assoc, union_sdiff_of_subset hv']; exact hs)
    (disjoint_union_left.mpr ⟨hd.mono_right sdiff_subset, disjoint_sdiff_self_right⟩)
  refine dvd_trans ?_ (mul_dvd_mul hf' hg')
  rw [← pow_add, add_add_add_comm, add_comm (∑ i ∈ v, w i), sum_sdiff hv', ← Nat.add_mul]
  apply pow_dvd_pow
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have := card_sdiff_add_card_eq_card hv'
  omega

theorem orderBound_prod (m : ℕ) (f : ℕ → Finset ℕ → R) (a : Finset ℕ)
    (hf : ∀ i ∈ a, orderBound π w h t m (f i)) :
    orderBound π w h t (a.card * m) (fun u ↦ ∏ i ∈ a, f i u) := by
  induction a using Finset.induction_on with
  | empty =>
    simpa using orderBound_const π w h t 0 1 (by simp)
  | @insert i a hi ih =>
    simp only [forall_mem_insert] at hf
    simp only [card_insert_of_notMem hi, Nat.succ_mul, add_comm (a.card * m), prod_insert hi]
    exact orderBound_mul π w h t _ _ hf.1 (ih hf.2)

theorem diff_monomial (x : ℕ → R) (b s : Finset ℕ) (hd : Disjoint b s) :
    diff (fun u ↦ ∏ i ∈ u, x i) b s = (∏ i ∈ b, x i) * ∏ i ∈ s, (x i - 1) := by
  simp only [sub_eq_add_neg, prod_add, mul_sum, prod_const, diff]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [prod_union (hd.mono_right (mem_powerset.mp hu))]
  ring

theorem orderBound_monomial (x : ℕ → R) (hw : ∀ i ∈ t, h ≤ w i)
    (hx : ∀ i ∈ t, π ^ w i ∣ x i - 1) :
    orderBound π w h t 1 (fun u ↦ (∏ i ∈ u, x i) - 1) := by
  intro b s hs hd
  rcases s.eq_empty_or_nonempty with he|hne
  · subst s
    simp only [union_empty] at hs
    simp only [diff_empty, sum_empty, card_empty, Nat.sub_zero, one_mul, zero_add]
    clear hd
    induction b using Finset.induction_on with
    | empty => simp
    | @insert i b hi ih =>
      have hit := hs (mem_insert_self i b)
      rw [prod_insert hi, show ∀ r z : R, r * z - 1 = r * (z - 1) + (r - 1) by intros; ring]
      exact dvd_add (dvd_mul_of_dvd_right (ih (fun _ hj ↦ hs (mem_insert_of_mem hj))) _) ((pow_dvd_pow π (hw i hit)).trans (hx i hit))
  · have hdiff : diff (fun u ↦ (∏ i ∈ u, x i) - 1) b s =
        diff (fun u ↦ ∏ i ∈ u, x i) b s - diff (fun _ ↦ (1 : R)) b s := by
      simp only [diff, mul_sub, sum_sub_distrib]
    rw [hdiff, diff_const _ _ _ hne, sub_zero, diff_monomial x b s hd,
      Nat.sub_eq_zero_of_le (card_pos.mpr hne), zero_mul, add_zero, ← prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _ fun i hi ↦
      hx i (hs (mem_union_right _ hi))) _

end TruthMines.Results.ReciprocalEulerInversion
