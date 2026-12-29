module

public import TruthMines.Results.MetricVoting.ThreeTypes.Triple
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted ranks and interval packing

All weights can be zero. A selected mass y may only occupy part of
the mass u of an individual name.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Prefix

open Finset
open scoped Classical

variable {J : Type} [Fintype J] {u y : J → ℝ} {w : J → ℕ} {i j : J} {a b : ℝ}

def mass (u : J → ℝ) : ℝ := ∑ i, u i

def start (u : J → ℝ) (w : J → ℕ) (i : J) : ℝ := ∑ j, u j * mark (w j < w i)

def finish (u : J → ℝ) (w : J → ℕ) (i : J) : ℝ := start u w i + u i

theorem mass_nn (h : ∀ i, 0 ≤ u i) : 0 ≤ mass u := sum_nonneg fun i _ => h i

theorem start_nn (h : ∀ i, 0 ≤ u i) (w : J → ℕ) (i : J) : 0 ≤ start u w i :=
  sum_nonneg fun j _ => mul_nonneg (h j) (mark_nonneg _)

theorem finish_nn (h : ∀ i, 0 ≤ u i) (w : J → ℕ) (i : J) : 0 ≤ finish u w i :=
  add_nonneg (start_nn h w i) (h i)

theorem finish_eq (u : J → ℝ) (hw : Function.Injective w) (i : J) :
    finish u w i = ∑ j, u j * mark (w j ≤ w i) := by
  have H : u i = ∑ j, if j = i then u j else 0 := by simp
  unfold finish start
  rw [H,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (w j) (w i) with h|h|h
  · have ne := mt (congrArg w) h.ne
    simp [ne,mark,h,h.le]
  · have := hw h
    subst j
    simp [mark]
  · have ne := mt (congrArg w) h.ne'
    simp [mark,ne,h.not_gt,h.not_ge]

theorem finish_le (hu : ∀ i, 0 ≤ u i) (hw : Function.Injective w) (i : J) :
    finish u w i ≤ mass u := by
  rw [finish_eq u hw]
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (hu j) (mark_one _)

theorem before (hu : ∀ i, 0 ≤ u i) (hw : Function.Injective w) (h : w i < w j) :
    finish u w i ≤ start u w j := by
  rw [finish_eq u hw]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mark_mono fun hv => lt_of_le_of_lt hv h) (hu k)

theorem start_mono (hu : ∀ i, 0 ≤ u i) (h : w i ≤ w j) :
    start u w i ≤ start u w j :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mark_mono fun hv => lt_of_lt_of_le hv h) (hu k)

theorem first_moment (hu : ∀ i, 0 ≤ u i) (w : J → ℕ) :
    ∑ i, u i * start u w i ≤ (mass u)^2/2 := by
  have h : (∑ i, ∑ j, u i * (u j * mark (w j < w i))) +
      (∑ j, ∑ i, u j * (u i * mark (w i < w j))) ≤ mass u * mass u := by
    conv_lhs => rhs; rw [sum_comm]
    unfold mass
    rw [← sum_add_distrib,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hp : mark (w j < w i) + mark (w i < w j) ≤ 1 := by
      unfold mark
      split_ifs <;> norm_num
      omega
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg (hu i) (hu j))]
  simp only [start,mul_sum]
  linarith only [h]

theorem exists_pos (ha : 0 < mass u) : ∃ i, 0 < u i := by
  by_contra! h
  exact ha.not_ge (sum_nonpos fun i _ => h i)

/-- Selected weight in an interval fits in its length. -/
theorem pack (hu : ∀ i, 0 ≤ u i) (_hy : ∀ i, 0 ≤ y i) (le : ∀ i, y i ≤ u i)
    (hw : Function.Injective w) (hab : a ≤ b)
    (lo : ∀ i, 0 < y i → a ≤ start u w i) (hi : ∀ i, 0 < y i → finish u w i ≤ b) :
    mass y ≤ b-a := by
  by_cases h : 0 < mass y
  · let Q := univ.filter (fun i => 0 < y i)
    obtain ⟨i,hi'⟩ := exists_pos h
    have ne : Q.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
    obtain ⟨l,hl,hlo⟩ := Q.exists_min_image w ne
    obtain ⟨r,hr,hhi⟩ := Q.exists_max_image w ne
    have h₀ := lo l (mem_filter.mp hl).2
    have h₁ := hi r (mem_filter.mp hr).2
    have h₂ : mass y ≤ finish u w r - start u w l := by
      rw [finish_eq u hw r]
      unfold start
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro k _
      by_cases hk : 0 < y k
      · have hk' : k ∈ Q := mem_filter.mpr ⟨mem_univ _,hk⟩
        simpa [mark,hhi k hk',(hlo k hk').not_gt] using le k
      · apply le_trans (le_of_not_gt hk)
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (mark_mono fun hkl => (hkl.trans_le (hlo r hr)).le) (hu k))
    linarith
  exact le_trans (le_of_not_gt h) (sub_nonneg.mpr hab)

theorem end_moment (hu : ∀ i, 0 ≤ u i) (hy : ∀ i, 0 ≤ y i) (le : ∀ i, y i ≤ u i)
    (hw : Function.Injective w)
    (hi : ∀ i, 0 < y i → finish u w i ≤ b) :
    ∑ i, y i * start u w i ≤ mass y * b - (mass y)^2/2 := by
  have h (i : J) (hp : 0 < y i) : start u w i ≤ b - mass y + start y w i := by
    let z := fun j => y j * mark (w i ≤ w j)
    have h₁ : ∀ j, 0 ≤ z j := fun j => mul_nonneg (hy j) (mark_nonneg _)
    have h₂ (j : J) : z j ≤ y j := mul_le_of_le_one_right (hy j) (mark_one _)
    have h₃ : mass z + start y w i = mass y := by
      unfold mass start
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rcases lt_or_ge (w j) (w i) with h|h <;> simp [z,mark,h,not_lt.mpr,not_le.mpr]
    have h₄ (j : J) (hj : 0 < z j) : start u w i ≤ start u w j := by
      apply start_mono hu
      by_contra! h
      simp [z,mark,h.not_ge] at hj
    have h₅ := pack hu h₁ (fun j => (h₂ j).trans (le j)) hw
      (le_trans (le_add_of_nonneg_right (hu i)) (hi i hp)) h₄
      (fun j hj => hi j (hj.trans_le (h₂ j)))
    linarith only [h₃,h₅]
  have h' : (∑ i, y i * start u w i) ≤
      ∑ i, (y i * (b-mass y) + y i * start y w i) := by
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    rcases (hy i).eq_or_lt with he|hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (h i hp) hp.le
  rw [sum_add_distrib,← sum_mul] at h'
  change _ ≤ mass y * _ + _ at h'
  linarith only [h',first_moment hy w]

end TruthMines.MetricVoting.ThreeTypes.Prefix

end
