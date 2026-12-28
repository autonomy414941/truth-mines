/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Scaled

/-!
# Localizing the first alphabet split

Shift each interior term of total degree n one or two steps into the
tail. The two groups below may overlap, but **within** a group every
charged entry is distinct. This gives a loss large enough to rule out
even a single extra symbol in the smaller part of the alphabet.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

open Finset
noncomputable section

def tailMass (n : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ p ∈ tailIndexSet n, a p.1 * b p.2

private lemma product_bound {x y A B L R : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (h1 : x ≤ A + L) (h2 : y ≤ B + R) :
    x*y ≤ y*A + x*B + L*R := by
  by_cases hx' : x ≤ A
  · nlinarith
  by_cases hy' : y ≤ B
  · nlinarith
  linarith [mul_le_mul (show x-A ≤ L by linarith) (show y-B ≤ R by linarith)
    (by linarith) hl, mul_nonneg ha hb]

namespace Scaled

variable {n : ℕ} {a b : ℕ → ℝ} (f : Scaled n a b)
include f

lemma tail_nonneg : 0 ≤ tailMass n a b := by
  refine sum_nonneg fun p hp => mul_nonneg (f.left _) (f.right _ ?_ ?_)
  all_goals
    simp only [tailIndexSet, mem_filter, mem_product, mem_Icc] at hp
    omega

private lemma group_bound (S T : Finset ℕ) (g h : ℕ → ℕ × ℕ)
    (hg : ∀ i ∈ S, g i ∈ tailIndexSet n) (hh : ∀ i ∈ T, h i ∈ tailIndexSet n)
    (hgi : Function.Injective g) (hhi : Function.Injective h)
    (hd : ∀ i ∈ S, ∀ j ∈ T, g i ≠ h j) :
    (∑ i ∈ S, a (g i).1 * b (g i).2) + (∑ i ∈ T, a (h i).1 * b (h i).2) ≤
      tailMass n a b := by
  let w := fun p : ℕ × ℕ => a p.1 * b p.2
  have hd' : Disjoint (S.image g) (T.image h) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨j, hj, he⟩ := mem_image.mp hq
    exact hd i hi j hj he.symm
  have hsub : S.image g ∪ T.image h ⊆ tailIndexSet n := by
    intro p hp
    rcases mem_union.mp hp with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
      exact hg i hi
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h2
      exact hh j hj
  have he : ∑ p ∈ S.image g ∪ T.image h, w p ≤ tailMass n a b := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      mul_nonneg (f.left _) (f.right _ ?_ ?_)
    all_goals
      simp only [tailIndexSet, mem_filter, mem_product, mem_Icc] at hp
      omega
  rw [sum_union hd', sum_image hgi.injOn, sum_image hhi.injOn] at he
  exact he

private lemma shift_bound {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hn : i + j = n) :
    a 1 * b 1 * (a i * b j) ≤
      a 1 * (a (i+1) * b j) + b 1 * (a i * b (j+1)) + a (j+1) * b (i+1) := by
  have hh : ∀ k : ℕ, 1 ≤ k → k+1 < n → ∀ t ∈ Icc 1 k,
      a t * b (k+1-t) ≤ a (k+1) + b (k+1) := by
    intro k hk hkn t ht
    have hs := f.step (k+1) (by omega) hkn.le
    rw [ite_eq_left hkn, Nat.add_sub_cancel, add_comm] at hs
    rw [hs]
    refine single_le_sum (f := fun m => a m * b (k+1-m)) ?_ ht
    intro m hm
    have := mem_Icc.mp hm
    exact mul_nonneg (f.left _) (f.right _ (by omega) (by omega))
  have h1 := hh i (by omega) (by omega) i (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have h2 := hh j (by omega) (by omega) 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [show i+1-i = 1 by omega] at h1
  rw [Nat.add_sub_cancel, add_comm] at h2
  have hx := mul_nonneg (f.left i) (f.right 1 le_rfl (by omega))
  have hy := mul_nonneg (f.left 1) (f.right j (by omega) (by omega))
  linarith only [product_bound hx hy (f.left (i+1)) (f.right (j+1) (by omega) (by omega))
    (f.right (i+1) (by omega) (by omega)) (f.left (j+1)) h1 h2]

private lemma first_group :
    (1-a 1) * b (n-1) + ∑ i ∈ Icc 2 (n-2), a (i+1) * b (n-i) ≤ tailMass n a b := by
  rw [← f.total_two, sum_mul]
  refine f.group_bound (Icc 2 (n-1)) (Icc 2 (n-2))
    (fun i => (i,n-1)) (fun i => (i+1,n-i)) ?_ ?_ ?_ ?_ ?_
  · simp only [tailIndexSet, mem_Icc, mem_filter, mem_product]; intros; omega
  · simp only [tailIndexSet, mem_Icc, mem_filter, mem_product]; intros; omega
  · intro i j he; exact (Prod.mk.inj he).1
  · intro i j he; exact Nat.succ.inj (Prod.mk.inj he).1
  · simp only [mem_Icc, ne_eq, Prod.mk.injEq]; intros; omega

private lemma second_group (hy : b 1 ≤ 1) :
    b 1 * (∑ i ∈ Icc 2 (n-2), a i * b (n-i+1)) +
      (∑ i ∈ Icc 2 (n-2), a (n-i+1) * b (i+1)) ≤ tailMass n a b := by
  have hs : 0 ≤ ∑ i ∈ Icc 2 (n-2), a i * b (n-i+1) := by
    refine sum_nonneg fun i hi => ?_
    have := mem_Icc.mp hi
    exact mul_nonneg (f.left _) (f.right _ (by omega) (by omega))
  refine (add_le_add_left (mul_le_of_le_one_left hs hy) _).trans ?_
  refine f.group_bound (Icc 2 (n-2)) (Icc 2 (n-2))
    (fun i => (i,n-i+1)) (fun i => (n-i+1,i+1)) ?_ ?_ ?_ ?_ ?_
  · simp only [tailIndexSet, mem_Icc, mem_filter, mem_product]; intros; omega
  · simp only [tailIndexSet, mem_Icc, mem_filter, mem_product]; intros; omega
  · intro i j he; exact (Prod.mk.inj he).1
  · intro i j he; exact Nat.succ.inj (Prod.mk.inj he).2
  · simp only [mem_Icc, ne_eq, Prod.mk.injEq]; intros; omega

/-- The extra endpoint consumes the remaining entries in column n−1 of
the first group. -/
private lemma tail_fraction (hlast : a (n-1) = 0) (hy : b 1 ≤ 1) {c : ℝ}
    (hc : c ≤ 1-a 1) (hc' : c ≤ a 1 * b 1) :
    c * b n ≤ (1+a 1) * tailMass n a b := by
  have hn := f.length
  have hobj : b n = a 1 * b (n-1) + ∑ i ∈ Icc 2 (n-2), a i * b (n-i) := by
    have hh := f.step n (by omega) le_rfl
    have hi : Icc 1 (n-1) = insert 1 (insert (n-1) (Icc 2 (n-2))) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [ite_eq_right (by omega), add_zero, hi, sum_insert (by simp; omega),
      sum_insert (by simp; omega), hlast, zero_mul, zero_add] at hh
    exact hh
  have hs : ∑ i ∈ Icc 2 (n-2), c * (a i * b (n-i)) ≤
      ∑ i ∈ Icc 2 (n-2), (a 1 * (a (i+1) * b (n-i)) + b 1 * (a i * b (n-i+1)) +
        a (n-i+1) * b (i+1)) := by
    refine sum_le_sum fun i hi => ?_
    have := mem_Icc.mp hi
    exact (mul_le_mul_of_nonneg_right hc' (mul_nonneg (f.left _) (f.right _ (by omega)
      (by omega)))).trans (f.shift_bound (by omega) (by omega) (by omega))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  rw [hobj]
  linarith only [hs, mul_le_mul_of_nonneg_left f.first_group (f.left 1), f.second_group hy,
    mul_le_mul_of_nonneg_right hc (mul_nonneg (f.left 1)
      (f.right (n-1) (by omega) (by omega)))]

/-- At least half the normalized amount by which the first left part
falls short, up to the cap `u+z`, is lost to the tail. -/
lemma loss {u d z : ℝ} (h : Scale n u d z) (hlast : a (n-1) = 0)
    (hs : a 1 + b 1 = 1+d) (ho : b 1 ≤ a 1) (hD : b n + tailMass n a b = d)
    (hshort : u+z ≤ 1-a 1) : b n ≤ (1 - (u+z)/2) * d := by
  have hn := f.length
  have hy : b 1 ≤ 1 := by linarith [h.upper]
  have hxy : u+z ≤ a 1 * b 1 := by
    have hu := h.nonneg
    have hz := h.pos
    have hd := h.dpos
    have hc : u+z ≤ 2*z := by linarith [h.small]
    have hc' : (u+z) * (d+u+z) ≤ d := by
      calc
        _ ≤ (2*z) * (3*d) := mul_le_mul hc (by linarith [h.lower]) (by positivity)
          (by positivity)
        _ ≤ d := by nlinarith [h.z11]
    have hx : 0 ≤ a 1 - (d+u+z) := by linarith
    linarith [mul_nonneg hx (sub_nonneg.mpr hshort), congrArg (fun w => a 1 * w) hs]
  have ht := f.tail_fraction hlast hy hshort hxy
  have hh := mul_le_mul_of_nonneg_right hshort f.tail_nonneg
  linarith only [ht, hh, hD, congrArg (fun w => (u+z)*w) hD]

end Scaled

namespace Scale

variable {n : ℕ} {u d z : ℝ} (h : Scale n u d z)
include h

/-- The rounded value is large enough both to localize the first split
and to control the last coefficients in the compression argument. -/
lemma round_lower {p : ℝ} (hp : 0 ≤ p) (hlo : p ≤ u) (hhi : u ≤ p + z^2) :
    max (9/10*d) ((1 - (u+z)/2)*d) ≤ max (trial u d p n) (trial u d (p+z^2) n) := by
  have hd := h.dpos
  have hn := h.length
  have hbase : (1-u+u^2*(1-u))*d ≤ trial u d u n := by
    have h1 := trial_same u d (n-1)
    have h2 := trial_same u d (n-2)
    rw [show n-1+1 = n by omega] at h1
    rw [show n-2+1 = n-1 by omega] at h2
    rw [h1, h2]
    linarith only [mul_le_mul_of_nonneg_left (h.trial_lower (m := n-2) (by omega))
      (sq_nonneg u)]
  have he := h.round hp hlo hhi
  have hmin := mul_le_mul_of_nonneg_left (min_le_right (u-p) (z^2/4)) hd.le
  have hl : max (9/10 : ℝ) (1-(u+z)/2) ≤ 1-u+u^2*(1-u)-3/20*z^2 := by
    have hh : 11/12 * u^2 ≤ u^2*(1-u) := by
      linarith [mul_le_mul_of_nonneg_left h.u12 (sq_nonneg u)]
    have hz : z^2 ≤ 1/121 := by nlinarith [h.pos, h.z11]
    refine max_le (by linarith [h.u12, sq_nonneg u]) ?_
    have hz' : z^2 - u^2 ≤ (z-u) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h.small) (show 0 ≤ 1-(z+u) by
        linarith [h.u12, h.z11])]
    linarith [h.small, sq_nonneg u]
  rw [← max_mul_of_nonneg _ _ hd.le]
  linarith only [hbase, he, hmin, mul_le_mul_of_nonneg_right hl hd.le]

end Scale
end

end TruthMines.NonOverlappingCodes.TwoLevel
