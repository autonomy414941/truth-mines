/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Mass

/-!
# A recursion for the deficit

Each branch of the backward recursion has a boundary term,
a mass term and the weighted sum of earlier deficits.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

lemma prev (A : ℕ → ℝ) (hj : 1 ≤ j) :
    rest A j = rest A (j-1) - A j := by
  simpa only [Nat.sub_add_cancel hj] using rest_step A (j-1)

/-- Contribution from positive distances in a branch of the recursion. -/
def credit (A W : ℕ → ℝ) (M : ℝ) (j : ℕ) :=
  ∑ i ∈ Icc 1 (j-1), A i * (M-W (j-i))

lemma gap_formula (A : ℕ → ℝ) (hw : W 0 = 1) (M : ℝ) (hj : 1 ≤ j) :
    M - applySeq A W j = M * rest A (j-1) - A j + credit A W M j := by
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  rw [apply_succ,hw,credit,Nat.add_sub_cancel,rest]
  simp_rw [mul_sub (A _),sum_sub_distrib,← sum_mul]
  ring

lemma gaps (w : Weights h A B W) (hj : 1 ≤ j) (hu : j ≤ h)
    (ha : d ≤ M * rest A (j-1) - A j + credit A W M j)
    (hb : d ≤ M * rest B (j-1) - B j + credit B W M j) :
    d ≤ M-W j := by
  rw [← gap_formula A w.start M hj] at ha
  rw [← gap_formula B w.start M hj] at hb
  rw [w.step _ hj hu]
  exact le_sub_comm.mpr (max_le (le_sub_comm.mp ha) (le_sub_comm.mp hb))

lemma credit_part (ha : ∀ i, 0 ≤ A i)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M) (hm : m < j) :
    ∑ i ∈ Icc 1 m, A i * (M-W (j-i)) ≤ credit A W M j := by
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun i hi _ => ?_
  have := mem_Icc.mp hi
  exact mul_nonneg (ha _) (sub_nonneg.mpr (ih _ (by omega) (by omega)))

lemma credit_nonneg (ha : ∀ i, 0 ≤ A i)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M) : 0 ≤ credit A W M j := by
  refine sum_nonneg fun i hi => ?_
  have := mem_Icc.mp hi
  exact mul_nonneg (ha _) (sub_nonneg.mpr (ih _ (by omega) (by omega)))

lemma credit_one (ha : ∀ i, 0 ≤ A i)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M) (hj : 2 ≤ j) :
    A 1 * (M-W (j-1)) ≤ credit A W M j := by
  simpa using credit_part ha ih (m := 1) hj

lemma credit_two (ha : ∀ i, 0 ≤ A i)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M) (hj : 3 ≤ j) :
    A 1 * (M-W (j-1)) + A 2 * (M-W (j-2)) ≤ credit A W M j := by
  have hc := credit_part ha ih (m := 1+1) hj
  rw [sum_Icc_succ_top (by omega), Icc_self, sum_singleton] at hc
  exact hc

/-- Conditions on the reference value used before and after the
first departure. -/
structure Target (r : ℕ) (d M : ℝ) : Prop where
  lower : 1/2 + 20*d ≤ M
  base : 1/2 + ((((r:ℝ)-1)/2)+1/10^6)*d ≤ M

namespace Long

variable (p : Long k n r A B W d t)
include p

lemma initial (z : Target r d M) (hi : 1 ≤ i) (hir : i < r) : W i ≤ M := by
  have hu := p.rmax
  rw [p.early hir,v_early t hi (by omega),p.eq]
  have hs : (i:ℝ)+1 ≤ r := by exact_mod_cast (show i+1 ≤ r by omega)
  linarith only [p.power_bound (i := i) (by omega),p.pos,z.base,
    mul_le_mul_of_nonneg_right hs p.pos.le]

lemma at_r (z : Target r d M) : rest A r/2 + 2*d/5 ≤ M-W r := by
  rw [p.weight_r,p.eq]
  have ht := mul_le_mul_of_nonneg_right (p.xsmall (by omega : r-1 ≤ r)) p.pos.le
  have he := congrArg (fun x => x*rest A r) p.eq
  linarith only [p.xr,p.power_bound (i := r) (by have := p.rmax; omega),
    p.pos,z.base,ht,he]

lemma b_gap (z : Target r d M) (hj : r < j) (hu : j ≤ n/2)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M) :
    rest B (j-1)/2 - 1/100 ≤ M * rest B (j-1) - B j + credit B W M j := by
  have hr := p.rmin
  have hh : 1/2 ≤ M := by linarith [z.lower,p.pos]
  linarith only [credit_nonneg p.f.right ih,(p.right (i := j) (by omega) hu).trans p.small_mass,
    mul_le_mul_of_nonneg_right hh (p.f.flip.rem_nonneg (i := j-1) (by omega))]

lemma left_one (z : Target r d M) (hj : 2 ≤ j) (hu : j ≤ n/2)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M) :
    rest A j + t*(M-W (j-1)-rest A (j-1)) ≤
      M * rest A (j-1) - A j + credit A W M j := by
  have hc := credit_one p.f.left ih hj
  rw [p.a1] at hc
  have hh : 1 ≤ M+t := by linarith [z.lower,p.t_lo,p.pos]
  linarith only [hc,prev A (show 1 ≤ j by omega),
    mul_le_mul_of_nonneg_right hh (p.f.rem_nonneg (i := j-1) (by omega))]

end Long

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
