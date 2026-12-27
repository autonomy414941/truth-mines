module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismStarLoss
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fin.VecNotation

/-!
# Paying a parity class from a positive determinant majorant

A proposed fit is used only after verifying the pointwise inequality.
No sign condition on a slope or on the moments is needed. The selected
positive subseries can have uncertain mass, provided the omitted
nonnegative terms are charged at the common cap.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]

/-- The values used in the numerical fit. -/
def features (X Y : ℕ) (x : ι → Local) : Fin 6 → ℝ :=
  ![(X:ℝ),(Y:ℝ),(overlap x:ℝ),(overlap x:ℝ)^2,(lost x:ℝ),(missing x:ℝ)]

/-- A constant plus a linear combination of moments. -/
def plane (c : ℝ) (s z : κ → ℝ) := c + ∑ k, s k * z k

omit [Fintype J] in
theorem moment_upper (u : Finset J) (m p : J → ℝ) (z : J → κ → ℝ)
    (c : ℝ) (s : κ → ℝ)
    (hm : ∀ j ∈ u, 0 ≤ m j) (hp : ∀ j ∈ u, p j ≤ plane c s (z j)) :
    ∑ j ∈ u, m j*p j ≤ c*(∑ j ∈ u, m j) + ∑ k, s k * ∑ j ∈ u, m j * z j k := by
  calc
    _ ≤ ∑ j ∈ u, m j * plane c s (z j) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hp j hj) (hm j hj)
    _ = _ := by
      simp only [plane, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem discount (m p : J → ℝ) (z : J → κ → ℝ)
    (u : Finset J) (c R M : ℝ) (s : κ → ℝ)
    (hm : ∀ j, 0 ≤ m j) (hM : ∑ j, m j ≤ M) (hR : 0 ≤ R)
    (hp : ∀ j, p j ≤ R) (hu : ∀ j ∈ u, p j ≤ plane c s (z j)) :
    ∑ j, m j * p j ≤ R*M - max 0
      ((R-c)*(∑ j ∈ u, m j) - ∑ k, s k * ∑ j ∈ u, m j*z j k) := by
  have base := mul_le_mul_of_nonneg_left hM hR
  have pos (j : J) : 0 ≤ R*m j - m j*p j :=
    sub_nonneg.mpr (by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (hp j) (hm j))
  have all := Finset.sum_nonneg (s := Finset.univ) fun j _ => pos j
  have sub : (∑ j ∈ u, (R*m j - m j*p j)) ≤ ∑ j, (R*m j - m j*p j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ u) fun j _ _ => pos j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at sub all
  have sel := moment_upper u m p z c s (fun j _ => hm j) hu
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, max_le_iff]
  constructor
  · linarith only [all,base]
  · linarith only [sub,sel,base]

/-- An asymmetrically charged pair of prism colors. Each admissible
payment can depend on its own lower estimate of the occupied vertices. -/
theorem balance (m p q a b : ι → ℝ) (R : ℝ)
    (hm : ∀ i, 0 ≤ m i)
    (hpq : ∀ i, 2 * p i ≤ a i + b i)
    (ha : ∑ i, m i * a i ≤ R) (hb : ∑ i, m i * b i ≤ R)
    (hq : ∀ i, q i ≤ m i * p i) : ∑ i, q i ≤ R := by
  have hp (i : ι) : 2*q i ≤ m i*a i + m i*b i := by
    have h := mul_le_mul_of_nonneg_left (hpq i) (hm i)
    linarith only [h,hq i]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
  linarith only [he,ha,hb]

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismStar
