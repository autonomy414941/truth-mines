/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Support

/-!
# Change of representative in the spherical chart

The row translations disappear from the coupled argument. What
remains is a unit and an error in the smaller of the two balls.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open IsUltrametricDist
open scoped Classical

variable {x : Base} {w w' : Angles v} {y y' : Triple v} {d d' ε : LocalField v}
  {u s t : Triple v}

public lemma box_change (J : Orders) (hb : ∀ i, x.b i - x.a i ≤ J i)
    (hu : ∀ i, ‖u i‖ = 1) (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hy : ∀ i, y' i = (u i)⁻¹ * y i - s i +
      power v ((x.a i : ℤ) - x.b i) * t i) :
    y' ∈ box v J ↔ y ∈ box v J := by
  rw [mem_box,mem_box]
  apply forall_congr'
  intro i
  have ht' : ‖power v ((x.a i : ℤ) - x.b i) * t i‖ ≤ v.step ^ J i := by
    rw [norm_mul,norm_power]
    apply (mul_le_of_le_one_right (zpow_pos v.step_pos _).le (ht i)).trans
    rw [← zpow_natCast,step_cmp]
    have := hb i
    omega
  have hs' : ‖-s i‖ ≤ v.step ^ J i := by
    rw [norm_neg]
    exact (hs i).trans (one_le_pow₀ v.one_lt_step.le)
  rw [hy,translate_bound v ht',sub_eq_add_neg,translate_bound v hs',norm_mul,norm_inv,hu,
    inv_one,one_mul]

private lemma disk_change {n : ℤ} (hε : ‖ε‖ = 1)
    {z z' a : LocalField v} (hz : z' = ε*z + a) (ha : ‖a‖ ≤ v.step ^ n) :
    disk v n z' = disk v n z := by
  simp only [disk_apply,hz,translate_bound v ha,norm_mul,hε,one_mul]

public lemma shift_final (x : Base) (w' : Angles v) (hs : ∀ i, ‖s i‖ ≤ 1) :
    ‖∑ i, fiber v x w' i * s i‖ ≤ 1 := by
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul,norm_fiber]
  exact (mul_le_of_le_one_right (zpow_pos v.step_pos _).le (hs i)).trans
    (zpow_le_one_of_nonpos₀ v.one_lt_step.le (by omega))

public lemma change_joint (hu : ∀ i, ‖u i‖ = 1)
    (hw : ∀ i, fiber v x w' i = ε * u i * fiber v x w i)
    (hy : ∀ i, y' i = (u i)⁻¹ * y i - s i + power v ((x.a i : ℤ) - x.b i) * t i)
    (hd : d' = ε*d + ∑ i, fiber v x w' i * s i) :
    joint v x w' y' d' = ε * joint v x w y d +
      ∑ i, fiber v x w' i * power v ((x.a i : ℤ) - x.b i) * t i := by
  rw [joint,joint,hd,mul_add,Finset.mul_sum,add_assoc,add_assoc,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hn : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [hy,hw]
  field_simp
  ring

public lemma shift_joint (w' : Angles v) {p : ℤ} (hp : x.dominant p)
    (ht : ∀ i, ‖t i‖ ≤ 1) :
    ‖∑ i, fiber v x w' i * power v ((x.a i : ℤ) - x.b i) * t i‖ ≤ v.step ^ p := by
  apply norm_sum_le_of_forall_le_of_nonneg (zpow_pos v.step_pos _).le
  intro i _
  rw [norm_mul,norm_mul,norm_fiber,norm_power,← zpow_add₀ v.step_pos.ne']
  apply (mul_le_of_le_one_right (zpow_pos v.step_pos _).le (ht i)).trans
  rw [step_cmp]
  have := hp i
  omega

private lemma change_band {p : ℤ} (hp : x.dominant p) (hε : ‖ε‖ = 1)
    (hu : ∀ i, ‖u i‖ = 1) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hw : ∀ i, fiber v x w' i = ε * u i * fiber v x w i)
    (hy : ∀ i, y' i = (u i)⁻¹ * y i - s i + power v ((x.a i : ℤ) - x.b i) * t i)
    (hd : d' = ε*d + ∑ i, fiber v x w' i * s i) :
    band v p (joint v x w' y' d') = band v p (joint v x w y d) := by
  have ha := shift_joint v w' hp ht
  have he := change_joint v hu hw hy hd
  rw [band,disk_change v hε he ha,
    disk_change v hε he (ha.trans ((step_cmp v p (p+1)).mpr (by omega)))]
  rfl

public lemma basic_spherical (A : Weights) : spherical v (basic v A) := by
  intro x w w' y y' d d' ε u s t hε h hd
  have hu := fun i => (h i).1
  have hs := fun i => (h i).2.1
  have ht := fun i => (h i).2.2.1
  have hw := fun i => (h i).2.2.2.1
  have hy := fun i => (h i).2.2.2.2
  apply Finset.sum_congr rfl
  intro a ha
  have he := (mem_pool x a).mp ha
  subst x
  have hb := box_change v a.val.J (fun i => (a.val.J_bounds i).1) hu hs ht hy
  simp only [Raw.profile,hb,Raw.shapeFunction]
  by_cases hi : a.val.early
  · have hp : a.val.point.dominant a.val.level := Raw.admissible_slice a.property.1 hi
    simp only [ite_eq_left hi,change_band v hp hε hu ht hw hy hd]
  · simp only [ite_eq_right hi,disk_change v hε hd (by rw [zpow_zero]; exact shift_final v _ _ hs)]

end TruthMines.Results.TripleProductBasic
