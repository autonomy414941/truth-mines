module

public import TruthMines.WalshGrowth.Bilinear

/-!
# The quadratic estimate in arbitrary dimension
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {U V : Finset ι} {a : Finset ι → ℝ} {d : ℕ}

private def dual (x : ℝ) : ℝ :=
  if 0 ≤ x then |x|^((1:ℝ)/3) else - |x|^((1:ℝ)/3)

private lemma dual_four (x : ℝ) : (dual x)^4 = |x|^((4:ℝ)/3) := by
  have hh : (|x|^((1:ℝ)/3))^4 = |x|^((4:ℝ)/3) := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    norm_num
  unfold dual
  split
  · exact hh
  · rw [Even.neg_pow (by decide : Even 4), hh]

private lemma dual_mul (x : ℝ) : x * dual x = |x|^((4:ℝ)/3) := by
  rw [show (4:ℝ)/3 = 1 + 1/3 by norm_num,
    Real.rpow_add' (abs_nonneg x) (by norm_num), Real.rpow_one]
  unfold dual
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (not_le.mp ‹_›)]; ring

theorem crossing (hd : 0 < d) (hu : Disjoint U V)
    (hb : Bdd (U ∪ V) a 1) (he : Deg (U ∪ V) a d) :
    ∑ i ∈ U, ∑ j ∈ V, |a {i,j}|^((4:ℝ)/3) ≤ (2 * halfCost d)^((4:ℝ)/3) := by
  let M := ∑ i ∈ U, ∑ j ∈ V, |a {i,j}|^((4:ℝ)/3)
  have hc := halfCost_pos hd
  by_cases hh : M ≤ 0
  · exact hh.trans (by positivity)
  have hm := lt_of_not_ge hh
  let t := M^((1:ℝ)/4)
  have ht : 0 < t := by unfold t; positivity
  have h4 : t^4 = M := by
    unfold t
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  let B (i j : ι) := dual (a {i,j}) / t
  have hB : ∑ i ∈ U, ∑ j ∈ V, B i j ^ 4 ≤ 1 := by
    simp only [B, div_pow, dual_four, ← sum_div]
    exact (div_le_one (by positivity)).mpr h4.ge
  have hx := matrix_bound hd hu hb he B hB
  simp only [B, ← mul_div_assoc, dual_mul, ← sum_div] at hx
  change M / t ≤ _ at hx
  have hh' : M^((3:ℝ)/4) ≤ 2 * halfCost d := by
    rw [show (3:ℝ)/4 = 1 - 1/4 by norm_num, Real.rpow_sub hm, Real.rpow_one]
    exact hx
  have h1 := Real.rpow_le_rpow (by positivity) hh' (by norm_num : (0:ℝ) ≤ 4/3)
  rwa [← Real.rpow_mul hm.le, show (3:ℝ)/4 * (4/3) = 1 by norm_num, Real.rpow_one] at h1

omit [Fintype ι] in
private theorem double_cut (U : Finset ι) (g : Finset ι → ℝ) :
    ∑ i ∈ U, ∑ j ∈ U, (if i = j then 0 else g {i,j}) =
      2 * ∑ S ∈ U.powerset with S.card = 2, g S := by
  induction U using Finset.induction_on with
  | empty => simp [sum_filter]
  | @insert i U hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_filter, cube_split _ _ hi,
      ← sum_filter _ g]
    have h1 : (∑ S ∈ U.powerset, if (insert i S).card = 2 then g (insert i S) else 0) =
        ∑ j ∈ U, g {i,j} := by
      rw [← sum_filter]
      symm
      refine sum_bij (fun j _ => {j}) ?_ ?_ ?_ ?_
      · intro j hj
        have hji : i ≠ j := by rintro rfl; contradiction
        simp [hj,hji]
      · intro j _ k _ h; simpa using h
      · intro S h
        obtain ⟨hs,hc⟩ := mem_filter.mp h
        rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hs h))] at hc
        obtain ⟨j,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
        exact ⟨j,mem_powerset.mp hs (mem_singleton_self _),rfl⟩
      · intros; rfl
    rw [h1]
    have hj (j : ι) (hj : j ∈ U) : i ≠ j := by rintro rfl; contradiction
    rw [sum_congr (s₁ := U) (s₂ := U)
      (f := fun j => if i = j then 0 else g {i,j}) (g := fun j => g {i,j}) rfl
      (fun j h => ite_eq_right (hj j h))]
    simp_rw [sum_insert hi, sum_add_distrib]
    rw [ih]
    have h2 : (∑ j ∈ U, if j = i then 0 else g {j,i}) = ∑ j ∈ U, g {i,j} := by
      refine sum_congr rfl fun j h => ?_
      rw [ite_eq_right (hj j h).symm, pair_comm]
    rw [h2, ite_eq_left trivial]
    ring

private theorem cuts_avg (U : Finset ι) (g : Finset ι → ℝ) :
    (𝔼 y : ι → Bool, ∑ i ∈ U with y i = true, ∑ j ∈ U with y j = false, g {i,j}) =
      (∑ S ∈ U.powerset with S.card = 2, g S)/2 := by
  have h (i j : ι) :
      (𝔼 y : ι → Bool, if y i = true then (if y j = false then g {i,j} else 0) else 0) =
        (if i = j then 0 else g {i,j})/4 := by
    by_cases hij : i = j
    · subst j
      rw [expect_eq_zero]
      · simp
      · intro y _; cases y i <;> simp
    rw [refresh i]
    simp only [bool_avg, Function.update_self, Function.update_of_ne (Ne.symm hij),
      Bool.false_eq_true, ↓reduceIte]
    rw [refresh j]
    simp only [bool_avg, Function.update_self, Bool.true_eq_false, ↓reduceIte,
      Fintype.expect_const, hij]
    ring
  conv_lhs => simp only [sum_filter, ite_sum_zero, expect_sum_comm, h, ← sum_div]
  rw [double_cut]
  ring

theorem second_bound (hd : 0 < d) (hb : Bdd U a 1) (he : Deg U a d) :
    ∑ S ∈ U.powerset with S.card = 2, |a S|^((4:ℝ)/3) ≤
      2 * (2 * halfCost d)^((4:ℝ)/3) := by
  let g (S : Finset ι) := |a S|^((4:ℝ)/3)
  have hb' (y : ι → Bool) :
      ∑ i ∈ U with y i = true, ∑ j ∈ U with y j = false, g {i,j} ≤
      (2 * halfCost d)^((4:ℝ)/3) := by
    have hu : U.filter (fun i => y i = true) ∪ U.filter (fun i => y i = false) = U := by
      ext i
      cases h : y i <;> simp [h]
    apply crossing hd _ (a := a) (by rwa [hu]) (by rwa [hu])
    rw [disjoint_left]
    intro i hi hj
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    simp_all
  have hh := expect_le univ_nonempty (fun y _ => hb' y)
  rw [cuts_avg] at hh
  exact le_trans (le_of_eq (by ring : _ = 2 * ((∑ S ∈ U.powerset with S.card = 2, g S) / 2)))
    (mul_le_mul_of_nonneg_left hh (by norm_num))

end TruthMines.WalshGrowth
