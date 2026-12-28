module

public import TruthMines.Results.PowerTwists.Weights

/-!
# Comparison with the exponent 2/r

Equality requires the first slot and zero denominator correction.
For a cubic twist of a quartic all three slots have the same ratio.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {m r : ℕ}

private lemma first_slot (hr : 0 < r) (i : Fin m) :
    (weight i:ℝ) ≤ 2/(r:ℝ) * expense r i ∧
    ((weight i:ℝ) = 2/(r:ℝ) * expense r i ↔ place i = 1 ∧ m ∣ r) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),eq_div_iff (by positivity)]
  have he := Nat.le_mul_of_pos_right r (place_pos i)
  unfold weight expense
  constructor
  · exact_mod_cast (show (place i+1)*r ≤ 2*(r*place i + padding r i) by
      linarith only [he,Nat.zero_le (padding r i)])
  constructor
  · intro h
    have hu : (place i+1)*r = 2*(r*place i + padding r i) := by exact_mod_cast h
    have hz : padding r i = 0 := by linarith only [he,hu,Nat.zero_le (padding r i)]
    have hi : place i = 1 := Nat.eq_of_mul_eq_mul_left hr (by linarith only [hu,hz])
    have hd := padded r i
    rw [hz,hi,mul_one,add_zero] at hd
    exact ⟨hi,hd⟩
  rintro ⟨hi,hd⟩
  simp [hi,padding,Nat.mod_eq_zero_of_dvd hd]

lemma degree_comparison (hm : 0 < m) (hr : 0 < r) :
    (m ∣ r → exponent m r = 2/(r:ℝ) ∧ logarithms m r = 0) ∧
    (¬m ∣ r → exponent m r < 2/(r:ℝ)) := by
  have ho := optimum hm hr
  obtain ⟨i,hi⟩ := ho.attained
  have hp (j : Fin m) : (0:ℝ) < expense r j := Nat.cast_pos.mpr (ho.cost j)
  have he : exponent m r ≤ 2/(r:ℝ) := by
    apply le_of_mul_le_mul_right _ (hp i)
    rw [← mem_maxima.mp hi]
    exact (first_slot hr i).1
  constructor
  · intro hd
    let j : Fin m := ⟨0,hm⟩
    have hj := (first_slot hr j).2.mpr ⟨rfl,hd⟩
    have ha := he.antisymm (le_of_mul_le_mul_right (hj.symm.trans_le (ho.bound j)) (hp j))
    refine ⟨ha,?_⟩
    have hs : maxima (expense r) weight (exponent m r) = {j} := by
      rw [eq_singleton_iff_unique_mem,ha]
      refine ⟨mem_maxima.mpr hj,?_⟩
      intro k hk
      have hh := ((first_slot hr k).2.mp (mem_maxima.mp hk)).1
      exact Fin.ext (Nat.succ.inj hh)
    rw [logarithms,hs,card_singleton,Nat.sub_self]
  intro hd
  refine he.lt_of_ne (fun hh => hd ?_)
  rw [hh] at hi
  exact ((first_slot hr i).2.mp (mem_maxima.mp hi)).2

lemma quartic_ratios : exponent 3 4 = 1/3 ∧ logarithms 3 4 = 2 := by
  have h (i : Fin 3) : (weight i:ℝ) = 1/3 * expense 4 i := by
    fin_cases i <;> norm_num [weight,expense,place,padding]
  have ho := optimum (by decide : 0 < 3) (by decide : 0 < 4)
  obtain ⟨j,hj⟩ := ho.attained
  have he : exponent 3 4 = 1/3 := mul_right_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr
    (ho.cost j)).ne' ((mem_maxima.mp hj).symm.trans (h j))
  refine ⟨he,?_⟩
  have hs : maxima (expense 4 : Fin 3 → ℕ) weight (1/3) = univ :=
    eq_univ_of_forall (fun i => mem_maxima.mpr (h i))
  rw [logarithms,he,hs,card_univ,Fintype.card_fin]

end PowerTwists
