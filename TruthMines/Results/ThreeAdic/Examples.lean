module

public import TruthMines.Results.ThreeAdic.Units
public import TruthMines.Results.ThreeAdic.Quartic
public import TruthMines.Results.Fili.UnitFiber

/-!
# Nonempty comparison sets

The square roots of −2 give the integral upper bound. A root of
X²−3X−1 is a nontorsion totally 3-adic unit.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Real Polynomial

theorem integer_example :
    ∃ x ∈ totallyPadic three, Nontorsion x ∧ IsIntegral ℤ x ∧ height x = log 2 / 2 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-2:A) (by decide : 0 < 2)
  have he := neg_two_height hx
  have hn : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have hh : 0 < height x := by rw [he]; exact half_pos (log_pos (by norm_num))
  refine ⟨x,?_,nontorsion_of_height hn hh,?_,he⟩
  · obtain ⟨r,hr⟩ := lift_square (-2) (by rw [map_neg,map_ofNat]; decide)
    apply mem_totallyPadic.mpr
    intro σ
    have H : (σ x)^2 = (includeInt 3 r)^2 := by
      rw [← map_pow,hx,← map_pow,hr,map_neg,map_ofNat,map_neg,map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h | h
    · exact ⟨r,h.symm⟩
    · refine ⟨-(r:ℚ_[3]),?_⟩
      rw [map_neg,h]
      rfl
  · apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [hx]
    exact (by simpa using (isIntegral_intCast (R := ℤ) (B := A) (-2)))

theorem unit_example :
    ∃ x ∈ totallyPadic three, Nontorsion x ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (13:A) (by decide : 0 < 2)
  let x := (3+a)/2
  have hx : x^2 = 1+3*x := by unfold x; linear_combination ha/4
  have hi : IsIntegral ℤ x := by
    refine ⟨X^2-(1+C (3:ℤ)*X),monic_X_pow_sub ?_,?_⟩
    · apply lt_of_le_of_lt degree_le_natDegree
      rw [natDegree_one_add]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt (natDegree_C_mul_le ..) (by simp))
    · simp [hx]
  have hn : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  refine ⟨x,?_,⟨hn,?_⟩,hi,?_⟩
  · apply mem_totallyPadic.mpr
    intro σ
    have hs : (σ x)^(3-1) = 1+(3:ℕ)*includeInt 3 1*(σ x)^Fili.half 3 := by
      simpa [Fili.half,map_ofNat] using congrArg σ hx
    obtain ⟨u,hu⟩ := Fili.unit_split 1 hs
    exact ⟨u,hu⟩
  · intro j hj he
    obtain ⟨v,hv⟩ := Emb.base_surjective (L := A) none
    have h1 : v.abv x = 1 := (pow_eq_one_iff_of_nonneg (v.abv.nonneg x) hj.ne').mp
      (by rw [← map_pow,he,map_one])
    have h3 := v.abv_intCast_of_base hv 3
    norm_num at h3
    have h := v.abv.add_le (x^2) (-1)
    rw [show x^2 + -1 = 3*x by linear_combination hx, map_mul, h3, h1, v.abv.map_neg,
      map_one, map_pow, h1] at h
    norm_num at h
  · have he : x⁻¹ = x-3 := inv_eq_of_mul_eq_one_left (by linear_combination hx)
    rw [he]
    exact hi.sub (by simpa using (isIntegral_intCast (R := ℤ) (B := A) 3))

end TruthMines.Results.ThreeAdic
