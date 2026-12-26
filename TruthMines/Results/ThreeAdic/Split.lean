module

public import TruthMines.Results.ThreeAdic.Bounds

/-!
# Splitting the quartic for the nonintegral example

The traces s = x + 1/x satisfy 3s² + 2s = 7. The integral trace is
2 + 9u with u congruent to 1 modulo 3. Both discriminants s²−4
are squares in the 3-adic field.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Polynomial Core.NumberTheory.TotallyPadic

lemma lift_square (b : ℤ_[3]) (hb : PadicInt.toZMod b = 1) :
    ∃ r : ℤ_[3], r^2 = b := by
  let P := (X^2 - C b : ℤ_[3][X])
  have hd : ‖aeval (1:ℤ_[3]) (derivative P)‖ = 1 := by
    apply norm_one_of_residue
    norm_num [P,derivative_X_pow]
    simp only [map_ofNat]
    decide
  have he : ‖aeval (1:ℤ_[3]) P‖ < ‖aeval (1:ℤ_[3]) (derivative P)‖ ^ 2 := by
    rw [hd, one_pow, norm_lt_one_iff_residue_zero]
    simp [P,hb]
  obtain ⟨r,hr,_⟩ := hensels_lemma he
  exact ⟨r,by simpa [P,sub_eq_zero] using hr⟩

private lemma integral_parameter :
    ∃ u : ℤ_[3], 27*u^2+14*u+1 = 0 ∧ PadicInt.toZMod u = 1 := by
  let P := (C 27 * X^2 + C 14 * X + 1 : ℤ_[3][X])
  have hd : ‖aeval (1:ℤ_[3]) (derivative P)‖ = 1 := by
    apply norm_one_of_residue
    norm_num [P,derivative_X_pow,derivative_mul]
    simp only [map_ofNat]
    decide
  have he : ‖aeval (1:ℤ_[3]) P‖ < ‖aeval (1:ℤ_[3]) (derivative P)‖ ^ 2 := by
    rw [hd, one_pow, norm_lt_one_iff_residue_zero]
    norm_num [P]
    simp only [map_ofNat]
    decide
  obtain ⟨u,hu,hu',_⟩ := hensels_lemma he
  rw [hd, norm_lt_one_iff_residue_zero, map_sub, map_one, sub_eq_zero] at hu'
  exact ⟨u,by simpa [P] using hu,hu'⟩

private lemma split_traces :
    ∃ u v w : ℚ_[3], 3*u^2+2*u = 7 ∧ v^2 = u^2-4 ∧ w^2 = (-2/3-u)^2-4 := by
  obtain ⟨t,ht,ht'⟩ := integral_parameter
  let a := 2+9*t
  have ha : 3*a^2 + 2*a = 7 := by
    unfold a
    linear_combination 9*ht
  obtain ⟨r,hr⟩ := lift_square (t*(4+9*t)) (by norm_num [ht',map_ofNat]; decide)
  obtain ⟨q,hq⟩ := lift_square ((-2-3*a)^2-36) (by
    simp only [map_sub,map_pow,map_mul,map_neg,map_ofNat]
    have h : (3:ZMod 3) = 0 := by decide
    rw [h, zero_mul]
    decide)
  have hv : (3*r)^2 = a^2 - 4 := by
    unfold a
    linear_combination 9*hr
  let f : ℤ_[3] →+* ℚ_[3] := PadicInt.Coe.ringHom
  refine ⟨f a, f (3*r), f q / 3, ?_, ?_, ?_⟩
  · simpa only [map_add,map_mul,map_pow,map_ofNat] using congrArg f ha
  · simpa only [map_sub,map_pow,map_ofNat] using congrArg f hv
  · have hh := congrArg f hq
    simp only [map_pow, map_sub, map_neg, map_mul, map_ofNat] at hh
    linear_combination hh/9

lemma split_quadratic {s x : A} (hs : 3*s^2+2*s = 7) (hx : x^2-s*x+1 = 0) :
    x ∈ totallyPadic three := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := split_traces
  rw [mem_totallyPadic]
  intro σ
  let f := algebraMap ℚ_[3] (PadicAlgCl 3)
  have h1 := congrArg σ hs
  have h2 := congrArg σ hx
  have h3 := congrArg f ha
  simp only [map_add,map_sub,map_zero,map_one,map_mul,map_pow,map_ofNat] at h1 h2 h3
  have hh : (σ s-f a)*(3*(σ s+f a)+2) = 0 := by linear_combination h1 - h3
  have hsol : ∃ u v : ℚ_[3], f u = σ s ∧ v^2 = u^2-4 := by
    rcases mul_eq_zero.mp hh with h | h
    · exact ⟨a,b,(sub_eq_zero.mp h).symm,hb⟩
    · refine ⟨-2/3-a,c,?_,hc⟩
      rw [map_sub, map_div₀, map_neg, map_ofNat, map_ofNat]
      linear_combination -h/3
  obtain ⟨u,v,hu,hv⟩ := hsol
  have h4 := congrArg f hv
  rw [map_pow,map_sub,map_pow,map_ofNat,hu] at h4
  have hh' : (2 * σ x - σ s)^2 = (f v)^2 := by linear_combination 4*h2 - h4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with h | h
  · refine ⟨(u+v)/2,?_⟩
    change f _ = _
    rw [map_div₀, map_add, map_ofNat, hu]
    linear_combination -h/2
  · refine ⟨(u-v)/2,?_⟩
    change f _ = _
    rw [map_div₀, map_sub, map_ofNat, hu]
    linear_combination -h/2

end TruthMines.Results.ThreeAdic
