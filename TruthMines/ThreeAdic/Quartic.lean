module

public import TruthMines.ThreeAdic.Circle
public import TruthMines.TotallyPadic.Lower

/-!
# The 3-adic nonintegral upper bound

Take one representative from each reciprocal pair. The product formula
for 3 bounds the sum of the four heights by log 3. None of the four
roots is zero or torsion, by the relative Frobenius estimate.
-/

@[expose] public noncomputable section

namespace TruthMines.ThreeAdic

open Core.NumberTheory.Arith Emb TotallyPadic Real Polynomial
open scoped Classical

private def L (x : A) (v : Emb A) := v.logsAff (fun _ : Unit ↦ x)

private lemma L_eq (x : A) (v : Emb A) : L x v = log (size v x) := by
  apply le_antisymm
  · apply v.logsAff_le (log_nonneg (le_max_left ..))
    intro _
    rw [exp_log (show 0 < max 1 (v.abv x) by positivity)]
    exact le_max_right ..
  · apply (log_le_iff_le_exp (size_pos ..)).mpr
    exact max_le (one_le_exp (v.logsAff_nonneg Set.finite_range_const))
      (v.abv_le_exp_logsAff Set.finite_range_const ())

private lemma arch_zero {v : Emb A} {x : A} (h : v.abv x = 1) :
    L x v + L x⁻¹ v = 0 := by
  simp [L_eq,size,h]

private lemma total_height {s t x y : A} (hs : 3*s^2+2*s = 7) (ht : 3*t^2+2*t = 7)
    (hsum : 3*(s+t) = -2) (hprod : 3*s*t = -7)
    (hx : x^2-s*x+1 = 0) (hy : y^2-t*y+1 = 0) :
    (height x + height x⁻¹) + (height y + height y⁻¹) ≤ log 3 := by
  have hh (z : A) : light (L z) := light_logsAff Set.finite_range_const
  have he (z : A) : mean A (L z) = height z := mean_logsAff Set.finite_range_const
  have H := mean_mono ((light_log (3:A)).add (((hh x).add (hh x⁻¹)).add ((hh y).add (hh y⁻¹))))
    (light_arch (log 3))
  suffices hs' : ∀ v : Emb A, log (v.abv 3) + ((L x v + L x⁻¹ v) +
      (L y v + L y⁻¹ v)) ≤ v.arch (log 3) by
    simpa only [mean_add, product_formula, zero_add, mean_arch, he] using H hs'
  intro v
  by_cases hv : v.base = none
  · rw [arch_zero (trace_circle hs hx hv), arch_zero (trace_circle ht hy hv), arch,
      ite_eq_left hv, zero_add, add_zero]
    have h := v.abv_intCast_of_base hv 3
    norm_num at h
    exact le_of_eq (congrArg log h)
  have h1 := mul_le_mul (finite_pair hx hv) (finite_pair hy hv)
    (mul_nonneg (size_pos v y).le (size_pos v y⁻¹).le) (size_pos v s).le
  have h2 := (mul_le_mul_of_nonneg_left h1 (v.abv.nonneg 3)).trans (finite_traces hsum hprod hv)
  have hz : 0 < v.abv 3 := v.abv.pos (by norm_num)
  have h3 (z : A) : 0 < size v z := size_pos v z
  have h4 (z : A) : 0 < size v z * size v z⁻¹ := mul_pos (h3 z) (h3 z⁻¹)
  have ht' := log_le_log (mul_pos hz (mul_pos (h4 x) (h4 y))) h2
  rw [log_mul hz.ne' (mul_pos (h4 x) (h4 y)).ne', log_mul (h4 x).ne' (h4 y).ne',
    log_mul (h3 x).ne' (h3 x⁻¹).ne', log_mul (h3 y).ne' (h3 y⁻¹).ne',log_one] at ht'
  simpa only [L_eq,arch,ite_eq_right hv] using ht'

private lemma frobenius_nonzero {s x : A} (hs : 3*s^2+2*s = 7)
    (hx : x^2-s*x+1 = 0) : x^3 ≠ x := by
  intro h
  have he : x^2 = 1 := mul_left_cancel₀ (pair_ne hx) (by rwa [← pow_succ', mul_one])
  rcases sq_eq_one_iff.mp he with hi | hi
  · rw [hi] at hx
    have hh : s = 2 := by linear_combination -hx
    rw [hh] at hs
    norm_num at hs
  · rw [hi] at hx
    have hh : s = -2 := by linear_combination hx
    rw [hh] at hs
    norm_num at hs

lemma nontorsion_of_height {x : A} (hx : x ≠ 0) (hh : 0 < height x) : Nontorsion x := by
  refine ⟨hx,fun j hj he ↦ ?_⟩
  have ht := height_pow x j
  rw [he,height_one] at ht
  exact (mul_pos (Nat.cast_pos.mpr hj) hh).ne ht

private lemma trace_nt {s x : A} (hs : 3*s^2+2*s = 7) (hx : x^2-s*x+1 = 0) :
    Nontorsion x := by
  have hp := split_quadratic hs hx
  let a : totallyPadic three := ⟨x,hp⟩
  have hd : relativeDegree three x = 1 := by
    change (minpoly (totallyPadic three) (algebraMap (totallyPadic three) A a)).natDegree = 1
    rw [minpoly.eq_X_sub_C,natDegree_X_sub_C]
  have hn : x^three.val ∉ conjugates three x := by
    intro h
    have := IsGalois.tower_top_of_isGalois ℚ (totallyPadic three) A
    obtain ⟨σ,hσ⟩ := (mem_conjugates.mp h).symm.exists_algEquiv
    exact frobenius_nonzero hs hx (hσ.symm.trans (σ.commutes a))
  have hl := relative_lower three hn
  rw [hd, show three.val = 3 from rfl, Nat.cast_ofNat, Nat.cast_one] at hl
  have hh := log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)
  exact nontorsion_of_height (pair_ne hx) (by linarith)

private lemma trace_root (s : A) : ∃ x : A, x^2-s*x+1 = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4) (by decide : 0 < 2)
  exact ⟨(s+z)/2,by linear_combination hz/4⟩

theorem small_point : ∃ x ∈ totallyPadic three, Nontorsion x ∧ height x ≤ log 3 / 4 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (22:A) (by decide : 0 < 2)
  let s := (a-1)/3
  let t := (-a-1)/3
  have hs : 3*s^2+2*s = 7 := by unfold s; linear_combination ha/3
  have ht : 3*t^2+2*t = 7 := by unfold t; linear_combination ha/3
  have hsum : 3*(s+t) = -2 := by unfold s t; ring
  have hprod : 3*s*t = -7 := by unfold s t; linear_combination -ha/3
  obtain ⟨x,hx⟩ := trace_root s
  obtain ⟨y,hy⟩ := trace_root t
  have h := total_height hs ht hsum hprod hx hy
  rw [height_inv,height_inv] at h
  rcases le_total (height x) (height y) with hd | hd
  · exact ⟨x,split_quadratic hs hx,trace_nt hs hx,by linarith⟩
  · exact ⟨y,split_quadratic ht hy,trace_nt ht hy,by linarith⟩

end TruthMines.ThreeAdic
