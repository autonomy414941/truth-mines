module

public import TruthMines.Results.AbcDensity.Arc
public import TruthMines.Results.AbcDensity.ConicDet

/-!
# Comparing determinant divisibility with area on the circle

The product T of the three coefficients divides the determinant.
Passing to the circle multiplies it by √T and divides by the
product of the square roots of the three heights. An arc of width
T/(2X) cannot contain three points of the same class.
-/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {i j k t p d : RawTriple} {T X : ℝ} {n : ℕ}

lemma root_real (hn : 0 < n) :
    √(n:ℝ) = √(coeff n:ℝ) * root n := by
  have he : (coeff n:ℝ)*(root n:ℝ)^2 = n := by exact_mod_cast split_root hn
  calc
    _ = √((coeff n:ℝ)*(root n:ℝ)^2) := congrArg Real.sqrt he.symm
    _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

lemma row_roots (hi : Admissible i) (h : coeffs i = t) :
    √(i.1:ℝ) = √(t.1:ℝ) * root i.1 ∧
    √(i.2.1:ℝ) = √(t.2.1:ℝ) * root i.2.1 ∧
    √(i.2.2:ℝ) = √(t.2.2:ℝ) * root i.2.2 := by
  rw [← h]
  exact ⟨root_real hi.1,root_real hi.2.1,root_real (sum_pos hi)⟩

lemma triangle_det (hi : Admissible i) (hj : Admissible j) (hk : Admissible k)
    (hi' : coeffs i = t) (hj' : coeffs j = t) (hk' : coeffs k = t) :
    triangle i j k * (√(i.2.2:ℝ) * √(j.2.2:ℝ) * √(k.2.2:ℝ)) =
      (determinant i j k:ℝ) * √(volume t:ℝ) := by
  have hi₀ := sum_pos hi
  have hj₀ := sum_pos hj
  have hk₀ := sum_pos hk
  unfold triangle leftRoot rightRoot
  field_simp
  obtain ⟨ha,hb,hc⟩ := row_roots hi hi'
  obtain ⟨hd,he,hf⟩ := row_roots hj hj'
  obtain ⟨hg,hh,hl⟩ := row_roots hk hk'
  rw [ha,hb,hc,hd,he,hf,hg,hh,hl,volume,Nat.cast_mul,Nat.cast_mul,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
  unfold determinant minor cross
  push_cast
  ring

lemma arc_cost (hT : 0 < T) (ht : T ≤ X) :
    2*(T/(2*X))^2*(√X * √X * √X) < T * √T := by
  have hx := hT.trans_le ht
  have he : T*√X ≤ X*√T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hT.le]
    linarith only [mul_le_mul_of_nonneg_right ht (mul_pos hT hx).le]
  rw [Real.mul_self_sqrt hx.le]
  field_simp
  linarith only [he,mul_pos hx (Real.sqrt_pos.mpr hT)]

lemma arc_exclusion (hp : Admissible p) (hi : Admissible i) (hj : Admissible j)
    (hk : Admissible k) (hp' : coeffs p = t) (hi' : coeffs i = t)
    (hj' : coeffs j = t) (hk' : coeffs k = t)
    (h₁ : record t p i = d) (h₂ : record t p j = d) (h₃ : record t p k = d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : 0 < volume t) (hv : (volume t:ℝ) ≤ X)
    (hXi : (i.2.2:ℝ) ≤ X) (hXj : (j.2.2:ℝ) ≤ X) (hXk : (k.2.2:ℝ) ≤ X)
    (hai : |angle i-angle k| ≤ (volume t:ℝ)/(2*X))
    (haj : |angle j-angle k| ≤ (volume t:ℝ)/(2*X)) : False := by
  have he := triangle_det hi hj hk hi' hj' hk'
  have hi₀ := sum_pos hi
  have hj₀ := sum_pos hj
  have hk₀ := sum_pos hk
  have hn : determinant i j k ≠ 0 := by
    intro hn
    rw [hn,Int.cast_zero,zero_mul] at he
    exact mul_ne_zero (triangle_ne hi hj hk hij hjk hik.symm) (by positivity) he
  have hd := determinant_dvd hp hi hj hk hp' hi' hj' hk' h₁ h₂ h₃
  have hl : (volume t:ℝ) ≤ |(determinant i j k:ℝ)| := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
    rwa [← Int.cast_natCast (determinant i j k).natAbs,Int.natCast_natAbs,Int.cast_abs] at hu
  have hT : (0:ℝ) < volume t := Nat.cast_pos.mpr ht
  refine (not_le_of_gt (arc_cost hT hv)) ?_
  calc
    _ ≤ |(determinant i j k:ℝ)| * √(volume t:ℝ) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = |triangle i j k| * (√(i.2.2:ℝ) * √(j.2.2:ℝ) * √(k.2.2:ℝ)) := by
      rw [← abs_of_nonneg (Real.sqrt_nonneg (volume t:ℝ)),← abs_mul,← he,abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ √(i.2.2:ℝ) * √(j.2.2:ℝ) * √(k.2.2:ℝ))]
    _ ≤ _ := mul_le_mul (triangle_le hi hj hk hai haj)
      (by gcongr) (by positivity) (by positivity)

end TruthMines.Results.AbcDensity
