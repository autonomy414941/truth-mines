module

public import TruthMines.Results.DihedralPoints.Parameters

/-!
# The archimedean cutoff for a fixed power map and content

Write the height as the (2k)-th power of X. The free coordinates
then lie in an ellipse of radius proportional to X.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Real

noncomputable section

namespace DihedralPoints

variable {f : Form} {k d A z : ℕ} {F v : O f} {x y : ℤ}

def scale (k : ℕ) (F : O f) (A d : ℕ) : ℝ :=
  √((denom f F : ℝ)^2 / (A * (d : ℝ)^2 * (f.c : ℝ) ^ (k : ℝ)⁻¹))

lemma scale_pos (hF : Admissible k F A) (hd : 0 < d) :
    0 < scale k F A d := by
  have ha := hF.pos
  have hh := denom_pos _ hF.ne_zero
  have hc := f.hc
  unfold scale
  positivity

lemma scale_le (hF : Admissible k F A) (hd : 0 < d) :
    scale k F A d ≤ denom f F := by
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hF.pos
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (1 : ℝ) ≤ f.c := by exact_mod_cast f.hc
  unfold scale
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha
      (one_le_pow₀ hd')) (Real.one_le_rpow hc (by positivity)))⟩

lemma height_iff (hk : 0 < k) (hF : Admissible k F A) (hd : 0 < d)
    (hp : Point f k x y z) (hl : Lift k F ((d : O f) * v) (pack f x y)) (X : ℝ) :
    ((f.c * z^k : ℕ) : ℝ) ≤ X^(2*k) ↔ (N f v : ℝ) ≤ (scale k F A d * X)^2 := by
  have ha := hF.pos
  have hh := denom_pos _ hF.ne_zero
  have hc := f.hc
  have he := hl.norm hk hF hp
  rw [N_mul,N_nat] at he
  have he' : (A : ℝ) * ((d : ℝ)^2 * N f v) = (denom f F : ℝ)^2 * z := by
    exact_mod_cast he
  have hroot : ((f.c : ℝ) ^ (k : ℝ)⁻¹ * z) ^ k = ↑(f.c * z^k : ℕ) := by
    rw [mul_pow,Real.rpow_inv_natCast_pow (by positivity) hk.ne',Nat.cast_mul,Nat.cast_pow]
  rw [← hroot,pow_mul,pow_le_pow_iff_left₀ (by positivity) (sq_nonneg _) hk.ne',
    mul_pow,scale,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [← mul_le_mul_iff_right₀ (show 0 < (denom f F : ℝ)^2 by positivity)]
  apply iff_of_eq
  congr 1
  linear_combination -(f.c : ℝ) ^ (k : ℝ)⁻¹ * he'

lemma lifted_iff (hk : 0 < k) (hF : Admissible k F A) (hd : 0 < d) (X : ℝ) :
    Lifted k (X^(2*k)) F ((d : O f)*v) ↔
      Parameter k F ((d : O f)*v) ∧ (N f v : ℝ) ≤ (scale k F A d * X)^2 := by
  constructor
  · rintro ⟨_,⟨x,y,z,hp,hB,rfl⟩,hl⟩
    exact ⟨⟨_,_,_,hp,hl⟩,(height_iff hk hF hd hp hl X).mp hB⟩
  · rintro ⟨⟨x,y,z,hp,hl⟩,hB⟩
    exact ⟨_,⟨x,y,z,hp,(height_iff hk hF hd hp hl X).mpr hB,rfl⟩,hl⟩

end DihedralPoints
