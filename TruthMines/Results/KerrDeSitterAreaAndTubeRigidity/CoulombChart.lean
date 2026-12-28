module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.VietaChart
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HermitianMargin
import Mathlib.Tactic

/-! # The physical type-D fields in the compactified radial and polar chart -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace Radial

def sigma (ap z : ℝ) : ℝ := 1+ap^2*z^2
def polar (h ap z : ℝ) : ℝ := Real.sqrt ((1-z^2)*(1+h*ap^2*z^2))
def angularNum (h ap z : ℝ) : ℝ := z*(1+h*ap^2*(2*z^2-1))
def angular (h ap z : ℝ) : ℝ := angularNum h ap z / (2*polar h ap z)
def axialLog (R h ap z : ℝ) : ℂ := ⟨R,angular h ap z⟩
def primitive (x h ap z : ℝ) : ℂ :=
  ⟨x/sigma ap z,-(ap^2*(z*polar h ap z)/sigma ap z)⟩
def connection (x h ap z : ℝ) : ℂ :=
  ⟨ap*polar h ap z/sigma ap z,-(ap*(z*x)/sigma ap z)⟩
def en (R h ap z : ℝ) : ℝ := Complex.normSq (axialLog R h ap z)+h*sigma ap z

theorem chart_bounds {p a h x t R z : ℝ} (c : Chart p a h x t R)
    (hz : 0≤z) (hzu : z<1) :
    0 ≤ a*p ∧ a*p ≤ 1 ∧ 1 ≤ sigma (a*p) z ∧
    0 < polar h (a*p) z ∧ polar h (a*p) z ≤ 1 ∧ 0 ≤ angularNum h (a*p) z := by
  have ap0 := mul_nonneg c.a_nonneg c.p_pos.le
  have ap1 : a*p ≤ 1 := by
    simpa using mul_le_mul c.a_lt.le c.p_lt.le c.p_pos.le (by norm_num : (0:ℝ) ≤ 1)
  have ap2 : (a*p)^2 ≤ 1 := by simpa using pow_le_pow_left₀ ap0 ap1 2
  have z2 : z^2 < 1 := by
    calc z^2 < 1^2 := (sq_lt_sq₀ hz (by norm_num : (0:ℝ) ≤ 1)).2 hzu
         _ = 1 := by norm_num
  have s1 : 1 ≤ sigma (a*p) z := by unfold sigma; linarith [mul_nonneg (sq_nonneg (a*p)) (sq_nonneg z)]
  have v0 : 0 ≤ h*(a*p)^2 := mul_nonneg c.h_pos.le (sq_nonneg _)
  have v1 : h*(a*p)^2 ≤ 1 := by
    simpa using mul_le_mul c.h_lt.le ap2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have a1 : 0 < (1-z^2)*(1+h*(a*p)^2*z^2) := mul_pos (sub_pos.mpr z2) (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg v0 (sq_nonneg z)))
  have a2 : (1-z^2)*(1+h*(a*p)^2*z^2) ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr v1) (sq_nonneg z),mul_nonneg v0 (sq_nonneg (z^2))]
  refine ⟨ap0,ap1,s1,Real.sqrt_pos.mpr a1,?_,?_⟩
  · simpa only [polar,Real.sqrt_le_one] using a2
  · apply mul_nonneg hz
    nlinarith only [v1,mul_nonneg v0 (sq_nonneg z)]

theorem field_bounds {p a h x t R z : ℝ} (c : Chart p a h x t R)
    (hz : 0≤z) (hzu : z<1) :
    ‖primitive x h (a*p) z‖ ≤ 1 ∧ ‖connection x h (a*p) z‖ ≤ 1 ∧
    ‖axialLog R h (a*p) z‖ ≤ Real.sqrt (en R h (a*p) z) ∧ 0<en R h (a*p) z := by
  obtain ⟨ap0,ap1,hs,hy,hy1,_⟩ := chart_bounds c hz hzu
  set u := a*p
  set y := polar h u z
  set v := sigma u z
  have hv : 0 < v := by linarith
  have xx : x^2≤1 := by simpa using pow_le_pow_left₀ c.x_pos.le c.x_le 2
  have yy : y^2≤1 := by simpa using pow_le_pow_left₀ hy.le hy1 2
  have uu : u^2≤1 := by simpa using pow_le_pow_left₀ ap0 ap1 2
  have s : v=1+u^2*z^2 := rfl
  have usq : (u^2*(z*y))^2 ≤ u^2*z^2 := by
    have w := mul_le_mul uu yy (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg z)) (sub_nonneg.mpr w)]
  have bs : (u*y)^2+(u*(z*x))^2 ≤ v^2 := by
    have wy := mul_le_mul uu yy (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith only [wy,mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg z)) (sub_nonneg.mpr xx),
      sq_nonneg (v-1),s,mul_nonneg (sq_nonneg u) (sq_nonneg z)]
  have ps : x^2+(u^2*(z*y))^2 ≤ v^2 := by
    nlinarith only [xx,usq,s,sq_nonneg (v-1),mul_nonneg (sq_nonneg u) (sq_nonneg z)]
  have nx {b d : ℝ} (bd : b^2+d^2 ≤ v^2) : ‖(⟨b/v,-(d/v)⟩ : ℂ)‖ ≤ 1 := by
    rw [← (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)),Complex.sq_norm,
      Complex.normSq_apply]
    change (b/v)*(b/v)+(-(d/v))*(-(d/v)) ≤ 1^2
    field_simp [hv.ne']
    nlinarith
  have hn : 0<h*v := mul_pos c.h_pos hv
  have he := Complex.normSq_nonneg (axialLog R h u z)
  refine ⟨nx ps,nx bs,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm]
    change _ ≤ _+h*v
    linarith
  · change 0 < _ +h*v
    linarith

theorem exterior_margin {R h u z x : ℝ} (hn : 4 ≤ Real.sqrt (en R h u z))
    (hl : ‖axialLog R h u z‖ ≤ Real.sqrt (en R h u z))
    (hg : ‖primitive x h u z‖ ≤ 1) (hb : ‖connection x h u z‖ ≤ 1)
    (hpos : 0 < en R h u z) :
    FourCurrent.Margin (1/128) (en R h u z) (axialLog R h u z)
      (primitive x h u z-axialLog R h u z) (connection x h u z) := by
  set n := Real.sqrt (en R h u z)
  have nx := Real.sq_sqrt hpos.le
  rw [← nx]
  apply FourCurrent.margin_of_norm_bounds (n:=n) (h:=(5/4:ℝ)) (b:=(1/4:ℝ))
    (Real.sqrt_pos.mpr hpos) (by norm_num) (by norm_num) hl
  · linarith [norm_sub_le (primitive x h u z) (axialLog R h u z)]
  · linarith
  all_goals norm_num

end Radial
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
