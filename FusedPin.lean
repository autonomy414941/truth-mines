module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# All-angle pin comparison under a change of centre

The scalar pin may be extended affinely outside [0,4].
Both the limiting clipped quadratic and the finite radial integral
have derivative of Lipschitz constant at most one.
-/

@[expose] public section
namespace FusedPin
open Real Set

variable {F D : ℝ → ℝ}
variable (hd : ∀ x, HasDerivAt F (D x) x) (hl : ∀ x y, |D x - D y| ≤ |x-y|)

include hd hl in
theorem shift (a x : ℝ) :
    |F (x+a)-F x-(F a-F 0)| ≤ |a| * |x| := by
  have hf : ∀ z ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun y => F (y+a)-F y) (D (z+a)-D z) univ z := by
    intro z _
    have hh : HasDerivAt (fun y => F (y+a)) (D (z+a)) z := by
      have u := (hd (z+a)).comp z ((hasDerivAt_id' z).add_const a)
      simpa [Function.comp_def] using u
    exact (hh.fun_sub (hd z)).hasDerivWithinAt
  have u := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := |a|) hf
    (fun z _ => by simpa using hl (z+a) z) (convex_univ) (mem_univ 0) (mem_univ x)
  simpa using u

include hd hl in
theorem local_err {H L h R : ℝ} (hL : 0 ≤ L)
    (hR : |h-(L+H)| ≤ R) :
    |F h-F (L+H)-D H*(h-(L+H))| ≤ (L+R)*R := by
  let s := Icc (L+H-R) (L+H+R)
  have hr := (abs_nonneg _).trans hR
  have ha : L+H ∈ s := by constructor <;> linarith
  have hb : h ∈ s := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hR
    constructor <;> linarith
  have hf : ∀ z ∈ s,
      HasDerivWithinAt (fun y => F y-D H*y) (D z-D H) s z := by
    intro z _
    simpa using ((hd z).fun_sub ((hasDerivAt_id' z).const_mul (D H))).hasDerivWithinAt
      (s := s)
  have u := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L+R) hf
    (fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hl z H).trans (abs_le.mpr (by
        obtain ⟨h₁,h₂⟩ := hz
        constructor <;> linarith))) (convex_Icc _ _) ha hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at u
  rw [show F h-F (L+H)-D H*(h-(L+H)) =
      F h-D H*h-(F (L+H)-D H*(L+H)) by ring]
  exact u.trans (mul_le_mul_of_nonneg_left hR (by linarith))

include hd hl in
theorem move {H L T h r : ℝ} (hD : |D H| ≤ 2.1)
    (hH : |H| ≤ r^2) (hr : 0 ≤ r) (hr' : r ≤ 0.001)
    (hL : 0 ≤ L) (hL' : L ≤ 4) (hT : |T| ≤ 2*r*√L)
    (hc : |h-(L+H)-T| ≤ r^2*L/2) :
    F L - F 0 - (4*r+9.1*r^2)*L ≤ F h - F H - D H*T := by
  let R := ((2+r)*r)*√L
  have hs := sqrt_nonneg L
  have hs' : √L ≤ 2 := by nlinarith [sq_sqrt hL]
  have h0 : L ≤ 2*√L := by nlinarith [sq_sqrt hL]
  have hR : |h-(L+H)| ≤ R := by
    apply abs_le.mpr
    have i := mul_le_mul_of_nonneg_left h0 (sq_nonneg r)
    obtain ⟨a,b⟩ := abs_le.mp hc
    obtain ⟨c,d⟩ := abs_le.mp hT
    dsimp [R]
    constructor <;> linarith
  have a := (abs_le.mp (shift hd hl H L)).1
  have b := (abs_le.mp (local_err hd hl hL hR)).1
  have c : |D H*(h-(L+H)-T)| ≤ 2.1*(r^2*L/2) := by
    rw [abs_mul]
    exact mul_le_mul hD hc (abs_nonneg _) (by norm_num)
  have d : (L+R)*R ≤ (4*r+7*r^2)*L := by
    dsimp [R]
    have m : L*√L ≤ 2*L := by nlinarith
    have i := mul_le_mul_of_nonneg_left m (show 0 ≤ (2+r)*r by positivity)
    have q : (((2+r)*r)*√L)^2 ≤ 5*r^2*L := by
      rw [mul_pow, sq_sqrt hL, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r)) hL
    linarith only [i,q]
  rw [abs_of_nonneg hL] at a
  linarith only [a,b,(abs_le.mp c).1,d,mul_le_mul_of_nonneg_right hH hL,
    mul_nonneg (sq_nonneg r) hL]

end FusedPin
