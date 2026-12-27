module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Localized comparison with a prescribed set of Wilson faces removed

Use the explicit filling on a larger set at the comparison source.
The positions in the smaller set are free at the target. In the source
tangent they aim at the filling. The cost due to changing centres is
quadratic, even though the target can be arbitrarily far away.
-/
@[expose] public section
namespace DoubleDelete
open Real
open scoped RealInnerProductSpace

theorem route {a z s g d r e : ℝ} (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hG : g ≤ 2e-8) (hr : r ≤ 1e-25)
    (hroute : a ≤ 35000*z+40000000*((2048*g)^2*a+2*(2048*d)^2*s))
    (hcost : z-(70*g+5*r)*a-2*(70*d+5*r)*s ≤ e) (hs : 0 ≤ s) :
    0.000025*a - (140*d+10*r+1e10*d^2)*s ≤ e := by
  have h : (2048*g)^2 ≤ (2048*2e-8 : ℝ)^2 := by gcongr
  linarith only [ha,hroute,hcost,mul_le_mul_of_nonneg_right hG ha,
    mul_le_mul_of_nonneg_right hr ha,mul_le_mul_of_nonneg_right h ha,
    mul_nonneg (sq_nonneg d) hs]

/-- The vector v has zero components on the sacrificed set.
    Away from it, v is the new target minus the auxiliary source.
    Thus p+v coincides with the filling on that set. -/
theorem reset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x p v g h : E} {old aux new price : ℝ}
    (lip : ‖h-g‖ ≤ 40*‖p-x‖)
    (tay : old + ⟪g,p-x⟫ - 41*‖p-x‖^2 ≤ aux)
    (supp : aux + ⟪h,v⟫ + 0.000025*(‖v‖^2/2) - price ≤ new) :
    old + ⟪g,p+v-x⟫ + 0.000013*(‖v‖^2/2) -
       100000000*‖p-x‖^2 - price ≤ new := by
  have k := mul_le_mul_of_nonneg_right lip (norm_nonneg v)
  have j := (abs_le.mp (abs_real_inner_le_norm (h-g) v)).1
  rw [inner_sub_left] at j
  rw [show p+v-x = p-x+v by abel,inner_add_right]
  linarith only [j,k,tay,supp,sq_nonneg (20*‖p-x‖ - 0.000006*‖v‖),
    sq_nonneg ‖p-x‖, sq_nonneg ‖v‖]

theorem log_cap {b : ℝ} (hb : 0 < b) :
    log b ≤ 75+b/1e25 := by
  have h : log (10:ℝ) ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have u := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
    linarith
  have v := log_le_sub_one_of_pos (show 0 < b/(10:ℝ)^25 by positivity)
  rw [log_div hb.ne' (by norm_num), log_pow] at v
  norm_num at v
  linarith

theorem bad {b : ℝ} (hb : 1e25 ≤ b) :
    13 + 1.5*log b - 0.00001*b*0.8*(4.5e-9)^2/2 ≤ -6e-23*b := by
  linarith only [hb,log_cap (show 0 < b by linarith)]

noncomputable def cost (b n s t d : ℝ) :=
  b*d^2*n + (14+1.5*log b+150*b*d+11+1e10*b*d^2)*s +
    1e8*(310+1e6*b*d^2)*t

theorem price {b n s t d : ℝ} (hb : 1e25 ≤ b)
    (hn : n ≤ 1000) (hn0 : 0 ≤ n) (hs : s ≤ 6e6*n) (hs0 : 0 ≤ s)
    (ht : t ≤ 1e8*n) (ht0 : 0 ≤ t) (hd : 0 ≤ d) (hD : d ≤ 1e-18) :
    cost b n s t d ≤ 0.0004*b := by
  have h : 0 < b := by linarith
  have h2 : d^2 ≤ (1e-18:ℝ)^2 := by gcongr
  have c {a A : ℝ} (p : 0 ≤ a) (q : a ≤ A) :
      b*d^2*a ≤ b*(1e-18)^2*A := by gcongr
  have e : b*d*s ≤ b*1e-18*6e9 := by
    have k : s ≤ 6e9 := by linarith
    gcongr
  have m := mul_le_mul_of_nonneg_right (log_cap h) hs0
  unfold cost
  linarith only [hb,ht,hs,hn,m,c hn0 hn,c hs0 (show s ≤ 6e9 by linarith),
    c ht0 (show t ≤ 1e11 by linarith),e,
    mul_le_mul_of_nonneg_right (show s ≤ 6e9 by linarith) h.le]

end DoubleDelete

