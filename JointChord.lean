module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# Global chord bounds with several simultaneous pinned layers

The input and output of a pin may both move. The word estimates hold
on entire quaternion spheres. In the last estimate two parallel transports
have their own angular errors relative to the direction of the mean.
-/

@[expose] public section
namespace JointChord
open scoped Quaternion RealInnerProductSpace
noncomputable section

theorem low (v w : ℍ) : - (‖v‖ * ‖w‖) ≤ ⟪v,w⟫ :=
  (abs_le.mp (abs_real_inner_le_norm _ _)).1

theorem left (u x y : ℍ) : ⟪u*x, u*y⟫ = ‖u‖^2*⟪x,y⟫ := by
  have h := norm_sub_sq_real (u*x) (u*y)
  rw [← mul_sub,norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow,norm_sub_sq_real] at h
  linarith

theorem right (x y u : ℍ) : ⟪x*u, y*u⟫ = ‖u‖^2*⟪x,y⟫ := by
  have h := norm_sub_sq_real (x*u) (y*u)
  rw [← sub_mul,norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow,norm_sub_sq_real] at h
  linarith

theorem polar {x y : ℍ} (hx : ‖x‖=1) (hy : ‖y‖=1) : ⟪y-x,x⟫ = -‖y-x‖^2/2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,hx,hy]
  ring

structure Edge where
  x : ℍ
  y : ℍ
  hx : ‖x‖=1
  hy : ‖y‖=1

def Edge.d (e : Edge) := e.y-e.x
def Edge.size (e : Edge) := ‖e.d‖
def Edge.tan (e : Edge) := e.d + (e.size^2/2) • e.x

theorem Edge.orth (e : Edge) : ⟪e.tan,e.x⟫ = 0 := by
  unfold tan size d
  rw [inner_add_left,polar e.hx e.hy,real_inner_smul_left,real_inner_self_eq_norm_sq,e.hx]
  ring

def word (f : Edge → ℍ) (w : List Edge) : ℍ := (w.map f).prod
def dist (w : List Edge) : ℝ := (w.map Edge.size).sum

def tangent : List Edge → ℍ
  | [] => 0
  | e :: l => e.tan * word Edge.x l + e.x * tangent l

def change (w : List Edge) := word Edge.y w - word Edge.x w
def rem (w : List Edge) := change w - tangent w

theorem word_cons (f : Edge → ℍ) (e : Edge) (l : List Edge) :
    word f (e::l) = f e * word f l := by simp [word]

theorem unit (f : Edge → ℍ) (hf : ∀ e, ‖f e‖=1) (l : List Edge) :
    ‖word f l‖=1 := by
  induction l with
  | nil => simp [word]
  | cons e l ih => rw [word_cons,norm_mul,hf,ih,one_mul]

theorem orth (l : List Edge) : ⟪tangent l,word Edge.x l⟫=0 := by
  induction l with
  | nil => simp [tangent]
  | cons e l ih =>
    rw [tangent,word_cons,inner_add_left,right,left,e.orth,ih]
    ring

theorem change_cons (e : Edge) (l : List Edge) :
    change (e::l) = e.d * word Edge.y l + e.x * change l := by
  simp only [change,word_cons,Edge.d,sub_mul,mul_sub]
  abel

theorem change_bound (l : List Edge) : ‖change l‖ ≤ dist l := by
  induction l with
  | nil => simp [change,word,dist]
  | cons e l ih =>
    rw [change_cons]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,e.hx,unit Edge.y Edge.hy,mul_one,one_mul]
    exact add_le_add le_rfl ih

theorem rem_cons (e : Edge) (l : List Edge) :
    rem (e::l) = (-(e.size^2/2)) • (e.x * word Edge.x l)
      + e.d * change l + e.x * rem l := by
  rw [rem,change_cons,tangent,rem,Edge.tan,add_mul,smul_mul_assoc]
  simp only [change, mul_sub,neg_smul]
  abel

theorem rem_bound (l : List Edge) : ‖rem l‖ ≤ dist l ^ 2 / 2 := by
  induction l with
  | nil => simp [dist,rem,change,tangent,word]
  | cons e l ih =>
    rw [rem_cons]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
    rw [norm_smul,norm_mul,norm_mul,norm_mul,e.hx,unit Edge.x Edge.hx,
      Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0 ≤ e.size^2/2)]
    have h := mul_le_mul_of_nonneg_left (change_bound l) (norm_nonneg e.d)
    change _ ≤ (e.size + dist l)^2 / 2
    unfold Edge.size
    linarith

theorem radial (l : List Edge) : ⟪word Edge.x l,rem l⟫= -‖change l‖^2/2 := by
  rw [real_inner_comm,rem,inner_sub_left,orth,sub_zero,change,
    polar (unit Edge.x Edge.hx l) (unit Edge.y Edge.hy l)]

/-- Keep the entire Wilson increment square in the comparison. -/
theorem wilson (l : List Edge) :
    ‖change l‖^2/2 - ‖word Edge.x l-1‖* (dist l^2/2) ≤ ⟪-(1:ℍ),rem l⟫ := by
  have h := low (word Edge.x l-1) (rem l)
  rw [inner_sub_left,radial] at h
  rw [inner_neg_left]
  linarith only [h,mul_le_mul_of_nonneg_left (rem_bound l) (norm_nonneg (word Edge.x l-1))]

theorem pin_error (l : List Edge) (n : ℍ) {A r : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1)
    (hr : ‖word Edge.x l-1‖ ≤ r) (hn : ‖n-1‖ ≤ r) :
    -r * (dist l^2/2) ≤ ⟪A • n - (1:ℍ),rem l⟫ := by
  have h1 := low (n-1) (rem l)
  have h2 := wilson l
  have h3 : -r * (dist l^2/2) ≤ ⟪n-1,rem l⟫ := by
    have h := mul_le_mul hn (rem_bound l) (norm_nonneg _) ((norm_nonneg _).trans hn)
    linarith
  have h4 : -r * (dist l^2/2) ≤ ⟪-(1:ℍ),rem l⟫ := by
    have h := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ dist l^2/2)
    linarith [sq_nonneg ‖change l‖]
  rw [inner_sub_left,real_inner_smul_left]
  rw [inner_sub_left] at h3
  rw [inner_neg_left] at h4
  linarith only [mul_le_mul_of_nonneg_left h3 hA0,
    mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hA)]

/-- The norm part of the pin is compared in its new output frame. -/
theorem pressure {m A dP : ℝ} {n Y T R : ℍ} (hn : ‖n‖=1)
    (h : A*(‖Y‖-m) ≤ dP) (hT : Y=m • n + T + R) :
    A*(‖Y‖-⟪n,Y⟫) + ⟪A • n - 1,R⟫ ≤
      dP - ⟪(1:ℍ),Y-m • n⟫ - ⟪A • n - 1,T⟫ := by
  have he : ⟪n,Y⟫=m+⟪n,T⟫+⟪n,R⟫ := by
    rw [hT,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  have ht : Y-m • n=T+R := by rw [hT]; abel
  rw [he,ht,inner_add_right,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left]
  linarith only [h]

theorem side (R a u q : ℍ) :
    (‖u-R‖^2-‖a-R‖^2-‖u-a‖^2)/2 - ‖q-1‖*‖a-R‖*‖u-a‖ ≤
    ⟪a-R,(u-a)*q⟫ := by
  have h1 := low (a-R) ((u-a)*(q-1))
  rw [norm_mul,mul_sub,mul_one,inner_sub_right] at h1
  have h2 := norm_add_sq_real (a-R) (u-a)
  rw [show a-R+(u-a) = u-R by abel] at h2
  linarith

/-- Three comparisons seen in the frame of the base triple. N is the
new observed mean after removing the old mean's unit phase on the right.
The other two phases q and p can differ at the two transported legs. -/
theorem rotated {R a u v q p N : ℍ} {m : ℝ}
    (hR : ‖R‖=1) (ha : ‖a‖=1)
    (hN : (4:ℝ) • N = (4*m) • a + (u-a)*q + (v-a)*p) :
    (2*m-1)*‖a-R‖^2 + (‖u-R‖^2+‖v-R‖^2)/2 -
      ‖a-R‖*(‖q-1‖*‖u-a‖+‖p-1‖*‖v-a‖) ≤
      (‖u-a‖^2+‖v-a‖^2)/2 + 4*(‖N‖-⟪R,N⟫) := by
  have h0 := real_inner_le_norm a N
  rw [ha,one_mul] at h0
  have h1 := congrArg (fun w => ⟪a-R,w⟫) hN
  rw [real_inner_smul_right,inner_add_right,inner_add_right,real_inner_smul_right] at h1
  have he : ⟪a-R,a⟫=‖a-R‖^2/2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,ha,hR,real_inner_comm R a]
    ring
  rw [he,inner_sub_left] at h1
  linarith only [h0,h1,side R a u q,side R a v p]

theorem spend (R a u : ℍ) {H : ℝ} (hH : 0 ≤ H) {q : ℍ} (hq : ‖q-1‖ ≤ H) :
    ‖a-R‖*‖q-1‖*‖u-a‖ ≤ H*(3*‖a-R‖^2+‖u-R‖^2)/2 := by
  have ht : ‖u-a‖ ≤ ‖u-R‖+‖a-R‖ := by
    rw [← norm_neg (a-R),neg_sub]
    simpa only [sub_add_sub_cancel] using norm_add_le (u-R) (R-a)
  have h := mul_le_mul hq ht (norm_nonneg _) hH
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (a-R)),
    mul_nonneg hH (sq_nonneg (‖u-R‖-‖a-R‖))]

theorem triple {R a u v q p N : ℍ} {m H : ℝ}
    (hR : ‖R‖=1) (ha : ‖a‖=1) (hm : m ≤ 1)
    (hN : (4:ℝ) • N = (4*m) • a + (u-a)*q + (v-a)*p)
    (hH : 0 ≤ H) (hq : ‖q-1‖ ≤ H) (hp : ‖p-1‖ ≤ H) :
    (2*m-1-3*H) * (‖a-R‖^2 + (‖u-R‖^2+‖v-R‖^2)/2) ≤
      (‖u-a‖^2+‖v-a‖^2)/2 + 4*(‖N‖-⟪R,N⟫) := by
  have h0 := rotated hR ha hN
  have h1 := spend R a u hH hq
  have h2 := spend R a v hH hp
  have h3 := mul_nonneg (show 0 ≤ 1-m+H by linarith)
    (add_nonneg (sq_nonneg ‖u-R‖) (sq_nonneg ‖v-R‖))
  linarith only [h0,h1,h2,h3]

/-- The transverse endpoint bound with weight 3/5 at even slices,
1/5 at each of two odd neighbors, paired with the axial price 2t. -/
theorem junction (x y a t : ℝ) :
    ((3*x+2*y+12*a+8*t)/5)^2 + (2*t)^2 ≤
      11*((x^2+y^2)/2+a^2+t^2) := by
  let w := (3*x+2*y+12*a+8*t)/5
  have h : 0 ≤ 11/2*(x-6/55*w)^2+11/2*(y-4/55*w)^2+
      11*(a-12/55*w)^2+7*(t-8/35*w)^2+31/1925*w^2 := by positivity
  unfold w at h
  linarith only [h,sq_nonneg ((3*x+2*y+12*a+8*t)/5)]

theorem growth (X Y A B F D E : ℝ) (hy : 0 ≤ Y) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h1 : X^2 = Y^2+A+B)
    (h2 : F ≤ Real.sqrt 11 * Y + 21*D)
    (h3 : 995/1000 * (E^2-B) ≤ F^2/2 + 2*A) :
    E ≤ 236/100*|X| + 15*D := by
  have hk := Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)
  have ht : Real.sqrt 11 ≤ 332/100 := by nlinarith
  have he : Y ≤ |X| := by nlinarith [sq_abs X, abs_nonneg X]
  have hf3 := pow_le_pow_left₀ hf (h2.trans
    (show Real.sqrt 11 * Y + 21*D ≤ 332/100*Y + 21*D from
      add_le_add (mul_le_mul_of_nonneg_right ht hy) le_rfl)) 2
  have h4 : E^2 ≤ (236/100*|X|+15*D)^2 := by
    linarith only [h1,ha,hb,hf3,h3,sq_nonneg X,sq_nonneg D,sq_abs X,
      mul_le_mul_of_nonneg_right he hd, mul_nonneg (abs_nonneg X) hd]
  nlinarith only [h4,show 0 ≤ 236/100*|X|+15*D by positivity]


/- Closed-loop comparison for 2 directional factors. Here e is the square root of
   the total retained positive cost, and d_i the whole-level chord norms. -/
theorem layers2 {e L z0 d0 z1 d1 : ℝ}
    (he : 0 ≤ e) (hr : e^2 - (45/100000) *
      (18*d0^2+36*d1^2) ≤ L)
    (hz0 : z0 ≤ 1003/1000*e)
    (hz1 : z1 ≤ 236/100*z0 + 15*(45/100000)*d1)
    (hc0 : d0 ≤ 1415/1000*(z0 + d1))
    (hc1 : d1 ≤ 1415/1000*(z1))
    (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1)
    : (1/100)*(d0^2+d1^2) ≤ L := by
  have s0 := pow_le_pow_left₀ hd0 (show d0 ≤ 621/100*e by
    linarith only [hc0,hc1,hz0,hz1,he]) 2
  have s1 := pow_le_pow_left₀ hd1 (show d1 ≤ 339/100*e by
    linarith only [hc0,hc1,hz0,hz1,he]) 2
  linarith only [hr,sq_nonneg e,s0,s1]

/- Closed-loop comparison for 3 directional factors. Here e is the square root of
   the total retained positive cost, and d_i the whole-level chord norms. -/
theorem layers3 {e L z0 d0 z1 d1 z2 d2 : ℝ}
    (he : 0 ≤ e) (hr : e^2 - (24/1000000) *
      (18*d0^2+36*d1^2+60*d2^2) ≤ L)
    (hz0 : z0 ≤ 1003/1000*e)
    (hz1 : z1 ≤ 236/100*z0 + 15*(24/1000000)*d1)
    (hz2 : z2 ≤ 236/100*z1 + 15*(24/1000000)*d2)
    (hc0 : d0 ≤ 1415/1000*(z0 + d1))
    (hc1 : d1 ≤ 1415/1000*(z1 + d2))
    (hc2 : d2 ≤ 1415/1000*(z2))
    (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1)
    (hd2 : 0 ≤ d2)
    : (65/100000)*(d0^2+d1^2+d2^2) ≤ L := by
  have s0 := pow_le_pow_left₀ hd0 (show d0 ≤ 2204/100*e by
    linarith only [hc0,hc1,hc2,hz0,hz1,hz2,he]) 2
  have s1 := pow_le_pow_left₀ hd1 (show d1 ≤ 1458/100*e by
    linarith only [hc0,hc1,hc2,hz0,hz1,hz2,he]) 2
  have s2 := pow_le_pow_left₀ hd2 (show d2 ≤ 793/100*e by
    linarith only [hc0,hc1,hc2,hz0,hz1,hz2,he]) 2
  linarith only [hr,sq_nonneg e,s0,s1,s2]

/- Closed-loop comparison for 4 directional factors. Here e is the square root of
   the total retained positive cost, and d_i the whole-level chord norms. -/
theorem layers4 {e L z0 d0 z1 d1 z2 d2 z3 d3 : ℝ}
    (he : 0 ≤ e) (hr : e^2 - (17/10000000) *
      (18*d0^2+36*d1^2+60*d2^2+64*d3^2) ≤ L)
    (hz0 : z0 ≤ 1003/1000*e)
    (hz1 : z1 ≤ 236/100*z0 + 15*(17/10000000)*d1)
    (hz2 : z2 ≤ 236/100*z1 + 15*(17/10000000)*d2)
    (hz3 : z3 ≤ 236/100*z2 + 15*(17/10000000)*d3)
    (hc0 : d0 ≤ 1415/1000*(z0 + d1))
    (hc1 : d1 ≤ 1415/1000*(z1 + d2))
    (hc2 : d2 ≤ 1415/1000*(z2 + d3))
    (hc3 : d3 ≤ 1415/1000*(z3))
    (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1)
    (hd2 : 0 ≤ d2)
    (hd3 : 0 ≤ d3)
    : (5/100000)*(d0^2+d1^2+d2^2+d3^2) ≤ L := by
  have s0 := pow_le_pow_left₀ hd0 (show d0 ≤ 7490/100*e by
    linarith only [hc0,hc1,hc2,hc3,hz0,hz1,hz2,hz3,he]) 2
  have s1 := pow_le_pow_left₀ hd1 (show d1 ≤ 5193/100*e by
    linarith only [hc0,hc1,hc2,hc3,hz0,hz1,hz2,hz3,he]) 2
  have s2 := pow_le_pow_left₀ hd2 (show d2 ≤ 3433/100*e by
    linarith only [hc0,hc1,hc2,hc3,hz0,hz1,hz2,hz3,he]) 2
  have s3 := pow_le_pow_left₀ hd3 (show d3 ≤ 1867/100*e by
    linarith only [hc0,hc1,hc2,hc3,hz0,hz1,hz2,hz3,he]) 2
  linarith only [hr,sq_nonneg e,s0,s1,s2,s3]

/- Closed-loop comparison for 8 directional factors. Here e is the square root of
   the total retained positive cost, and d_i the whole-level chord norms. -/
theorem layers8 {e L z0 d0 z1 d1 z2 d2 z3 d3 z4 d4 z5 d5 z6 d6 z7 d7 : ℝ}
    (he : 0 ≤ e) (hr : e^2 - (88/1000000000000) *
      (18*d0^2+36*d1^2+60*d2^2+64*d3^2+56*d4^2+36*d5^2+60*d6^2+64*d7^2) ≤ L)
    (hz0 : z0 ≤ 1003/1000*e)
    (hz1 : z1 ≤ 236/100*z0 + 15*(88/1000000000000)*d1)
    (hz2 : z2 ≤ 236/100*z1 + 15*(88/1000000000000)*d2)
    (hz3 : z3 ≤ 236/100*z2 + 15*(88/1000000000000)*d3)
    (hz4 : z4 ≤ 236/100*z3 + 15*(88/1000000000000)*d4)
    (hz5 : z5 ≤ 236/100*z4 + 15*(88/1000000000000)*d5)
    (hz6 : z6 ≤ 236/100*z5 + 15*(88/1000000000000)*d6)
    (hz7 : z7 ≤ 236/100*z6 + 15*(88/1000000000000)*d7)
    (hc0 : d0 ≤ 1415/1000*(z0 + d1))
    (hc1 : d1 ≤ 1415/1000*(z1 + d2))
    (hc2 : d2 ≤ 1415/1000*(z2 + d3))
    (hc3 : d3 ≤ 1415/1000*(z3 + d4))
    (hc4 : d4 ≤ 1415/1000*(z4 + d5))
    (hc5 : d5 ≤ 1415/1000*(z5 + d6))
    (hc6 : d6 ≤ 1415/1000*(z6 + d7))
    (hc7 : d7 ≤ 1415/1000*(z7))
    (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1)
    (hd2 : 0 ≤ d2)
    (hd3 : 0 ≤ d3)
    (hd4 : 0 ≤ d4)
    (hd5 : 0 ≤ d5)
    (hd6 : 0 ≤ d6)
    (hd7 : 0 ≤ d7)
    : (28/10000000000)*(d0^2+d1^2+d2^2+d3^2+d4^2+d5^2+d6^2+d7^2) ≤ L := by
  have s0 := pow_le_pow_left₀ hd0 (show d0 ≤ 938156/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  have s1 := pow_le_pow_left₀ hd1 (show d1 ≤ 662907/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  have s2 := pow_le_pow_left₀ hd2 (show d2 ≤ 468249/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  have s3 := pow_le_pow_left₀ hd3 (show d3 ≤ 330360/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  have s4 := pow_le_pow_left₀ hd4 (show d4 ≤ 232151/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  have s5 := pow_le_pow_left₀ hd5 (show d5 ≤ 160953/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  have s6 := pow_le_pow_left₀ hd6 (show d6 ≤ 106405/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  have s7 := pow_le_pow_left₀ hd7 (show d7 ≤ 57869/100*e by
    linarith only [hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,he]) 2
  linarith only [hr,sq_nonneg e,s0,s1,s2,s3,s4,s5,s6,s7]
end
end JointChord
