module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# Chord supports for a pinned Wilson layer

All comparison points may be arbitrarily far from the reference on
the quaternion spheres. A scalar supporting line of the radial log
normalizer is the hypothesis on the observation law.
-/

@[expose] public section
namespace ChordSupport
open scoped RealInnerProductSpace Quaternion
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_inner {x y : E} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ⟪x,y⟫ = 1-‖x-y‖^2 / 2 := by
  rw [norm_sub_sq_real, hx, hy]
  ring

theorem low_inner (x y : E) : -(‖x‖*‖y‖) ≤ ⟪x,y⟫ :=
  (abs_le.mp (abs_real_inner_le_norm x y)).1

theorem inner_left (w a n : ℍ) :
    ⟪w*n, w*a⟫ = ‖w‖^2 * ⟪n,a⟫ := by
  have h := norm_sub_sq_real (w*n) (w*a)
  rw [← mul_sub, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, norm_sub_sq_real] at h
  linarith

/-- Simultaneously move the even input and the trial direction. -/
theorem trial {a b n : ℍ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hn : ‖n‖=1) :
    ∃ p : ℍ, ‖p‖=1 ∧ ‖p-n‖=‖b-a‖ ∧ ‖(p-n)-(b-a)‖=‖b-a‖*‖n-a‖ ∧
      ⟪p-n,b-a⟫ = ‖b-a‖^2 * ⟪n,a⟫ := by
  let r := b*a⁻¹
  have hr : r*a=b := by
    have hx : a ≠ 0 := by intro h; simp [h] at ha
    unfold r
    rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
  have h1 : ‖r‖=1 := by simp [r,norm_mul,ha,hb]
  have h2 : b-a=(r-1)*a := by rw [sub_mul,hr,one_mul]
  have h3 : ‖b-a‖=‖r-1‖ := by rw [h2,norm_mul,ha,mul_one]
  refine ⟨r*n, by rw [norm_mul,h1,hn,mul_one], ?_, ?_, ?_⟩
  · rw [show r*n-n=(r-1)*n by rw [sub_mul,one_mul], norm_mul,hn,h3,mul_one]
  · rw [show r*n-n=(r-1)*n by rw [sub_mul,one_mul], h3,h2,←mul_sub,norm_mul]
  · rw [show r*n-n=(r-1)*n by rw [sub_mul,one_mul], h3,h2,inner_left]

/-- Where a derivative on a unit sphere acts on a chord. -/
def tan (a x : E) := x + (‖x‖^2/2) • a

theorem tan_orthogonal {a b : E} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    ⟪tan a (b-a),a⟫ = 0 := by
  simp only [tan,inner_add_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,ha,unit_inner hb ha]
  ring

def side (a b x y : ℍ) := tan a x * b + a * tan b y

theorem side_identity (a b x y : ℍ) :
    (a+x)*(b+y)-a*b =
      side a b x y + x*y - ((‖x‖^2+‖y‖^2)/2) • (a*b) := by
  simp only [side, tan, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

theorem side_lower (p a b x y : ℍ) (h : ⟪p,a*b⟫ = ‖p‖^2/2) :
    -((‖p‖+‖p‖^2/2)/2)*(‖x‖^2+‖y‖^2) ≤
      ⟪p, (a+x)*(b+y)-a*b⟫ - ⟪p, side a b x y⟫ := by
  rw [side_identity, inner_sub_right, inner_add_right, real_inner_smul_right, h]
  have g := low_inner p (x*y)
  rw [norm_mul] at g
  linarith only [g, mul_nonneg (norm_nonneg p) (sq_nonneg (‖x‖-‖y‖))]

/-- Global transverse Wilson support with the two product paths ab and cd. -/
theorem plaquette {a b c d : ℍ} (x y z w : ℍ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1) :
    let p := a*b-c*d
    ‖p‖^2/2+⟪p,side a b x y-side c d z w⟫ -
        (‖p‖+‖p‖^2/2)/2*(‖x‖^2+‖y‖^2+‖z‖^2+‖w‖^2) ≤
      ‖(a+x)*(b+y)-(c+z)*(d+w)‖^2/2 := by
  let p := a*b-c*d
  have h1 : ‖a*b‖=1 := by rw [norm_mul,ha,hb,mul_one]
  have h2 : ‖c*d‖=1 := by rw [norm_mul,hc,hd,mul_one]
  have h3 : ⟪p,a*b⟫=‖p‖^2/2 := by
    unfold p
    rw [inner_sub_left,real_inner_self_eq_norm_sq,h1,real_inner_comm (a*b),unit_inner h1 h2]
    ring
  have h4 : ⟪-p,c*d⟫=‖-p‖^2/2 := by
    unfold p
    rw [inner_neg_left,inner_sub_left,real_inner_self_eq_norm_sq,h2,norm_neg,unit_inner h1 h2]
    ring
  have m := side_lower p a b x y h3
  have n := side_lower (-p) c d z w h4
  rw [norm_neg, inner_neg_left, inner_neg_left] at n
  let q := (a+x)*(b+y)-a*b - ((c+z)*(d+w)-c*d)
  rw [show (a+x)*(b+y)-(c+z)*(d+w)=p+q by unfold p q; abel, norm_add_sq_real]
  dsimp only
  rw [inner_sub_right]
  change ‖p‖^2/2 + (⟪p,side a b x y⟫ - ⟪p,side c d z w⟫) - _ ≤ _
  have ho := sq_nonneg ‖q‖
  rw [show ⟪p,q⟫ = ⟪p,(a+x)*(b+y)-a*b⟫-⟪p,(c+z)*(d+w)-c*d⟫ by
    unfold q; rw [inner_sub_right]]
  unfold p at *
  linarith only [m,n,ho]

/-- Split the log pressure between two linear supports at unit directions. -/
theorem spend {w n p : E} (hn : ‖n‖=1) (hp : ‖p‖=1)
    {m A F : ℝ} (hA : 1/2 ≤ A) (hF : 8*A*(‖w‖-m) ≤ F) :
    8*A*(⟪n,w⟫-m) + 4*⟪p-n,w⟫ ≤ F := by
  have h1 := real_inner_le_norm n w
  have h2 := real_inner_le_norm p w
  rw [hn,one_mul] at h1
  rw [hp,one_mul] at h2
  rw [inner_sub_left]
  linarith only [hF,h2,mul_nonneg (show 0 ≤ 8*A-4 by linarith) (sub_nonneg.mpr h1)]

def avg (x y z : E) := (1/2:ℝ) • x + (1/4:ℝ) • y + (1/4:ℝ) • z

theorem avg_add (a u v x y z : E) :
    avg (a+x) (u+y) (v+z) = avg a u v + avg x y z := by
  unfold avg
  module

theorem rem {a n p x : E} (y z : E) (ha : ‖a‖=1) (hn : ‖n‖=1)
    (h0 : ‖(p-n)-x‖=‖x‖*‖n-a‖)
    (h1 : ⟪p-n,x⟫ = ‖x‖^2 * ⟪n,a⟫) :
    -(‖n-a‖^2 * ‖x‖^2) - ‖n-a‖*‖x‖*(‖y‖+‖z‖) ≤
      4*⟪p-n-x,avg x y z⟫ := by
  have h2 := low_inner (p-n-x) y
  have h3 := low_inner (p-n-x) z
  rw [h0] at h2 h3
  have h4 : ⟪p-n-x,x⟫ = - ‖n-a‖^2 * ‖x‖^2/2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,h1,unit_inner hn ha]
    ring
  simp only [avg, inner_add_right, real_inner_smul_right, h4]
  linarith only [h2,h3]

def lin (a u v M J x y z : E) :=
  -4*⟪tan a x,M⟫ - 4*⟪J,avg (tan a x) (tan u y) (tan v z)⟫

def leg (a v M : E) (P : ℝ) := 4-4*⟪a,M⟫-8*⟪v,M⟫+P

theorem support {a n M p x : E} (u v V y z : E)
    {m A P P' : ℝ} (ha : ‖a‖=1) (hn : ‖n‖=1) (hp : ‖p‖=1)
    (hM : M=m • n) (hA : 1/2 ≤ A)
    (hF : 8*A*(‖M+avg x y z‖-m) ≤ P'-P)
    (hp0 : ‖p-n‖=‖x‖) (hp1 : ‖p-n-x‖=‖x‖*‖n-a‖)
    (hp2 : ⟪p-n,x⟫=‖x‖^2*⟪n,a⟫) :
    let J := a+(2:ℝ) • V-(2*A) • n
    let h := ‖n-a‖
    lin a u v M J x y z +
      (⟪J,a⟫-(m+1)*h^2)*‖x‖^2 + ⟪J,u⟫/2*‖y‖^2 + ⟪J,v⟫/2*‖z‖^2 -
        h*‖x‖*(‖y‖+‖z‖) ≤ leg (a+x) V (M+avg x y z) P' - leg a V M P := by
  have hr := rem y z ha hn hp1 hp2
  have hf := spend hn hp hA hF
  have hnM : ⟪n,M⟫=m := by
    rw [hM, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have haM : ⟪a,M⟫=m*(1-‖n-a‖^2/2) := by
    rw [hM,real_inner_smul_right,real_inner_comm, unit_inner hn ha]
  have hpM : ⟪p-n,M⟫= -m*‖x‖^2/2 := by
    rw [hM,real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,hn,
      unit_inner hp hn,hp0]
    ring
  have hj : ⟪a+(2:ℝ) • V-(2*A) • n,avg x y z⟫ =
      ⟪a,avg x y z⟫+2*⟪V,avg x y z⟫-2*A*⟪n,avg x y z⟫ := by
    rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [inner_add_right,inner_add_right,hnM,hpM] at hf
  rw [inner_sub_left] at hr
  have he (J : E) : lin a u v M J x y z =
      -4*⟪x,M⟫-2*‖x‖^2*⟪a,M⟫ - 4*⟪J,avg x y z⟫ -
        ‖x‖^2*⟪J,a⟫ - ‖y‖^2/2*⟪J,u⟫ - ‖z‖^2/2*⟪J,v⟫ := by
    simp only [lin, tan, avg, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  dsimp only
  rw [he, hj]
  simp only [leg, inner_add_left, inner_add_right,haM]
  linarith only [hr,hf]

def evenCost (a n J : E) (m : ℝ) :=
  ⟪J,a⟫ - (m+1)*‖n-a‖^2 - ‖n-a‖

def oddCost (a n J u : E) := (⟪J,u⟫ - ‖n-a‖)/2

/-- One complete kinetic triple. The scalar P is log normalizer divided
by the inverse coupling, with a common additive constant allowed. -/
theorem quaternion_support {a b u v u' v' V n : ℍ}
    {m A P P' : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hn : ‖n‖=1)
    (hM : avg a u v=m • n) (hA : 1/2 ≤ A)
    (hF : 8*A*(‖avg b u' v'‖-m) ≤ P'-P) :
    let J := a+(2:ℝ) • V-(2*A) • n
    lin a u v (avg a u v) J (b-a) (u'-u) (v'-v) +
      evenCost a n J m*‖b-a‖^2 + oddCost a n J u*‖u'-u‖^2 + oddCost a n J v*‖v'-v‖^2 ≤
      leg b V (avg b u' v') P' - leg a V (avg a u v) P := by
  obtain ⟨p,hp,h0,h1,h2⟩ := trial ha hb hn
  have hsum : avg a u v + avg (b-a) (u'-u) (v'-v) = avg b u' v' := by
    rw [← avg_add, add_sub_cancel, add_sub_cancel, add_sub_cancel]
  rw [← hsum] at hF
  have h := support u v V (u'-u) (v'-v) ha hn hp hM hA hF h0 h1 h2
  rw [hsum,add_sub_cancel] at h
  have t := mul_nonneg (norm_nonneg (n-a))
    (add_nonneg (sq_nonneg (‖b-a‖-‖u'-u‖)) (sq_nonneg (‖b-a‖-‖v'-v‖)))
  dsimp only [evenCost,oddCost] at h ⊢
  linarith only [h,t]

theorem even_bound {a n V : E} {m A r h : ℝ} (ha : ‖a‖=1) (hn : ‖n‖=1) (hV : ‖V‖=1)
    (hm : m ≤ 1) (hA : A ≤ 1) (hr : ‖V-a‖ ≤ r) (hh : ‖n-a‖ ≤ h)
    (hna : 0 ≤ ⟪n,a⟫) :
    1-r^2-h^2-h ≤ evenCost a n (a+(2:ℝ) • V-(2*A) • n) m := by
  have ht : 2*A*⟪n,a⟫ ≤ 2*(1-‖n-a‖^2/2) := by
    rw [← unit_inner hn ha]
    exact mul_le_mul_of_nonneg_right (by linarith) hna
  have hs := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hu := pow_le_pow_left₀ (norm_nonneg _) hh 2
  simp only [evenCost,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,ha,unit_inner hV ha]
  linarith only [ht,hs,hu,hh,mul_le_mul_of_nonneg_right hm (sq_nonneg ‖n-a‖)]

theorem odd_bound {a n V u : E} {A r h : ℝ}
    (ha : ‖a‖=1) (hn : ‖n‖=1) (hV : ‖V‖=1) (hu : ‖u‖=1)
    (hA0 : 0 ≤ A) (hA : A ≤ 1) (hr : ‖V-u‖ ≤ r) (hk : ‖a-u‖ ≤ r) (hh : ‖n-a‖ ≤ h) :
    (1-3*r^2/2-h)/2 ≤ oddCost a n (a+(2:ℝ) • V-(2*A) • n) u := by
  have ht : A * ⟪n,u⟫ ≤ 1 := by
    have q := real_inner_le_norm n u
    rw [hn,hu,one_mul] at q
    exact (mul_le_of_le_one_right hA0 q).trans hA
  have hs := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) hk 2
  simp only [oddCost,inner_sub_left,inner_add_left,real_inner_smul_left,
    unit_inner hV hu,unit_inner ha hu]
  linarith only [ht,hs,hb,hh]

theorem cap {a n : E} (ha : ‖a‖=1) (hn : ‖n‖=1)
    {d m r h : ℝ} (hd : 1-r^2/4 ≤ d) (hm : m^2 ≤ d)
    (hp : 0 < m) (hc : m*⟪n,a⟫=d)
    (hh : 0 ≤ h) (hl : 0 < 1-r^2/4)
    (ht : (1-h^2/2)^2 ≤ 1-r^2/4) :
    ‖n-a‖ ≤ h := by
  have hd0 := hl.trans_le hd
  have hd2 : d ≤ ⟪n,a⟫^2 := by
    have ht' := mul_le_mul_of_nonneg_right hm (sq_nonneg ⟪n,a⟫)
    apply le_of_mul_le_mul_left _ hd0
    rw [← sq d, show d^2 = m^2*⟪n,a⟫^2 by rw [← hc, mul_pow]]
    exact ht'
  have he : 0 ≤ ⟪n,a⟫ := nonneg_of_mul_nonneg_right (hc.symm ▸ hd0.le) hp
  have hh' : 1-h^2/2 ≤ ⟪n,a⟫ := by nlinarith
  rw [unit_inner hn ha] at hh'
  nlinarith

/-- The transverse penalty uses four transverse faces per link. -/
theorem budget {r h : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3/10)
    (hh : 0 ≤ h) (hh' : h ≤ 151/1000) :
    3/125 ≤ 1-r^2-h^2-h - 2*(r+r^2/2) ∧
    3/125 ≤ 1-3*r^2/2-h - 2*(r+r^2/2) := by
  have hr2 := pow_le_pow_left₀ hr hr' 2
  have hh2 := pow_le_pow_left₀ hh hh' 2
  constructor <;> linarith

omit [InnerProductSpace ℝ E] in
theorem unique {D : Set E} {F : E → ℝ} {x : E} {k : ℝ} (hk : 0 < k)
    (h : ∀ y ∈ D, F x + k*‖y-x‖^2 ≤ F y) (y : E) (hd : y ∈ D) (hy : F y ≤ F x) : y=x := by
  by_contra hh
  have h0 : 0 < k*‖y-x‖^2 := mul_pos hk
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hh)) 2)
  linarith [h y hd]

/-- A posteriori enclosure from a measured residual in the product 2-norm. -/
theorem locate {x y g : E} {k : ℝ} (hk : 0 < k)
    (h : ⟪g,y-x⟫ + k*‖y-x‖^2 ≤ 0) : ‖y-x‖ ≤ ‖g‖/k := by
  have h1 := low_inner g (y-x)
  rcases (norm_nonneg (y-x)).eq_or_lt with h0|h0
  · rw [← h0]
    positivity
  rw [le_div_iff₀ hk]
  apply le_of_mul_le_mul_right _ h0
  linarith

end
end ChordSupport
