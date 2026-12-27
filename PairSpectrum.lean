module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# A common bound on the planar Gaussian pair recursion

The two choices are the exchange of coordinate labels and the relative
reflection sign. The matrix coefficients in midpoint frames are a
compression of the orthogonal sum of the two forms at the corners.
-/

@[expose] public section
noncomputable section
namespace PairSpectrum

structure State where
  x : ℝ
  y : ℝ
  z : ℝ
  q : ℝ
  r : ℝ
  deriving Inhabited

def flip (s : State) : State := ⟨s.y,s.x,s.z,s.q,s.r⟩
def mid (s : State) : ℝ := (s.x+s.y+s.q)/4

def step (s : State) (e : ℝ) : State :=
  ⟨s.x/2, mid s, (s.z-e*s.x)/4, mid s+e*s.z/2,
    ((s.q+s.r)/4+s.x)/4⟩

def update (s : State) (e : ℝ) (a : Bool) : State :=
  if a then flip (step (flip s) e) else step s e

structure Box (s : State) (L : ℝ) : Prop where
  pos : 0 ≤ L
  x : |s.x| ≤ L
  y : |s.y| ≤ L
  pair : |s.x|+|s.y| ≤ 5*L/3
  z : |s.z| ≤ L/2
  q : |s.q| ≤ 4*L/3
  r : |s.r| ≤ 4*L/3

variable {s : State} {L : ℝ}

theorem Box.flip_ok (b : Box s L) : Box (flip s) L :=
  ⟨b.pos,b.y,b.x, by simpa only [flip,add_comm] using b.pair, b.z,b.q,b.r⟩

theorem Box.one (b : Box s L) {e : ℝ} (he : |e| ≤ 1) :
    Box (step s e) (3*L/4) := by
  have hx : |s.x/2| ≤ L/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    exact b.x
  have hy : |mid s| ≤ 3*L/4 := by
    unfold mid
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [abs_add_le s.x s.y, abs_add_le (s.x+s.y) s.q, b.pair, b.q]
  have j (x : ℝ) : |e*x| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) he
  refine ⟨by linarith [b.pos], by simpa [step] using
    (hx.trans (show L/2 ≤ 3*L/4 by linarith [b.pos])),hy,?_,?_,?_,?_⟩
  · simp only [step]
    linarith only [hx,hy]
  · simp only [step,abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [abs_sub s.z (e*s.x), j s.x, b.x,b.z]
  · simp only [step]
    have h := abs_add_le (mid s) (e*s.z/2)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith only [h, hy, j s.z, b.z]
  · simp only [step,abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
    have h := abs_add_le ((s.q+s.r)/4) s.x
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    linarith only [h, abs_add_le s.q s.r,b.q,b.r,b.x,b.pos]

theorem Box.many (b : Box s L) (f : ℕ → State) (e : ℕ → ℝ) (a : ℕ → Bool)
    (he : ∀ i, |e i| ≤ 1) (h : f 0 = s)
    (hs : ∀ i, f (i+1) = update (f i) (e i) (a i)) (n : ℕ) :
    Box (f n) (L*(3/4)^n) := by
  induction n with
  | zero => simpa [h] using b
  | succ n ih =>
    have u := ih.one (he n)
    have v := (ih.flip_ok.one (he n)).flip_ok
    rw [hs, pow_succ, ← mul_assoc, show L*(3/4)^n*(3/4) = 3*(L*(3/4)^n)/4 by ring]
    unfold update
    split
    · exact v
    · exact u


def lower (s : State) (u v : ℝ) := s.x*u^2+2*s.z*u*v+s.y*v^2
def upper (s : State) (u v : ℝ) :=
  (s.q*(u-v)^2+s.r*(u+v)^2)/4

theorem Box.compressed (b : Box s L) (x y c d u v : ℝ)
    (hp : x^2 + y^2 = 1) (hq : c^2 + d^2 = 1) :
    |lower s (x*u) (c*v) + upper s (y*u) (d*v)| ≤ (3*L/2)*(u^2+v^2) := by
  have g (a t : ℝ) : |lower s a t| ≤ (3*L/2)*(a^2+t^2) := by
    have hz : 2 * |a| * |t| ≤ a^2+t^2 := by
      have h := sq_nonneg (|a|-|t|)
      rw [sub_sq, sq_abs, sq_abs] at h
      linarith
    unfold lower
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
    simp only [abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_right b.x (sq_nonneg a),
      mul_le_mul_of_nonneg_right b.y (sq_nonneg t),
      mul_le_mul_of_nonneg_right b.z (mul_nonneg (abs_nonneg a) (abs_nonneg t)),
      mul_le_mul_of_nonneg_left hz b.pos]
  have h (a t : ℝ) : |upper s a t| ≤ (3*L/2)*(a^2+t^2) := by
    unfold upper
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    simp only [abs_mul, abs_pow, sq_abs]
    linarith only [mul_le_mul_of_nonneg_right b.q (sq_nonneg (a-t)),
      mul_le_mul_of_nonneg_right b.r (sq_nonneg (a+t)),
      mul_nonneg b.pos (sq_nonneg a), mul_nonneg b.pos (sq_nonneg t)]
  refine (abs_add_le _ _).trans ((add_le_add (g _ _) (h _ _)).trans ?_)
  exact le_of_eq (by
    linear_combination (3*L/2)*u^2*hp + (3*L/2)*v^2*hq)

def init : State := ⟨1,1,0,2,2⟩

theorem started : Box init (3/2) := by
  constructor <;> norm_num [init]

theorem closed {f : ℕ → State} {e : ℝ} (he : e^2 = 1)
    (h : f 0 = init) (hs : ∀ n, f (n+1) = step (f n) e) (n : ℕ) :
    (f n).x = (1/2)^n ∧ (f n).y = 3*(1/2)^n-2*(1/4)^n ∧
    (f n).z = -e*((1/2)^n-(1/4)^n) ∧ (f n).q = 2*(1/2)^n ∧
    |(f n).r| ≤ 2*(1/2)^n := by
  induction n with
  | zero => norm_num [h,init]
  | succ n ih =>
    obtain ⟨hx,hy,hz,hq,hr⟩ := ih
    simp only [hs, step, mid, hx, hy, hz, hq, pow_succ]
    refine ⟨by ring,by ring,by ring,?_,?_⟩
    · linear_combination (-((1/2)^n-(1/4)^n)/2)*he
    · rw [abs_le] at hr ⊢
      have hu : 0 ≤ ((1:ℝ)/2)^n := by positivity
      constructor <;> linarith

end PairSpectrum

