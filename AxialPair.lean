module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Paired axial aliases and the conditional quadratic form

The two axial Wilson frequencies are x,y with x+y=4.
The observation row is (y,x)/4. To control its orthogonal row
it suffices to bound the paired covariance at frequency 2.
-/

@[expose] public section
namespace AxialPair
open scoped RealInnerProductSpace
open Finset
noncomputable section

/-- Pairing in the transverse link directions. -/
def SqPair (x y a b c : ℝ) : Prop := x^2*a+y^2*b ≤ (x^2+y^2)*c

/-- Pairing in the longitudinal direction, before dividing by frequency. -/
def LinPair (x y a b c : ℝ) : Prop := 2*(x*a+y*b) ≤ (x^2+y^2)*c

theorem SqPair.add {x y a b c d e f : ℝ} (h : SqPair x y a b c)
    (k : SqPair x y d e f) : SqPair x y (a+d) (b+e) (c+f) := by
  unfold SqPair at *
  linarith

theorem SqPair.scale {x y a b c t : ℝ} (h : SqPair x y a b c) (ht : 0 ≤ t) :
    SqPair x y (t*a) (t*b) (t*c) := by
  unfold SqPair at *
  linarith [mul_le_mul_of_nonneg_left h ht]

theorem SqPair.sum {ι : Type*} (I : Finset ι) {x y : ℝ} (a b c : ι → ℝ)
    (h : ∀ i ∈ I, SqPair x y (a i) (b i) (c i)) :
    SqPair x y (∑ i ∈ I, a i) (∑ i ∈ I, b i) (∑ i ∈ I, c i) := by
  unfold SqPair at *
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum h

theorem SqPair.mono {x y a b c d e : ℝ} (h : SqPair x y a b c) (hd : d ≤ a)
    (he : e ≤ b) : SqPair x y d e c := by
  unfold SqPair at *
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hd (sq_nonneg x))
    (mul_le_mul_of_nonneg_left he (sq_nonneg y))) h

theorem LinPair.div {x y a b c : ℝ} (h : LinPair x y a b c)
    (hx : 0 < x) (hy : 0 < y) : SqPair x y (a/x) (b/y) (c/2) := by
  unfold LinPair at h
  unfold SqPair
  rw [show x^2*(a/x) = x*a by field_simp, show y^2*(b/y) = y*b by field_simp]
  linarith

theorem affine {x y a b : ℝ} (h : x+y=4) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SqPair x y (a-b*x) (a-b*y) (a-b*2) ∧ LinPair x y (a-b*x) (a-b*y) (a-b*2) := by
  obtain rfl : y=4-x := by linarith
  unfold SqPair LinPair
  constructor
  · linarith [mul_nonneg hb (sq_nonneg (x-2))]
  · linarith [mul_nonneg ha (sq_nonneg (x-2))]

def frac (a b r x : ℝ) := (a-b*x)/(r+x)

theorem fraction {x y a b r : ℝ} (h : x+y=4) (hx : 0 < x) (hy : 0 < y)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (ha : 2*b ≤ a) :
    SqPair x y (frac a b r x) (frac a b r y) (frac a b r 2) ∧
    LinPair x y (frac a b r x) (frac a b r y) (frac a b r 2) := by
  have ha₀ : 0 ≤ a := by linarith
  have he : 0 ≤ a-2*b := sub_nonneg.mpr ha
  have hrx : 0 < r+x := by positivity
  have hry : 0 < r+y := by positivity
  have hr2 : 0 < r+2 := by positivity
  unfold SqPair LinPair
  constructor
  · rw [← sub_nonneg, show (x^2+y^2)*frac a b r 2 -
        (x^2*frac a b r x+y^2*frac a b r y) =
        2*(x-2)^2*(a+b*r)*(4*r+x*y)/((r+2)*(r+x)*(r+y)) by
          unfold frac
          field_simp
          rw [show y=4-x by linarith]
          ring]
    positivity
  · rw [← sub_nonneg, show (x^2+y^2)*frac a b r 2 -
        2*(x*frac a b r x+y*frac a b r y) =
        2*(x-2)^2*((a-2*b)*(4*r+x*y)+a*r*(r+2))/((r+2)*(r+x)*(r+y)) by
          unfold frac
          field_simp
          rw [show y=4-x by linarith]
          ring]
    positivity

def slope (r : ℝ) := 1-r^2/(r+2)^2

theorem slope_unit {r : ℝ} (hr : 0 ≤ r) : 0 ≤ slope r ∧ slope r ≤ 1 := by
  unfold slope
  have hp : 0 < (r+2)^2 := by positivity
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    nlinarith
  · exact sub_le_self _ (by positivity)

theorem support_line {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    4/(r+2)+slope r*(x-2) ≤ x^2/(r+x) := by
  rw [← sub_nonneg, show x^2/(r+x)-(4/(r+2)+slope r*(x-2)) =
    r^2*(x-2)^2 / ((r+x)*(r+2)^2) by
      unfold slope
      field_simp
      ring]
  positivity

def refined (r x : ℝ) := (1-x/8-x^2/(r+x)/16)/(r+x)

theorem refined_pair {r x y : ℝ} (hr : 0 ≤ r) (h : x+y=4) (hx : 0 < x) (hy : 0 < y) :
    SqPair x y (refined r x) (refined r y) ((3/4-1/(4*(r+2)))/(r+2)) := by
  let a := 1 - (4/(r+2) - slope r * 2)/16
  let b := 1/8 + slope r/16
  obtain ⟨hl, _⟩ := slope_unit hr
  have hb : 0 ≤ b := by unfold b; positivity
  have hd : 4/(r+2) ≤ 2 := by
    rw [div_le_iff₀ (show 0 < r+2 by positivity)]
    linarith
  have ha : 2*b ≤ a := by unfold a b; linarith
  have hc : frac a b r 2 = (3/4-1/(4*(r+2)))/(r+2) := by
    unfold frac a b
    field_simp
    ring
  have he {s : ℝ} (hs : 0 < s) : refined r s ≤ frac a b r s := by
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ r+s)
    unfold a b
    linarith [support_line hr hs]
  rw [← hc]
  exact (fraction h hx hy hr hb ha).1.mono (he hx) (he hy)


/-- A diagonal bound plus one longitudinal square in fixed real coordinates. -/
theorem central {ι : Type*} (I : Finset ι) (z w d : ι → ℝ) {a v : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i ∈ I, d i < v)
    (h : a * (∑ i ∈ I, (w i)^2/(v-d i)) ≤ 1) :
    (∑ i ∈ I, d i * (z i)^2) + a * (∑ i ∈ I, w i * z i)^2 ≤
    v * (∑ i ∈ I, (z i)^2) := by
  let t := ∑ i ∈ I, w i * z i
  have point (i) (hi : i ∈ I) :
      2 * (a*t) * (w i * z i) ≤ (v-d i) * (z i)^2 +
        (a*t)^2 * ((w i)^2 / (v-d i)) := by
    have he := sub_pos.mpr (hd i hi)
    rw [← sub_nonneg, show (v-d i) * (z i)^2 + (a*t)^2 * ((w i)^2 / (v-d i)) -
        2 * (a*t) * (w i * z i) = ((v-d i)*z i - a*t*w i)^2 / (v-d i) by
          field_simp
          ring]
    positivity
  have b := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum, sub_mul, sum_sub_distrib] at b
  have b' : (a*t)^2 * (∑ i ∈ I, (w i)^2/(v-d i)) ≤ a*t^2 := by
    calc
      _ = (a*t^2) * (a * (∑ i ∈ I, (w i)^2/(v-d i))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h
  unfold t at *
  linarith only [b,b']

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rotate (x y : ℝ) (u v : E) :
    ‖x • u - y • v‖^2 + ‖y • u + x • v‖^2 =
      (x^2+y^2)*(‖u‖^2+‖v‖^2) := by
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The pin contribution in the hypothesis uses the row divided by four. -/
theorem conditional_gap {x y g k r s : ℝ} (h : x+y=4) (hg : 0 < g) (hk : 2*g ≤ k)
    (u v : E) (A B C : E → ℝ)
    (hu : ∀ (a : ℝ) z, 2*a*⟪u,z⟫ ≤ r+a^2*A z)
    (hv : ∀ (a : ℝ) z, 2*a*⟪v,z⟫ ≤ s+a^2*B z)
    (hp : ∀ z, SqPair x y (A z) (B z) (C z))
    (hc : ∀ z, g*C z ≤ ‖z‖^2) :
    g*(‖u‖^2+‖v‖^2) ≤ r+s + (k/16)*‖y • u + x • v‖^2 := by
  let D := x^2+y^2
  have hD : 8 ≤ D := by
    unfold D
    nlinarith [sq_nonneg (x-y), congrArg (fun t : ℝ => t^2) h]
  have hd : 0 < D := by linarith
  let z := x • u - y • v
  have eq : x*⟪u,z⟫ - y*⟪v,z⟫ = ‖z‖^2 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_sub_left]
    exact real_inner_self_eq_norm_sq z
  have hw : 2*(g/D)*‖z‖^2 ≤ r+s + (g/D)^2*(x^2*A z+y^2*B z) := by
    rw [← eq]
    linarith only [hu (g/D*x) z, hv (-(g/D)*y) z]
  have hh : g*(x^2*A z+y^2*B z) ≤ D*‖z‖^2 := by
    have e : x^2*A z+y^2*B z ≤ D*C z := hp z
    calc
      _ ≤ g*(D*C z) := mul_le_mul_of_nonneg_left e hg.le
      _ = D*(g*C z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc z) hd.le
  have ho : (g/D)^2*(x^2*A z+y^2*B z) ≤ (g/D)*‖z‖^2 := by
    calc
      _ = (g/D^2)*(g*(x^2*A z+y^2*B z)) := by ring
      _ ≤ (g/D^2)*(D*‖z‖^2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp
  have hpin : g/D ≤ k/16 := by
    rw [div_le_div_iff₀ hd (by norm_num : (0:ℝ)<16)]
    nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ k by linarith)]
  calc
    _ = (g/D)*(‖z‖^2+‖y • u + x • v‖^2) := by
      unfold z
      rw [rotate]
      change _ = g/D * (D*_)
      field_simp
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (by linarith only [hw, ho])
        (mul_le_mul_of_nonneg_right hpin (sq_nonneg _))

end Hilbert
end
end AxialPair

