/-
Adapted from Green24/SharpLow.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.Defs

/-!
# The small-price comparison

For masses `x ≤ y` and a price `h ≤ x`, scale both trit vectors to mass
`x*y` and subtract the uniform vector. The deviation from the value at
uniform trits is a quadratic form `Q`. We bound it by completing three squares,
first as it stands, then after removing the symmetric part of its cross term.
The latter bound retains the correlation that also enters `gap`.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples

noncomputable section

namespace LowPrice

private def center (a : Tri) (x p : ℝ) : Tri := fun i => p * (a i - x/3)

private lemma center_tot {a : Tri} {x : ℝ} (ha : tot a = x) (p : ℝ) :
    tot (center a x p) = 0 := by
  unfold tot at ha
  simp only [tot, center]
  linear_combination p * ha

private lemma center_pair {a b : Tri} {x y : ℝ} (ha : tot a = x) (hb : tot b = y) :
    3 * pair (center a x y) (center b y x) = x*y*(3*pair a b - x*y) := by
  unfold tot at ha hb
  simp only [pair, center]
  linear_combination -(x*y*y) * ha - (x*x*y) * hb

private lemma center_cyc {a b : Tri} {x y : ℝ} (ha : tot a = x) (hb : tot b = y) (p q : ℝ) :
    cyc (center a x p) (center b y q) = p*q*(cyc a b - x*y/3) := by
  unfold tot at ha hb
  simp only [cyc, center]
  linear_combination -(p*q*y/3) * ha - (p*q*x/3) * hb

private lemma rotations {A : Tri} (hA : tot A = 0) (B : Tri) :
    pair A B + cyc A B + cyc B A = 0 := by
  calc
    _ = tot A * tot B := by unfold pair cyc tot; ring
    _ = 0 := by rw [hA, zero_mul]

private lemma center_sq {a : Tri} {x : ℝ} (ha : tot a = x) (p : ℝ) :
    pair (center a x p) (center a x p) = -2 * (p*p*(cyc a a - x*x/3)) := by
  have h := rotations (center_tot ha p) (center a x p)
  rw [center_cyc ha ha] at h
  linear_combination h

private lemma center_sq_le {a : Tri} {x : ℝ} (ha : 0 ≤ a) (ht : tot a = x) (y : ℝ) :
    3 * pair (center a x y) (center a x y) ≤ 2*(x*y)^2 := by
  have hc : 0 ≤ cyc a a := add_nonneg
    (add_nonneg (mul_nonneg (ha 0) (ha 1)) (mul_nonneg (ha 1) (ha 2)))
    (mul_nonneg (ha 2) (ha 0))
  rw [center_sq ht]
  linear_combination 6*y^2 * hc

private def Q (A B : Tri) (U V r s : ℝ) : ℝ :=
  -U * pair A A - V * pair B B + 2*r*cyc A B + 2*s*cyc B A

private lemma cyc_add (a b c : Tri) : cyc (a+b) c = cyc a c + cyc b c := by
  simp only [cyc, Pi.add_apply]
  ring

set_option maxHeartbeats 600000 in
/-- Subtract the uniform term and clear the positive factor `2*x*y`. -/
private lemma centered_price {a b : Tri} {x y : ℝ} (ha : tot a = x) (hb : tot b = y)
    (h : ℝ) :
    2*(x*y)*(3*(x+y-h)*(y*(x-h)*cyc (a+b) a + x*(y-h)*cyc (a+b) b)) =
      2*(x*y)^2*(x+y)*(x+y-3*h/2)^2 - (x*y)^2*(x+y)*h^2/2 +
        3*(x+y-h)*Q (center a x y) (center b y x) (x*(x-h)) (y*(y-h))
          (x*(y-h)) (y*(x-h)) := by
  rw [cyc_add, cyc_add, Q, center_sq ha, center_sq hb, center_cyc ha hb, center_cyc hb ha]
  ring

set_option maxHeartbeats 600000 in
/-- Completing the square in `V*B` against two rotations of `A`. -/
private lemma complete {A : Tri} (hA : tot A = 0) (B : Tri) (U V r s : ℝ) :
    V * Q A B U V r s ≤ ((r-s)^2 + r*s - U*V) * pair A A := by
  unfold tot at hA
  unfold Q pair cyc
  linear_combination
    sq_nonneg (V * B 0 - r * A 2 - s * A 1) +
    sq_nonneg (V * B 1 - r * A 0 - s * A 2) +
    sq_nonneg (V * B 2 - r * A 1 - s * A 0) +
    (r*s*(A 0 + A 1 + A 2)) * hA

/-- Remove the symmetric part of the cross term when the correlation is positive. -/
private lemma skew {A : Tri} (hA : tot A = 0) (B : Tri) (U V r s : ℝ) :
    Q A B U V r s + (r+s) * pair A B = Q A B U V ((r-s)/2) ((s-r)/2) := by
  unfold Q
  linear_combination (r+s) * rotations hA B

/-- Both choices of cross coefficients use the same scaling of the square bound. -/
private lemma scaled {A B : Tri} {p U V r s k d t : ℝ} (hA : tot A = 0)
    (hAA : 3 * pair A A ≤ 2*p^2) (hk : 0 ≤ k) (hd : 0 ≤ d) (hV : 0 < V)
    (hkd : k*d ≤ V) (ht : 0 ≤ t) (hc : (r-s)^2 + r*s - U*V ≤ t*d^2) :
    3*k*Q A B U V r s ≤ 2*t*d*p^2 := by
  have hnn : 0 ≤ pair A A := by simp only [pair, ← sq]; positivity
  have hq := (complete hA B U V r s).trans (mul_le_mul_of_nonneg_right hc hnn)
  refine le_of_mul_le_mul_left ?_ hV
  calc
    _ = 3*k*(V * Q A B U V r s) := by ring
    _ ≤ 3*k*(t*d^2 * pair A A) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = t*d*(k*d)*(3 * pair A A) := by ring
    _ ≤ t*d*V*(2*p^2) := mul_le_mul (mul_le_mul_of_nonneg_left hkd (mul_nonneg ht hd))
      hAA (by positivity) (by positivity)
    _ = _ := by ring

/-- It suffices to test `h = 0` and `h = x` for either scalar bound. -/
private lemma endpoints {h x c z : ℝ} (hh : 0 ≤ h) (hhx : h ≤ x) (hz : 0 ≤ z)
    (hx : x^2*c ≤ z) : h^2*c ≤ z := by
  rcases le_total c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc).trans hz
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hhx 2) hc).trans hx

set_option maxHeartbeats 1000000 in
/-- Here `P = 3 a·b - xy` and `G` is twice the available nonnegative gap. -/
private lemma compensate {A B : Tri} {x y h P G : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hh : 0 ≤ h) (hhx : h ≤ x) (hhy : h < y) (hA : tot A = 0)
    (hAA : 3 * pair A A ≤ 2*(x*y)^2) (hP : 3 * pair A B = x*y*P)
    (hG : 0 ≤ G) (hgap : (x+y)*x - 5*x^2/2 - P ≤ G) :
    3*(x+y-h)*Q A B (x*(x-h)) (y*(y-h)) (x*(y-h)) (y*(x-h)) ≤
      (x*y)^2*(x+y)*(249*h^2/500 + G) := by
  let U := x*(x-h)
  let V := y*(y-h)
  let r := x*(y-h)
  let s := y*(x-h)
  let k := x+y-h
  let d := y-x
  have hy := hx.trans_le hxy
  have hk : 0 ≤ k := by unfold k; linarith only [hhx, hy]
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have hU : 0 ≤ U := mul_nonneg hx.le (sub_nonneg.mpr hhx)
  have hV : 0 < V := mul_pos hy (sub_pos.mpr hhy)
  have hkd : k*d ≤ V := by
    rw [← sub_nonneg, show V-k*d = U by unfold V k d U; ring]
    exact hU
  have hrs : r-s = h*d := by unfold r s d; ring
  change 3*k*Q A B U V r s ≤ _
  rcases le_total P 0 with hp | hp
  · -- No correlation charge is needed: use the original quadratic form.
    have hq : 3*k*Q A B U V r s ≤ 2*h^2*d*(x*y)^2 := by
      refine scaled hA hAA hk hd hV hkd (sq_nonneg h) ?_
      rw [hrs, show r*s = U*V by unfold r s U V; ring]
      exact le_of_eq (by ring)
    have hc : h^2*(2*d - 249*(x+y)/500) ≤ (x+y)*G := by
      refine endpoints hh hhx (by positivity) ?_
      unfold d
      rcases le_total (2*x) (4*(y-x)) with h | h
      · have hs : x*(x+y) ≤ 500*(y-x)^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*x+3*y by positivity),
            sq_nonneg (y-x), sq_nonneg x]
        linear_combination (x+y) * hgap + (x+y) * hp + x*hs/500
      · have hn : 2*(y-x) - 249*(x+y)/500 ≤ 0 := by linarith only [h, hx]
        exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn).trans (by positivity)
    linear_combination hq + (x*y)^2 * hc
  · -- Keep the symmetric cross term, and complete only the skew part.
    have hq : 3*k*Q A B U V ((r-s)/2) ((s-r)/2) ≤ 2*(3*h^2/4)*d*(x*y)^2 := by
      refine scaled hA hAA hk hd hV hkd (by positivity) ?_
      rw [show s-r = -(r-s) by ring, hrs]
      linear_combination mul_nonneg hU hV.le
    have hm : x*y*d ≤ k*(r+s) := by
      have hprod := mul_nonneg (sub_nonneg.mpr hhx)
        (show 0 ≤ k*(x+y) + x*d by positivity)
      unfold k r s d
      unfold k d at hprod
      linear_combination hprod
    have hc : h^2*(501*(x+y)/500-3*x) ≤ (x+y)*G + d*P := by
      refine endpoints hh hhx (by positivity) ?_
      have hs : 0 ≤ (x+y-11*x/4)^2 + 7*x^2/16 - x*(x+y)/500 := by
        nlinarith only [sq_nonneg (x+y-2751*x/1000), sq_nonneg x]
      have hd' : 0 ≤ y-x := hd
      unfold d
      linear_combination (y-x) * hgap + x * hs + 2*x * hG
    have hc' : 2*(3*h^2/4)*d - d*P ≤ (x+y)*(249*h^2/500 + G) := by
      unfold d at hc ⊢
      linear_combination hc
    linear_combination hq + (x*y*P) * hm + (x*y)^2 * hc' +
      3*k * skew hA B U V r s - (k*(r+s)) * hP

end LowPrice

open LowPrice in
/-- The common price does not exceed the minority mass. -/
theorem low : Low := by
  intro a b x y M h ha _ hax hby hM hx hxy hh hhx
  subst M
  have hy := hx.trans_le hxy
  have hg : 0 ≤ max 0 (gap a b x y) := le_max_left _ _
  rcases eq_or_lt_of_le (hhx.trans hxy) with he | hhy
  · have he' : x-h = 0 := by linarith only [he, hhx, hxy]
    rw [he', sub_eq_zero.mpr he.symm]
    simp only [mul_zero, zero_mul, add_zero]
    have hyx : y = x := by linarith only [he, hhx, hxy]
    exact mul_nonneg (by positivity)
      (add_nonneg (by rw [he, hyx]; nlinarith only [sq_nonneg x]) hg)
  have hgap : (x+y)*x - 5*x^2/2 - (3*pair a b - x*y) ≤ 2*max 0 (gap a b x y) := by
    calc
      _ = 2*gap a b x y := by unfold gap; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hq := compensate hx hxy hh hhx hhy (center_tot hax y) (center_sq_le ha hax y)
    (center_pair hax hby) (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hg) hgap
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*(x*y) by positivity)
  rw [centered_price hax hby]
  linear_combination hq

end

end TruthMines.Results.AffineTriples
