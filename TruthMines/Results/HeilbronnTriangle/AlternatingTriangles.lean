module

public import TruthMines.Results.HeilbronnTriangle.PlanarHullTriangulation
public import Mathlib.Analysis.MeanInequalities

/-!
# A product bound for two alternating triangles

In the exceptional radial order of the seven-point disk problem, the six lines
through the interior point have three cyclic classes of minors. Their absolute
values, divided by the lower area bound, are denoted by d (consecutive lines),
e (one line skipped), f (opposite lines). Six Plücker relations imply a sharp
product inequality for the areas of the two alternating triangles.

See also Ogranovich, arXiv:2005.00185, on geometric means of cyclic minors.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HeilbronnTriangle

private theorem cube_mono : StrictMono (fun x : ℝ => x ^ 3) :=
  Odd.strictMono_pow (show Odd 3 from ⟨1, rfl⟩)

private theorem amgm_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a*b*c) ≤ (a+b+c)^3 := by
  let t : ℝ := ((3 : ℕ) : ℝ)⁻¹
  have h := Real.geom_mean_le_arith_mean3_weighted
    (show 0 ≤ t by unfold t; norm_num) (show 0 ≤ t by unfold t; norm_num)
    (show 0 ≤ t by unfold t; norm_num) ha hb hc (by unfold t; norm_num)
  have he : a^t * b^t * c^t ≤ (a+b+c)/3 := by
    refine h.trans_eq ?_
    unfold t
    norm_num
    ring
  have hpow : (a^t * b^t * c^t)^3 ≤ ((a+b+c)/3)^3 := cube_mono.monotone he
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow ha (by decide : 3 ≠ 0),
    Real.rpow_inv_natCast_pow hb (by decide : 3 ≠ 0),
    Real.rpow_inv_natCast_pow hc (by decide : 3 ≠ 0)] at hpow
  linarith

private theorem add_one_prod {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : t^3 = a*b*c) : (1+t)^3 ≤ (1+a)*(1+b)*(1+c) := by
  have h₁ : 3*t ≤ a+b+c := by
    apply cube_mono.le_iff_le.mp
    rw [mul_pow, ht]
    norm_num
    linarith [amgm_cube ha hb hc]
  have h₂ : 3*t^2 ≤ a*b+b*c+c*a := by
    apply cube_mono.le_iff_le.mp
    calc
      _ = 27 * (t^3)^2 := by ring
      _ = 27 * (a*b*(b*c)*(c*a)) := by rw [ht]; ring
      _ ≤ _ := amgm_cube (by positivity) (by positivity) (by positivity)
  linarith

private theorem cyclic_product
    {a b c d e f u v w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hab : 1 + u ≤ a*b) (hcd : 1 + w ≤ c*d) (hef : 1 + v ≤ e*f)
    (huv : 1 + b*e ≤ u*v) (hvw : 1 + c*f ≤ v*w) (hwu : 1 + a*d ≤ w*u) :
    27 ≤ (a+c+e)*(b+d+f) := by
  let x := (a*c*e*(b*d*f)) ^ (((3 : ℕ) : ℝ)⁻¹)
  let y := (u*v*w) ^ (((3 : ℕ) : ℝ)⁻¹)
  have hx : x^3 = a*c*e*(b*d*f) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hy : y^3 = u*v*w := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hy₀ : 0 ≤ y := Real.rpow_nonneg (by positivity) _
  have hxy : 1+y ≤ x := by
    apply cube_mono.le_iff_le.mp
    calc
      _ ≤ (1+u)*(1+v)*(1+w) := add_one_prod hu.le hv.le hw.le hy
      _ ≤ a*b*(e*f)*(c*d) := mul_le_mul
        (mul_le_mul hab hef (by positivity) (by positivity)) hcd (by positivity) (by positivity)
      _ = _ := by rw [hx]; ring
  have hyx : 1+x ≤ y^2 := by
    apply cube_mono.le_iff_le.mp
    calc
      _ ≤ (1+b*e)*(1+c*f)*(1+a*d) :=
        add_one_prod (by positivity) (by positivity) (by positivity) (by rw [hx]; ring)
      _ ≤ u*v*(v*w)*(w*u) := mul_le_mul
        (mul_le_mul huv hvw (by positivity) (by positivity)) hwu (by positivity) (by positivity)
      _ = (y^3)^2 := by rw [hy]; ring
      _ = _ := by ring
  have hy₂ : 2 ≤ y := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+y by positivity)]
  have hx₃ : 3 ≤ x := by linarith
  apply cube_mono.le_iff_le.mp
  calc
    _ = 27 * 27 * 3^3 := by norm_num
    _ ≤ 27 * 27 * x^3 := by
      exact mul_le_mul_of_nonneg_left (cube_mono.monotone hx₃) (by norm_num)
    _ = (27*(a*c*e))*(27*(b*d*f)) := by rw [hx]; ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (amgm_cube ha.le hc.le he.le) (amgm_cube hb.le hd.le hf.le)
        (by positivity) (by positivity)

/-- If the six points have radial order 0,1,4,5,8,9 in the twelve positions
formed by their rays and opposite rays about p, and each incident triangle
has area at least m, the two alternating triangles have product at least
27 m². No disk or convexity hypothesis is needed. -/
theorem alternating_triangle_product (p a b c d e f : Plane) {m : ℝ} (hm : 0 < m)
    (hab : m ≤ signedArea p a b) (heb : m ≤ signedArea p e b)
    (hef : m ≤ signedArea p e f) (hcf : m ≤ signedArea p c f)
    (hcd : m ≤ signedArea p c d) (had : m ≤ signedArea p a d)
    (hea : m ≤ signedArea p e a) (hfb : m ≤ signedArea p f b)
    (hce : m ≤ signedArea p c e) (hdf : m ≤ signedArea p d f)
    (hac : m ≤ signedArea p a c) (hbd : m ≤ signedArea p b d)
    (hfa : m ≤ signedArea p f a) (hbc : m ≤ signedArea p b c)
    (hde : m ≤ signedArea p d e) :
    27 * m^2 ≤ signedArea a c e * signedArea b d f := by
  let t (i j : Plane) := signedArea p i j / m
  have pos {i j : Plane} (h : m ≤ signedArea p i j) : 0 < t i j :=
    div_pos (hm.trans_le h) hm
  have prod {i j k l : Plane} (h : m ≤ signedArea p i j) (g : m ≤ signedArea p k l) :
      1 ≤ t i j * t k l := by
    have low {x y : Plane} (u : m ≤ signedArea p x y) : 1 ≤ t x y := (one_le_div hm).mpr u
    exact one_le_mul_of_one_le_of_one_le (low h) (low g)
  have pl (i j k l : Plane) :
      t i k * t j l = t i j * t k l + t i l * t j k := by
    unfold t
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div]
    exact congrArg (· / (m*m)) (by linarith only [grassmann_plucker_five p i j k l])
  have flip (i j : Plane) : t i j = -t j i := by
    unfold t
    rw [signedArea_swap_right p i j, neg_div]
  have h := cyclic_product (pos hea) (pos hfb) (pos hce) (pos hdf) (pos hac) (pos hbd)
    (pos hfa) (pos hbc) (pos hde)
    (by rw [pl e f a b]
        linarith only [prod hef hab, mul_le_mul_of_nonneg_right
          (show 1 ≤ t e b from (one_le_div hm).mpr heb) (pos hfa).le])
    (by rw [pl c d e f]
        linarith only [prod hcd hef, mul_le_mul_of_nonneg_right
          (show 1 ≤ t c f from (one_le_div hm).mpr hcf) (pos hde).le])
    (by rw [pl a b c d]
        linarith only [prod hab hcd, mul_le_mul_of_nonneg_right
          (show 1 ≤ t a d from (one_le_div hm).mpr had) (pos hbc).le])
    (by rw [pl f b a c, flip f c, flip b a]
        linarith only [prod hcf hab])
    (by rw [pl b d c e, flip b e, flip d c]
        linarith only [prod heb hcd])
    (by rw [pl d f e a, flip d a, flip f e]
        linarith only [prod had hef])
  have tri (i j k : Plane) : t k i + t j k + t i j = signedArea i j k / m := by
    unfold t
    rw [← add_div, ← add_div, signedArea_four_point i j k p, add_comm (signedArea p k i)]
  rw [tri a c e, tri b d f, div_mul_div_comm, ← sq, le_div_iff₀ (by positivity)] at h
  exact h

end TruthMines.Results.HeilbronnTriangle
