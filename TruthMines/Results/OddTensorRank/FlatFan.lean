module

public import TruthMines.Core.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Join

/-!
# Rigidity over a geodesic line

Suppose a point has exactly the Euclidean distances to a full line in a CAT(0) space.
The fan from the point to the line is then an isometrically embedded convex set.
We use this at a tangent configuration, where the full line is available even if
the initial space only contains a bounded segment.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

namespace TruthMines.OddTensorRank

lemma complex_dist_sq (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re)^2 + (z.im - w.im)^2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma complex_real_dist_sq (z : ℂ) (u : ℝ) :
    dist z (u : ℂ) ^ 2 = (z.re - u)^2 + z.im^2 := by simp [complex_dist_sq]

lemma complex_line_dist (u v : ℝ) : dist (u : ℂ) (v : ℂ) = |u - v| := by
  simp [Complex.dist_eq, ← Complex.ofReal_sub]

/-- A point whose squared distances have a Euclidean model over a whole line. -/
structure Fan {X : Type*} [MetricSpace X] (l : ℝ → X) (x : X) (z : ℂ) : Prop where
  line (u v : ℝ) : dist (l u) (l v) = |u - v|
  tip (u : ℝ) : dist x (l u) = dist z (u : ℂ)

namespace Fan

variable {X : Type*} [MetricSpace X] [Space X] {l : ℝ → X} {x : X} {z : ℂ}

private def mix (u : ℝ) (z : ℂ) (t : I) := (1 - (t : ℝ)) • (u : ℂ) + (t : ℝ) • z

private lemma mix_re (u : ℝ) (z : ℂ) (t : I) :
    (mix u z t).re = (1 - (t : ℝ)) * u + (t : ℝ) * z.re := by simp [mix]

private lemma mix_im (u : ℝ) (z : ℂ) (t : I) :
    (mix u z t).im = (t : ℝ) * z.im := by simp [mix]

private lemma mix_sq (u : ℝ) (z w : ℂ) (t : I) :
    dist w (mix u z t) ^ 2 =
      (1 - (t : ℝ)) * dist w (u : ℂ) ^ 2 + (t : ℝ) * dist w z ^ 2 -
      (1 - (t : ℝ)) * t * dist z (u : ℂ) ^ 2 := by
  simp only [complex_dist_sq, Complex.ofReal_re, Complex.ofReal_im, mix_re, mix_im]
  ring

/-- Equality in the CAT inequality at the foot forces equality everywhere on the line. -/
private lemma ray (h : Fan l x z) (u : ℝ) (t : I) :
    Fan l (chord (l u) x t) (mix u z t) := by
  have up (v : ℝ) : dist (chord (l u) x t) (l v) ^ 2 ≤ dist (mix u z t) (v : ℂ) ^ 2 := by
    rw [dist_comm, dist_comm (mix ..), mix_sq]
    have e := cn (l u) x t (l v)
    rwa [dist_comm (l v) x, dist_comm (l u) x, h.tip, h.tip, h.line,
      ← complex_line_dist, dist_comm z] at e
  refine ⟨h.line, fun v => ?_⟩
  let w := 2*u - v
  have mid : l u = chord (l v) (l w) halfTime := by
    apply eq_chord
    · simp only [h.line, halfTime, w]
      rw [show v - (2*u-v) = -2 * (u-v) by ring, abs_mul]
      norm_num
      linarith
    · simp only [h.line, halfTime, w]
      rw [show v - (2*u-v) = -2 * (u-v) by ring, show u - (2*u-v) = -(u-v) by ring,
        abs_neg, abs_mul]
      norm_num
      linarith
  have e := cn (l v) (l w) halfTime (chord (l u) x t)
  rw [← mid, dist_chord_left, dist_comm (l u) x, h.tip, h.line, sq_abs] at e
  have ev := up v
  have ew := up w
  apply le_antisymm (le_of_sq_le_sq ev dist_nonneg)
  apply le_of_sq_le_sq _ dist_nonneg
  simp only [halfTime, mul_pow, complex_real_dist_sq, mix_re, mix_im, w] at e ew ⊢
  linear_combination 2 * e + ew

/-- For distinct heights, extend the Euclidean chord through the line.
For equal heights use the CAT(0) Cauchy–Schwarz inequality against a horizontal chord. -/
private lemma lower {y : X} {w : ℂ} (h : Fan l x z) (g : Fan l y w)
    (s t : I) (b : ℝ) (hz : z.im = (s : ℝ) * b) (hw : w.im = (t : ℝ) * b) :
    dist z w ≤ dist x y := by
  by_cases e : (s : ℝ) = t
  · have c := abs_cross_le x y (l 0) (l 1)
    rw [h.line, show |(0 : ℝ) - 1| = 1 by norm_num, mul_one] at c
    have eq : cross x y (l 0) (l 1) = w.re - z.re := by
      simp only [cross, h.tip, g.tip, complex_real_dist_sq]
      ring
    rw [eq, abs_sub_comm] at c
    apply le_of_sq_le_sq _ dist_nonneg
    simpa [complex_dist_sq, hz, hw, e] using
      (show (z.re - w.re)^2 ≤ dist x y ^ 2 by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) c 2)
  · let d := (s : ℝ) - t
    have hd : d ≠ 0 := sub_ne_zero.mpr e
    let u := ((s : ℝ) * w.re - t * z.re) / d
    have hu : d * u = (s : ℝ) * w.re - t * z.re := mul_div_cancel₀ _ hd
    have eq₁ : |d| * dist x (l u) = (s : ℝ) * dist z w := by
      have := s.2.1
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [h.tip, mul_pow, mul_pow, sq_abs, complex_real_dist_sq, complex_dist_sq, hz, hw]
      have h₁ : d * (z.re - u) = (s : ℝ) * (z.re - w.re) := by
        rw [mul_sub, hu]
        unfold d
        ring
      rw [mul_add, ← mul_pow, h₁]
      unfold d
      ring
    have eq₂ : |d| * dist y (l u) = (t : ℝ) * dist z w := by
      have := t.2.1
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [g.tip, mul_pow, mul_pow, sq_abs, complex_real_dist_sq, complex_dist_sq, hz, hw]
      have h₂ : d * (w.re - u) = (t : ℝ) * (z.re - w.re) := by
        rw [mul_sub, hu]
        unfold d
        ring
      rw [mul_add, ← mul_pow, h₂]
      unfold d
      ring
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hd)
    have htri := mul_le_mul_of_nonneg_left (abs_dist_sub_le x y (l u)) (abs_nonneg d)
    rw [← abs_of_nonneg (abs_nonneg d), ← abs_mul, mul_sub, eq₁, eq₂,
      ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg, abs_abs] at htri
    exact htri

private lemma isometric (h : Fan l x z) (u v : ℝ) (s t : I) :
    dist (chord (l u) x s) (chord (l v) x t) = dist (mix u z s) (mix v z t) := by
  have g := h.ray u s
  have k := h.ray v t
  refine le_antisymm ?_ (g.lower k s t z.im (mix_im ..) (mix_im ..))
  apply le_of_sq_le_sq _ dist_nonneg
  rw [mix_sq]
  have e := cn (l v) x t (chord (l u) x s)
  rw [g.tip, dist_chord_right, dist_comm (l u) x, dist_comm (l v) x, h.tip, h.tip] at e
  have a : dist (mix u z s) z ^ 2 = ((1 - (s : ℝ)) * dist z (u : ℂ)) ^ 2 := by
    rw [dist_comm, mix_sq, dist_self]
    ring
  rwa [a]

/-- A flat patch including the line and the tip, with the original placement. -/
theorem patch (h : Fan l x z) :
    ∃ (C : Set ℂ) (_ : Convex ℝ C) (f : C → X) (_ : Isometry f),
      (∃ h : z ∈ C, f ⟨z, h⟩ = x) ∧ (∀ u : ℝ, ∃ h : (u : ℂ) ∈ C, f ⟨u, h⟩ = l u) := by
  let L : Set ℂ := Set.range ((↑) : ℝ → ℂ)
  have hc : Convex ℝ L := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b _ _ _
    exact ⟨a * u + b * v, by simp [Complex.real_smul]⟩
  let C := convexJoin ℝ L {z}
  have rep (y : C) : ∃ (u : ℝ) (t : I), (y : ℂ) = mix u z t := by
    obtain ⟨_, ⟨u, rfl⟩, p, hp, a, b, ha, hb, he, ey⟩ := mem_convexJoin.mp y.prop
    rw [Set.mem_singleton_iff.mp hp] at ey
    exact ⟨u, ⟨b, hb, by linarith⟩, by
      change (y : ℂ) = (1 - b) • (u : ℂ) + b • z
      rw [show 1 - b = a by linarith]
      exact ey.symm⟩
  choose u t hu using rep
  let f (y : C) := chord (l (u y)) x (t y)
  have hf (y : C) (v : ℝ) (s : I) (hy : (y : ℂ) = mix v z s) :
      f y = chord (l v) x s := by
    apply dist_eq_zero.mp
    rw [show f y = _ from rfl, h.isometric, ← hu, ← hy, dist_self]
  refine ⟨C, hc.convexJoin (convex_singleton _), f, Isometry.of_dist_eq (fun y w => ?_),
    ⟨subset_convexJoin_right (Set.range_nonempty _) (Set.mem_singleton _), ?_⟩, fun v =>
      ⟨subset_convexJoin_left (Set.singleton_nonempty _) (Set.mem_range_self v), ?_⟩⟩
  · rw [Subtype.dist_eq]
    exact (h.isometric ..).trans (congrArg₂ dist (hu y).symm (hu w).symm)
  · exact (hf _ 0 1 (by simp [mix])).trans (chord_one ..)
  · exact (hf _ v 0 (by simp [mix])).trans (chord_zero ..)

end Fan

end TruthMines.OddTensorRank
