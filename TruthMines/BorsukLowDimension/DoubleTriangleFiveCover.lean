import TruthMines.BorsukLowDimension.DoubleTriangleSectors
import TruthMines.BorsukLowDimension.DoubleTriangleCoverCertificate

/-!
# Five smaller-diameter parts at the centred double-triangle endpoint

Let two centred unit equilateral triangles lie in orthogonal planes in ℝ⁴.
Inside the enclosing ball of squared radius 1/3, intersect the six balls
of squared radius 385/384 about their vertices. Five affine cells cover this
whole intersection with diameter at most 999/1000. This proves the cyclic
diagonal-width target and covers the other sign choices simultaneously.

In the scaled coordinates (a,b,c,d) below, the side scores are
`-2a ± 4b + c` and `a - 2c ± 4d`. The fifth score is `2a + 2c - 3/10`.
Choose any maximizer. A reflection and an exchange of the two planes reduce
the diameter calculation to two closed cells, including their ties.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.DoubleTriangleFiveCover

open DoubleTriangleSectors (contact)
open DoubleTriangleCoverCertificate
open SimplePolytopeCert (R4 HalfspaceZ affine_argmax_cover)
open TruthMines.QuaternionRotation (mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

private abbrev E := EuclideanSpace ℝ (Fin 4)

/-- The radius and contact-ball constraints, with the nine cyclic diagonal halfspaces. -/
def cyclicHull : Set E := {x | ‖x‖ ^ 2 ≤ 1 / 3 ∧
  (∀ b i, dist x (contact b i) ≤ 1) ∧ ∀ i j : Fin 3,
    let n := contact false i - contact true j
    (if i = j + 1 then -inner ℝ x n else inner ℝ x n) ≤ ‖n‖ / 2}

/-- A uniform strict bound includes all boundary points of the five parts. -/
def Statement : Prop := ∃ (colour : E → Fin 5) (d : ℝ), d < 1 ∧
  ∀ x ∈ cyclicHull, ∀ y ∈ cyclicHull, colour x = colour y → dist x y ≤ d

/-- The certificate uses only the enclosing ball and six slightly enlarged contact balls. -/
def enlargedHull : Set E := {x | ‖x‖ ^ 2 ≤ 1 / 3 ∧
  ∀ b i, dist x (contact b i) ^ 2 ≤ 385 / 384}

private noncomputable def coords (x : E) : R4 :=
  ![2 * Real.sqrt 3 * x 0, 2 * x 1, 2 * Real.sqrt 3 * x 2, 2 * x 3]

private lemma scaled_dist (x y : E) :
    ballValue (coords x) (coords y) = 12 * dist x y ^ 2 := by
  rw [dist_eq_norm_sub, norm_sq_eq_four]
  simp [ballValue, coords, PiLp.sub_apply]
  ring_nf
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private noncomputable def centre : Fin 7 → E := ![0,
  contact false 0, contact false 1, contact false 2,
  contact true 0, contact true 1, contact true 2]

private lemma centre_coords (m : Fin 7) : coords (centre m) = (site m).normalR := by
  fin_cases m <;> ext j <;> fin_cases j <;>
    norm_num [coords, centre, site, contact, HalfspaceZ.normalR, Matrix.cons_val_succ] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma in_balls {x : E} (hx : x ∈ enlargedHull) : InBalls (coords x) := by
  obtain ⟨h0, hc⟩ := hx
  intro m
  rw [← centre_coords, scaled_dist]
  fin_cases m
  · norm_num [centre, site]
    linarith only [h0]
  all_goals
    simp [centre, site]
    first
    | linarith only [hc false 0]
    | linarith only [hc false 1]
    | linarith only [hc false 2]
    | linarith only [hc true 0]
    | linarith only [hc true 1]
    | linarith only [hc true 2]

/-- One fixed affine partition works on the entire enlarged hull. -/
theorem five_cover : ∃ colour : E → Fin 5,
    ∀ x ∈ enlargedHull, ∀ y ∈ enlargedHull, colour x = colour y →
      dist x y ≤ 999 / 1000 := by
  classical
  let colour (x : E) := (affine_argmax_cover (by decide : 0 < 5) score (coords x)).choose
  have hs (x : E) (i : Fin 5) : score i (coords x) ≤ score (colour x) (coords x) :=
    (affine_argmax_cover (by decide : 0 < 5) score (coords x)).choose_spec i
  refine ⟨colour, ?_⟩
  intro x hx y hy heq
  have h := cell_bound (in_balls hx) (in_balls hy) (hs x) (heq ▸ hs y)
  rw [scaled_dist] at h
  nlinarith only [h, dist_nonneg (x := x) (y := y)]

/-- A diameter-one body may supply approximate contacts in any rigid coordinate frame.
A single universal colouring in that frame works for all such bodies. -/
theorem near_contact_five_cover (frame : E ≃ᵢ E) :
    ∃ colour : E → Fin 5, ∀ K : Set E,
      (∀ x ∈ K, ‖frame x‖ ^ 2 ≤ 1 / 3) →
      (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) →
      (∀ b i, ∃ p ∈ K, dist (frame p) (contact b i) ≤ 1 / 1000) →
      ∀ x ∈ K, ∀ y ∈ K, colour x = colour y → dist x y ≤ 999 / 1000 := by
  obtain ⟨colour, hc⟩ := five_cover
  refine ⟨colour ∘ frame, ?_⟩
  intro K hr hd hw
  have mem {x : E} (hx : x ∈ K) : frame x ∈ enlargedHull := by
    refine ⟨hr x hx, ?_⟩
    intro b i
    obtain ⟨p, hp, hnear⟩ := hw b i
    have hdist := dist_triangle (frame x) (frame p) (contact b i)
    rw [frame.dist_eq] at hdist
    have hle : dist (frame x) (contact b i) ≤ 1001/1000 := by linarith only [hd x hx p hp, hnear, hdist]
    calc
      dist (frame x) (contact b i) ^ 2 ≤ (1001 / 1000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hle 2
      _ ≤ 385 / 384 := by norm_num
  intro x hx y hy heq
  simpa only [frame.dist_eq] using hc (frame x) (mem hx) (frame y) (mem hy) heq

theorem cyclic_five_cover : Statement := by
  obtain ⟨colour, hc⟩ := five_cover
  have sub : cyclicHull ⊆ enlargedHull := by
    rintro x ⟨hr, hb, _⟩
    refine ⟨hr, fun b i => ?_⟩
    have hd := hb b i
    nlinarith only [hd, dist_nonneg (x := x) (y := contact b i),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1 + dist x (contact b i) by positivity)]
  exact ⟨colour, 999/1000, by norm_num, fun x hx y hy => hc x (sub hx) y (sub hy)⟩

end TruthMines.BorsukLowDimension.DoubleTriangleFiveCover
