module

public import TruthMines.Results.BorsukLowDimension.ThreeContactAdaptiveFrames

/-!
# Three unit chords block every frame with a fixed distinguished contact

`ThreeContactAdaptiveFrames.FixedContactStatement` keeps the distinguished contact
`u₀` and lets the second-plane angle `θ` vary. It is false.

Take the convex hull of the three contacts and six further points. In the scaled
coordinates `(a, b, c, e) = (2√3 x₀, 2 x₁, 2√3 x₂, 2 x₃)` all data are rational.
The six points form three unit chords. Put `C = cos θ` and `σ = √3 sin θ`. Six
rays through the origin of the `(C, σ)` plane cut the ellipse `C² + σ²/3 = 1`
into arcs of `60°` in `θ`. On each arc one chord has both ends in one closed
cell, so that cell meets the body in diameter one.

The body is symmetric under `(b, e) ↦ (-b, -e)`. The three chords take turns
over the thirds of the circle. The ends of each chord lie on the side of the
two contacts other than `u₀`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.FixedContactFrameBlocker

open Set
open ThreeContactAdaptiveFrames
open DoubleTriangleSectors (contact)
open TruthMines.Core.Geometry.QuaternionRotation (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

local notation "E" => EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The point with scaled coordinates `(a, b, c, e)`. -/
def pt (a b c e : ℝ) : E := mk4 (a * Real.sqrt 3 / 6) (b / 2) (c * Real.sqrt 3 / 6) (e / 2)

lemma dist_pt_sq (a b c e a' b' c' e' : ℝ) :
    dist (pt a b c e) (pt a' b' c' e') ^ 2 =
      ((a - a') ^ 2 + (c - c') ^ 2 + 3 * (b - b') ^ 2 + 3 * (e - e') ^ 2) / 12 := by
  rw [dist_eq_norm_sub, norm_sq_eq_four]
  simp only [pt, PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3]
  linear_combination ((a - a') ^ 2 + (c - c') ^ 2) / 36 * root_sq

lemma dist_pt_le_one {a b c e a' b' c' e' : ℝ}
    (h : (a - a') ^ 2 + (c - c') ^ 2 + 3 * (b - b') ^ 2 + 3 * (e - e') ^ 2 ≤ 12) :
    dist (pt a b c e) (pt a' b' c' e') ≤ 1 := by
  have h2 := dist_pt_sq a b c e a' b' c' e'
  have h0 := dist_nonneg (x := pt a b c e) (y := pt a' b' c' e')
  nlinarith

lemma norm_pt_sq (a b c e : ℝ) :
    ‖pt a b c e‖ ^ 2 = (a ^ 2 + c ^ 2 + 3 * b ^ 2 + 3 * e ^ 2) / 12 := by
  rw [norm_sq_eq_four]
  simp only [pt, mk4_0, mk4_1, mk4_2, mk4_3]
  linear_combination (a ^ 2 + c ^ 2) / 36 * root_sq

lemma contact_eq (i : Fin 3) :
    contact false i = ![pt 2 0 0 0, pt (-1) 1 0 0, pt (-1) (-1) 0 0] i := by
  fin_cases i <;> ext j <;> fin_cases j <;> (simp [contact, pt]; try ring)

lemma frameCoords_pt (θ a b c e : ℝ) :
    frameCoords 0 θ (pt a b c e) =
      ![a, b, Real.cos θ * c + Real.sqrt 3 * Real.sin θ * e,
        -(Real.sqrt 3 * Real.sin θ / 3) * c + Real.cos θ * e] := by
  ext j
  fin_cases j <;> simp [frameCoords, pt]
  · linear_combination a / 3 * root_sq
  · ring
  · linear_combination Real.cos θ * c / 3 * root_sq
  · ring

/-- The five scores in frame `(0, θ)` as functions of `C = cos θ` and `σ = √3 sin θ`. -/
def sc (C σ a b c e : ℝ) : Fin 5 → ℝ :=
  let y2 := C * c + σ * e
  let y3 := -(σ / 3) * c + C * e
  ![-2 * a + 4 * b + y2, -2 * a - 4 * b + y2, a - 2 * y2 + 4 * y3, a - 2 * y2 - 4 * y3,
    2 * a + 2 * y2 - 3 / 10]

lemma score_pt (θ a b c e : ℝ) :
    score 0 θ (pt a b c e) = sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e := by
  funext j
  fin_cases j <;> simp [score, sc, frameCoords_pt]

lemma mem_cell_pt {θ a b c e : ℝ} {j : Fin 5}
    (h : ∀ j', sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e j' ≤
      sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e j) :
    pt a b c e ∈ cell 0 θ j := by
  intro j'
  rw [score_pt]
  exact h j'

/-! Exact coordinates of the three chords. -/

def outerFirstCoord : ℝ := -2876120853 / 3148353700
def innerFirstCoord : ℝ := -1468607253 / 3148353700
def outerSideCoord : ℝ := 21446144153 / 31483537000
def innerSideCoord : ℝ := 1788706153 / 31483537000
def upperAxisCoord : ℝ := 41659994141 / 31483537000
def Cq : ℝ := -60990885859 / 31483537000
def tiltedUpperCoord : ℝ := 30479701161 / 31483537000
def tiltedLowerCoord : ℝ := -20845738839 / 31483537000

/-- Contacts and the three unit chords `(outerFirstCoord,outerSideCoord,upperAxisCoord,0)–(innerFirstCoord,innerSideCoord,Cq,0)`,
`(innerFirstCoord,-innerSideCoord,tiltedUpperCoord,tiltedUpperCoord)–(outerFirstCoord,-outerSideCoord,tiltedLowerCoord,tiltedLowerCoord)` and `(innerFirstCoord,innerSideCoord,tiltedUpperCoord,-tiltedUpperCoord)–(outerFirstCoord,outerSideCoord,tiltedLowerCoord,-tiltedLowerCoord)`. -/
def vertices : Set E :=
  {pt 2 0 0 0, pt (-1) 1 0 0, pt (-1) (-1) 0 0,
   pt outerFirstCoord outerSideCoord upperAxisCoord 0, pt innerFirstCoord innerSideCoord Cq 0,
   pt innerFirstCoord (-innerSideCoord) tiltedUpperCoord tiltedUpperCoord, pt outerFirstCoord (-outerSideCoord) tiltedLowerCoord tiltedLowerCoord,
   pt innerFirstCoord innerSideCoord tiltedUpperCoord (-tiltedUpperCoord), pt outerFirstCoord outerSideCoord tiltedLowerCoord (-tiltedLowerCoord)}

def body : Set E := convexHull ℝ vertices

lemma vertices_finite : vertices.Finite := by
  unfold vertices
  exact Set.toFinite _

lemma hull_dist {S : Set E} (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    ∀ x ∈ convexHull ℝ S, ∀ y ∈ convexHull ℝ S, dist x y ≤ 1 := by
  have h1 : ∀ x ∈ convexHull ℝ S, ∀ y ∈ S, dist x y ≤ 1 := by
    intro x hx y hy
    have hsub : convexHull ℝ S ⊆ Metric.closedBall y 1 :=
      convexHull_min (fun z hz => Metric.mem_closedBall.2 (h z hz y hy)) (convex_closedBall y 1)
    exact Metric.mem_closedBall.1 (hsub hx)
  intro x hx y hy
  have hsub : convexHull ℝ S ⊆ Metric.closedBall x 1 :=
    convexHull_min (fun z hz => Metric.mem_closedBall.2 (by rw [dist_comm]; exact h1 x hx z hz))
      (convex_closedBall x 1)
  have := Metric.mem_closedBall.1 (hsub hy)
  rwa [dist_comm] at this

lemma vertices_dist : ∀ x ∈ vertices, ∀ y ∈ vertices, dist x y ≤ 1 := by
  intro x hx y hy
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact dist_pt_le_one (by norm_num [outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, upperAxisCoord, Cq, tiltedUpperCoord, tiltedLowerCoord])

lemma vertices_norm : ∀ x ∈ vertices, ‖x‖ ≤ Real.sqrt (1 / 3) := by
  intro x hx
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Real.le_sqrt_of_sq_le (by rw [norm_pt_sq]; norm_num [outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, upperAxisCoord, Cq, tiltedUpperCoord, tiltedLowerCoord])

lemma body_admissible : Admissible body := by
  refine ⟨vertices_finite.isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _, ?_, ?_,
    hull_dist vertices_dist⟩
  · intro x hx
    have hsub : body ⊆ Metric.closedBall 0 (Real.sqrt (1 / 3)) :=
      convexHull_min (fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact vertices_norm z hz)
        (convex_closedBall 0 _)
    have hb := hsub hx
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h13 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg x, Real.sqrt_nonneg (1 / 3)]
  · intro i
    rw [contact_eq]
    apply subset_convexHull
    fin_cases i <;> simp [vertices]

lemma mem_body {a b c e : ℝ} (h : pt a b c e ∈ vertices) : pt a b c e ∈ body :=
  subset_convexHull ℝ _ h

set_option maxHeartbeats 4000000 in
/-- With `u₀` fixed as the distinguished contact, no angle splits this body. -/
theorem counterexample : ¬ FixedContactStatement := by
  intro h
  obtain ⟨θ, d, hd, hsplit⟩ := h body body_admissible
  have hE : Real.cos θ ^ 2 + (Real.sqrt 3 * Real.sin θ) ^ 2 / 3 = 1 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [mul_pow, root_sq]
    linarith
  have key : ∀ (j : Fin 5) (a b c e a' b' c' e' : ℝ),
      pt a b c e ∈ vertices → pt a' b' c' e' ∈ vertices →
      (a - a') ^ 2 + (c - c') ^ 2 + 3 * (b - b') ^ 2 + 3 * (e - e') ^ 2 = 12 →
      (∀ j', sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e j' ≤
        sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e j) →
      (∀ j', sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a' b' c' e' j' ≤
        sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a' b' c' e' j) → False := by
    intro j a b c e a' b' c' e' hp hq hQ h1 h2
    have hle := hsplit j _ (mem_body hp) _ (mem_body hq) (mem_cell_pt h1) (mem_cell_pt h2)
    have hd2 := dist_pt_sq a b c e a' b' c' e'
    have h0 := dist_nonneg (x := pt a b c e) (y := pt a' b' c' e')
    nlinarith
  generalize Real.cos θ = C at hE key
  generalize Real.sqrt 3 * Real.sin θ = σ at hE key
  -- Sector `θ ∈ [0°, 60°]`, `[60°, 120°]`: chord `(innerFirstCoord,-innerSideCoord,tiltedUpperCoord,tiltedUpperCoord)–(outerFirstCoord,-outerSideCoord,tiltedLowerCoord,tiltedLowerCoord)` in cell 1.
  have upperArcs : (0 ≤ σ ∧ 0 ≤ 3 * C - σ) ∨ (0 ≤ σ - 3 * C ∧ 0 ≤ 3 * C + σ) → False := by
    intro hs
    refine key 1 innerFirstCoord (-innerSideCoord) tiltedUpperCoord tiltedUpperCoord outerFirstCoord (-outerSideCoord) tiltedLowerCoord tiltedLowerCoord (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, tiltedUpperCoord, tiltedLowerCoord]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;> simp [sc, outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, tiltedUpperCoord, tiltedLowerCoord] <;>
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [mul_nonneg h1 h2]
  -- Sectors `[120°, 180°]`, `[180°, 240°]`: chord `(outerFirstCoord,outerSideCoord,upperAxisCoord,0)–(innerFirstCoord,innerSideCoord,Cq,0)` in cell 0.
  have middleArcs : (0 ≤ -σ - 3 * C ∧ 0 ≤ σ) ∨ (0 ≤ -σ ∧ 0 ≤ σ - 3 * C) → False := by
    intro hs
    refine key 0 outerFirstCoord outerSideCoord upperAxisCoord 0 innerFirstCoord innerSideCoord Cq 0 (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, upperAxisCoord, Cq]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;> simp [sc, outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, upperAxisCoord, Cq] <;>
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
    | nlinarith [mul_nonneg h1 h2]
    | nlinarith [sq_nonneg (3 * σ - 4 * C), sq_nonneg (3 * σ + 4 * C), hE]
  -- Sectors `[240°, 300°]`, `[300°, 360°]`: chord `(innerFirstCoord,innerSideCoord,tiltedUpperCoord,-tiltedUpperCoord)–(outerFirstCoord,outerSideCoord,tiltedLowerCoord,-tiltedLowerCoord)` in cell 0.
  have lowerArcs : (0 ≤ 3 * C - σ ∧ 0 ≤ -3 * C - σ) ∨ (0 ≤ σ + 3 * C ∧ 0 ≤ -σ) → False := by
    intro hs
    refine key 0 innerFirstCoord innerSideCoord tiltedUpperCoord (-tiltedUpperCoord) outerFirstCoord outerSideCoord tiltedLowerCoord (-tiltedLowerCoord) (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, tiltedUpperCoord, tiltedLowerCoord]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;> simp [sc, outerFirstCoord, innerFirstCoord, outerSideCoord, innerSideCoord, tiltedUpperCoord, tiltedLowerCoord] <;>
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [mul_nonneg h1 h2]
  rcases le_total 0 σ with hs | hs <;> rcases le_total 0 (3 * C - σ) with h1 | h1 <;>
    rcases le_total 0 (3 * C + σ) with h2 | h2
  all_goals
    first
    | exact upperArcs (Or.inl ⟨by linarith, by linarith⟩)
    | exact upperArcs (Or.inr ⟨by linarith, by linarith⟩)
    | exact middleArcs (Or.inl ⟨by linarith, by linarith⟩)
    | exact middleArcs (Or.inr ⟨by linarith, by linarith⟩)
    | exact lowerArcs (Or.inl ⟨by linarith, by linarith⟩)
    | exact lowerArcs (Or.inr ⟨by linarith, by linarith⟩)

end

end TruthMines.BorsukLowDimension.FixedContactFrameBlocker
