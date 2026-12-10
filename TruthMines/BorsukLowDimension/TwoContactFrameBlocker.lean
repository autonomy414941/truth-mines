import TruthMines.BorsukLowDimension.ThreeContactAdaptiveFrames

/-!
# Three unit chords on the `u₂`-bisector block every pair of distinguished contacts

`ThreeContactAdaptiveFrames.TwoContactStatement k₁ k₂` restricts the distinguished
contact choice in `ThreeContactAdaptiveFrames.Statement` to `{k₁, k₂}` while
allowing the second-plane angle `θ` to vary freely. Earlier structured chord-library
SAT searches missed the first-plane bisector hyperplane `a = b` (`2√3 x₀ = 2 x₁`,
the ray through the third contact `u₂ = (-1, -1, 0, 0)` at `240°`) and conjectured
that two contacts already suffice. That two-contact conjecture is false for every
pair `(k₁, k₂) : Fin 3 × Fin 3`.

Geometric mechanism (`bisector_mem_cell_one_iff`): for any point `pt a a c e` on the
`u₂`-bisector `a = b`, frame `(0, θ)` has scaled coordinates `(a, a, y₂, y₃)` whereas
frame `(1, θ)` has scaled coordinates `(a, -a, y₂, y₃)`. Flipping the second scaled
coordinate swaps `score 0` and `score 1` and fixes `score 2, score 3, score 4`, so
`pt a a c e ∈ cell 0 θ 1 ↔ pt a a c e ∈ cell 1 θ 0` identically for every `θ`.

Consequently, placing three exact-rational unit chords on `a = b < 0` inside `H₃(1/3)`
with second-plane directions spaced by `120°` produces a nine-vertex rational polytope
`body` that blocks every angle `θ ∈ ℝ` simultaneously for `k = 0` (in `cell 0 θ 1`)
and for `k = 1` (in `cell 1 θ 0`). First-plane `C₃` rotation (`rotFirstPlane`) and
symmetry then refute `TwoContactStatement k₁ k₂` for all nine pairs `(k₁, k₂)`,
establishing that all three distinguished contacts are strictly necessary in
`ThreeContactAdaptiveFrames.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.TwoContactFrameBlocker

open Set
open ThreeContactAdaptiveFrames
open DoubleTriangleSectors (contact)
open TruthMines.RadoBallCovering (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

private abbrev E := EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The point with scaled coordinates `(a, b, c, e) = (2√3 x₀, 2 x₁, 2√3 x₂, 2 x₃)`. -/
def pt (a b c e : ℝ) : E :=
  mk4 (a * Real.sqrt 3 / 6) (b / 2) (c * Real.sqrt 3 / 6) (e / 2)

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

lemma frameCoords_zero_pt (θ a b c e : ℝ) :
    frameCoords 0 θ (pt a b c e) =
      ![a, b, Real.cos θ * c + Real.sqrt 3 * Real.sin θ * e,
        -(Real.sqrt 3 * Real.sin θ / 3) * c + Real.cos θ * e] := by
  ext j
  fin_cases j <;> simp [frameCoords, pt]
  · linear_combination a / 3 * root_sq
  · ring
  · linear_combination Real.cos θ * c / 3 * root_sq
  · ring

/-- On the `u₂`-bisector hyperplane `a = b`, frame `(1, θ)` negates the second scaled
coordinate relative to frame `(0, θ)` and leaves the other three scaled coordinates unchanged. -/
lemma frameCoords_one_bisector (θ a c e : ℝ) :
    frameCoords 1 θ (pt a a c e) =
      ![a, -a, Real.cos θ * c + Real.sqrt 3 * Real.sin θ * e,
        -(Real.sqrt 3 * Real.sin θ / 3) * c + Real.cos θ * e] := by
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  ext j
  fin_cases j <;> simp [frameCoords, pt, hcos1, hsin1]
  · ring_nf; rw [root_sq]; ring
  · ring_nf; rw [root_sq]; ring
  · linear_combination Real.cos θ * c / 3 * root_sq
  · ring

/-- The five scores in frame `(0, θ)` as functions of `C = cos θ` and `σ = √3 sin θ`. -/
def sc (C σ a b c e : ℝ) : Fin 5 → ℝ :=
  let y2 := C * c + σ * e
  let y3 := -(σ / 3) * c + C * e
  ![-2 * a + 4 * b + y2, -2 * a - 4 * b + y2, a - 2 * y2 + 4 * y3, a - 2 * y2 - 4 * y3,
    2 * a + 2 * y2 - 3 / 10]

lemma score_zero_pt (θ a b c e : ℝ) :
    score 0 θ (pt a b c e) = sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e := by
  funext j
  fin_cases j <;> simp [score, sc, frameCoords_zero_pt]

lemma mem_cell_zero_pt {θ a b c e : ℝ} {j : Fin 5}
    (h : ∀ j', sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e j' ≤
      sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a b c e j) :
    pt a b c e ∈ cell 0 θ j := by
  intro j'
  rw [score_zero_pt]
  exact h j'

/-- Exact bisector duality: every point `pt a a c e` on `a = b` lies in `cell 1 θ 0`
if and only if it lies in `cell 0 θ 1`. -/
theorem bisector_mem_cell_one_iff (θ a c e : ℝ) :
    pt a a c e ∈ cell 1 θ 0 ↔ pt a a c e ∈ cell 0 θ 1 := by
  let p : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]
  have hperm : ∀ j : Fin 5,
      score 1 θ (pt a a c e) j = score 0 θ (pt a a c e) (p j) := by
    intro j
    fin_cases j <;> (simp [p, score, frameCoords_one_bisector, frameCoords_zero_pt]; try ring)
  have hp0 : p 0 = 1 := rfl
  constructor
  · intro h j'
    have hinv : p (p j') = j' := by fin_cases j' <;> rfl
    have h0 := h (p j')
    rwa [hperm, hperm 0, hinv, hp0] at h0
  · intro h j'
    rw [hperm j', hperm 0, hp0]
    exact h (p j')

/-! ## Exact rational coordinates of the three `u₂`-bisector unit chords -/

def outerBisectorCoord : ℝ := -411407 / 559000
def innerBisectorCoord : ℝ := -117407 / 559000
def axisNearCos : ℝ := 2180959 / 1118000
def axisNearSin : ℝ := -1 / 1118
def axisFarCos : ℝ := -1509041 / 1118000
def axisFarSin : ℝ := 1 / 1118
def tiltedNearCos : ℝ := -2183959 / 2236000
def tiltedNearSin : ℝ := 2179959 / 2236000
def tiltedFarCos : ℝ := 1512041 / 2236000
def tiltedFarSin : ℝ := -1508041 / 2236000

/-- Contacts and three unit chords on `a = b`:
`(innerBisectorCoord, innerBisectorCoord, axisNearCos, axisNearSin)–(outerBisectorCoord, outerBisectorCoord, axisFarCos, axisFarSin)` blocking `θ ∈ [-60°, 60°]`,
`(innerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin)–(outerBisectorCoord, outerBisectorCoord, tiltedFarCos, tiltedFarSin)` blocking `θ ∈ [60°, 180°]`, and
`(innerBisectorCoord, innerBisectorCoord, tiltedNearCos, -tiltedNearSin)–(outerBisectorCoord, outerBisectorCoord, tiltedFarCos, -tiltedFarSin)` blocking `θ ∈ [180°, 300°]`. -/
def vertices : Set E :=
  {pt 2 0 0 0, pt (-1) 1 0 0, pt (-1) (-1) 0 0,
   pt innerBisectorCoord innerBisectorCoord axisNearCos axisNearSin, pt outerBisectorCoord outerBisectorCoord axisFarCos axisFarSin,
   pt innerBisectorCoord innerBisectorCoord tiltedNearCos tiltedNearSin, pt outerBisectorCoord outerBisectorCoord tiltedFarCos tiltedFarSin,
   pt innerBisectorCoord innerBisectorCoord tiltedNearCos (-tiltedNearSin), pt outerBisectorCoord outerBisectorCoord tiltedFarCos (-tiltedFarSin)}

def body : Set E := convexHull ℝ vertices

lemma vertices_finite : vertices.Finite := by
  unfold vertices
  exact Set.toFinite _

private lemma hull_dist {S : Set E} (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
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
    exact dist_pt_le_one (by norm_num [outerBisectorCoord, innerBisectorCoord, axisNearCos, axisNearSin, axisFarCos, axisFarSin, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin])

lemma vertices_norm : ∀ x ∈ vertices, ‖x‖ ≤ Real.sqrt (1 / 3) := by
  intro x hx
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Real.le_sqrt_of_sq_le
      (by rw [norm_pt_sq]; norm_num [outerBisectorCoord, innerBisectorCoord, axisNearCos, axisNearSin, axisFarCos, axisFarSin, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin])

theorem body_admissible : Admissible body := by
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

/-! ## Rational five-vertex outer polygon on each `60°` arc of `C² + σ²/3 = 1` -/

private lemma arc_tangent_poly {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq : u ^ 2 + u * v + v ^ 2 = 1) :
    1 ≤ u + v ∧ 2 * u + v ≤ 2 ∧ u + 2 * v ≤ 2 ∧
      13 * u + 11 * v ≤ 14 ∧ 11 * u + 13 * v ≤ 14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (u + v) ^ 2 = 1 + u * v := by linear_combination hq
    nlinarith [mul_nonneg hu hv]
  · have h2 : (2 * u + v) ^ 2 + 3 * v ^ 2 = 4 := by linear_combination 4 * hq
    nlinarith [sq_nonneg v]
  · have h3 : (u + 2 * v) ^ 2 + 3 * u ^ 2 = 4 := by linear_combination 4 * hq
    nlinarith [sq_nonneg u]
  · have h4 : (13 * u + 11 * v) ^ 2 + 3 * (3 * u - 5 * v) ^ 2 = 196 := by
      linear_combination 196 * hq
    nlinarith [sq_nonneg (3 * u - 5 * v)]
  · have h5 : (11 * u + 13 * v) ^ 2 + 3 * (5 * u - 3 * v) ^ 2 = 196 := by
      linear_combination 196 * hq
    nlinarith [sq_nonneg (5 * u - 3 * v)]

set_option maxHeartbeats 1600000 in
/-- At every second-plane angle `θ ∈ ℝ`, `body` has a unit chord on `a = b` lying inside
`cell 0 θ 1` and simultaneously inside `cell 1 θ 0`. -/
theorem exists_bisector_chord_in_zero_and_one (θ : ℝ) :
    ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
      p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
  have hE : Real.cos θ ^ 2 + (Real.sqrt 3 * Real.sin θ) ^ 2 / 3 = 1 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [mul_pow, root_sq]
    linarith
  have mk_witness : ∀ (a c e a' c' e' : ℝ),
      pt a a c e ∈ vertices → pt a' a' c' e' ∈ vertices →
      (a - a') ^ 2 + (c - c') ^ 2 + 3 * (a - a') ^ 2 + 3 * (e - e') ^ 2 = 12 →
      (∀ j', sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a a c e j' ≤
        sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a a c e 1) →
      (∀ j', sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a' a' c' e' j' ≤
        sc (Real.cos θ) (Real.sqrt 3 * Real.sin θ) a' a' c' e' 1) →
      ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
        p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
    intro a c e a' c' e' hp hq hQ h1 h2
    have hpc0 : pt a a c e ∈ cell 0 θ 1 := mem_cell_zero_pt h1
    have hqc0 : pt a' a' c' e' ∈ cell 0 θ 1 := mem_cell_zero_pt h2
    have hd2 := dist_pt_sq a a c e a' a' c' e'
    have hdist : dist (pt a a c e) (pt a' a' c' e') = 1 := by
      have h0 := dist_nonneg (x := pt a a c e) (y := pt a' a' c' e')
      nlinarith
    exact ⟨pt a a c e, mem_body hp, pt a' a' c' e', mem_body hq, hpc0, hqc0,
      (bisector_mem_cell_one_iff θ a c e).mpr hpc0,
      (bisector_mem_cell_one_iff θ a' c' e').mpr hqc0, hdist⟩
  set C : ℝ := Real.cos θ
  set σ : ℝ := Real.sqrt 3 * Real.sin θ
  -- Subsector 0 (`θ ∈ [0°, 60°]`): `(C, σ) = u (1, 0) + v (1/2, 3/2)`
  have arcZeroSixty : 0 ≤ σ → 0 ≤ 3 * C - σ →
      ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
        p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
    intro h1 h2
    let u : ℝ := C - σ / 3
    let v : ℝ := 2 * σ / 3
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hq : u ^ 2 + u * v + v ^ 2 = 1 := by dsimp [u, v]; linear_combination hE
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := arc_tangent_poly hu hv hq
    have hC : C = u + v / 2 := by dsimp [u, v]; ring
    have hσ : σ = 3 * v / 2 := by dsimp [u, v]; ring
    refine mk_witness innerBisectorCoord axisNearCos axisNearSin outerBisectorCoord axisFarCos axisFarSin (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerBisectorCoord, innerBisectorCoord, axisNearCos, axisNearSin, axisFarCos, axisFarSin]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;>
      simp [sc, hC, hσ, outerBisectorCoord, innerBisectorCoord, axisNearCos, axisNearSin, axisFarCos, axisFarSin] <;>
      linarith
  -- Subsector 1 (`θ ∈ [60°, 120°]`): `(C, σ) = u (1/2, 3/2) + v (-1/2, 3/2)`
  have arcSixtyOneTwenty : 0 ≤ σ - 3 * C → 0 ≤ 3 * C + σ →
      ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
        p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
    intro h1 h2
    let u : ℝ := C + σ / 3
    let v : ℝ := σ / 3 - C
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hq : u ^ 2 + u * v + v ^ 2 = 1 := by dsimp [u, v]; linear_combination hE
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := arc_tangent_poly hu hv hq
    have hC : C = (u - v) / 2 := by dsimp [u, v]; ring
    have hσ : σ = 3 * (u + v) / 2 := by dsimp [u, v]; ring
    refine mk_witness innerBisectorCoord tiltedNearCos tiltedNearSin outerBisectorCoord tiltedFarCos tiltedFarSin (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;>
      simp [sc, hC, hσ, outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin] <;>
      linarith
  -- Subsector 2 (`θ ∈ [120°, 180°]`): `(C, σ) = u (-1/2, 3/2) + v (-1, 0)`
  have arcOneTwentyPi : 0 ≤ -3 * C - σ → 0 ≤ σ →
      ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
        p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
    intro h1 h2
    let u : ℝ := 2 * σ / 3
    let v : ℝ := -C - σ / 3
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hq : u ^ 2 + u * v + v ^ 2 = 1 := by dsimp [u, v]; linear_combination hE
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := arc_tangent_poly hu hv hq
    have hC : C = -u / 2 - v := by dsimp [u, v]; ring
    have hσ : σ = 3 * u / 2 := by dsimp [u, v]; ring
    refine mk_witness innerBisectorCoord tiltedNearCos tiltedNearSin outerBisectorCoord tiltedFarCos tiltedFarSin (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;>
      simp [sc, hC, hσ, outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin] <;>
      linarith
  -- Subsector 3 (`θ ∈ [180°, 240°]`): `(C, σ) = u (-1, 0) + v (-1/2, -3/2)`
  have arcPiTwoForty : 0 ≤ -σ → 0 ≤ σ - 3 * C →
      ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
        p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
    intro h1 h2
    let u : ℝ := -C + σ / 3
    let v : ℝ := -2 * σ / 3
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hq : u ^ 2 + u * v + v ^ 2 = 1 := by dsimp [u, v]; linear_combination hE
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := arc_tangent_poly hu hv hq
    have hC : C = -u - v / 2 := by dsimp [u, v]; ring
    have hσ : σ = -3 * v / 2 := by dsimp [u, v]; ring
    refine mk_witness innerBisectorCoord tiltedNearCos (-tiltedNearSin) outerBisectorCoord tiltedFarCos (-tiltedFarSin) (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;>
      simp [sc, hC, hσ, outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin] <;>
      linarith
  -- Subsector 4 (`θ ∈ [240°, 300°]`): `(C, σ) = u (-1/2, -3/2) + v (1/2, -3/2)`
  have arcTwoFortyThreeHundred : 0 ≤ 3 * C - σ → 0 ≤ -3 * C - σ →
      ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
        p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
    intro h1 h2
    let u : ℝ := -C - σ / 3
    let v : ℝ := C - σ / 3
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hq : u ^ 2 + u * v + v ^ 2 = 1 := by dsimp [u, v]; linear_combination hE
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := arc_tangent_poly hu hv hq
    have hC : C = (v - u) / 2 := by dsimp [u, v]; ring
    have hσ : σ = -3 * (u + v) / 2 := by dsimp [u, v]; ring
    refine mk_witness innerBisectorCoord tiltedNearCos (-tiltedNearSin) outerBisectorCoord tiltedFarCos (-tiltedFarSin) (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;>
      simp [sc, hC, hσ, outerBisectorCoord, innerBisectorCoord, tiltedNearCos, tiltedNearSin, tiltedFarCos, tiltedFarSin] <;>
      linarith
  -- Subsector 5 (`θ ∈ [300°, 360°]`): `(C, σ) = u (1/2, -3/2) + v (1, 0)`
  have arcThreeHundredTwoPi : 0 ≤ 3 * C + σ → 0 ≤ -σ →
      ∃ p ∈ body, ∃ q ∈ body, p ∈ cell 0 θ 1 ∧ q ∈ cell 0 θ 1 ∧
        p ∈ cell 1 θ 0 ∧ q ∈ cell 1 θ 0 ∧ dist p q = 1 := by
    intro h1 h2
    let u : ℝ := -2 * σ / 3
    let v : ℝ := C + σ / 3
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hq : u ^ 2 + u * v + v ^ 2 = 1 := by dsimp [u, v]; linear_combination hE
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := arc_tangent_poly hu hv hq
    have hC : C = u / 2 + v := by dsimp [u, v]; ring
    have hσ : σ = -3 * u / 2 := by dsimp [u, v]; ring
    refine mk_witness innerBisectorCoord axisNearCos axisNearSin outerBisectorCoord axisFarCos axisFarSin (by simp [vertices]) (by simp [vertices])
      (by norm_num [outerBisectorCoord, innerBisectorCoord, axisNearCos, axisNearSin, axisFarCos, axisFarSin]) ?_ ?_ <;>
    intro j' <;> fin_cases j' <;>
      simp [sc, hC, hσ, outerBisectorCoord, innerBisectorCoord, axisNearCos, axisNearSin, axisFarCos, axisFarSin] <;>
      linarith
  rcases le_total 0 σ with hs | hs <;> rcases le_total 0 (3 * C - σ) with h1 | h1 <;>
    rcases le_total 0 (3 * C + σ) with h2 | h2
  all_goals
    first
    | exact arcZeroSixty (by linarith) (by linarith)
    | exact arcSixtyOneTwenty (by linarith) (by linarith)
    | exact arcOneTwentyPi (by linarith) (by linarith)
    | exact arcPiTwoForty (by linarith) (by linarith)
    | exact arcTwoFortyThreeHundred (by linarith) (by linarith)
    | exact arcThreeHundredTwoPi (by linarith) (by linarith)

/-- At every angle `θ`, neither frame `(0, θ)` nor frame `(1, θ)` splits `body`. -/
theorem body_blocks_zero_and_one (θ : ℝ) :
    ¬ FrameSplits body 0 θ ∧ ¬ FrameSplits body 1 θ := by
  obtain ⟨p, hp, q, hq, hp0, hq0, hp1, hq1, hdist⟩ := exists_bisector_chord_in_zero_and_one θ
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, hsplit⟩
    have hle := hsplit 1 p hp q hq hp0 hq0
    linarith
  · rintro ⟨d, hd, hsplit⟩
    have hle := hsplit 0 p hp q hq hp1 hq1
    linarith

/-- Contacts `u₀` and `u₁` together cannot split `body` at any second-plane angle `θ`. -/
theorem counterexample_zero_one : ¬ TwoContactStatement 0 1 := by
  intro h
  obtain ⟨θ, h0 | h1⟩ := h body body_admissible
  · exact (body_blocks_zero_and_one θ).1 h0
  · exact (body_blocks_zero_and_one θ).2 h1

theorem counterexample_zero_zero : ¬ TwoContactStatement 0 0 := by
  intro h
  obtain ⟨θ, h0 | h0⟩ := h body body_admissible <;>
    exact (body_blocks_zero_and_one θ).1 h0

/-- No pair of distinguished contacts suffices: for every `k₁, k₂ : Fin 3`, there is an
admissible nine-vertex polytope in `H₃(1/3)` blocked at every angle `θ` for both `k₁` and `k₂`. -/
theorem counterexample (k₁ k₂ : Fin 3) : ¬ TwoContactStatement k₁ k₂ := by
  fin_cases k₁ <;> fin_cases k₂
  · exact counterexample_zero_zero
  · exact counterexample_zero_one
  · intro h
    have h' : TwoContactStatement (2 + 1) (0 + 1) :=
      (two_contact_add_right 2 0 1).mpr ((two_contact_comm 0 2).mp h)
    exact counterexample_zero_one h'
  · exact fun h => counterexample_zero_one ((two_contact_comm 1 0).mp h)
  · intro h
    have h' : TwoContactStatement (0 + 1) (0 + 1) := h
    exact counterexample_zero_zero ((two_contact_add_right 0 0 1).mp h')
  · intro h
    have h' : TwoContactStatement (0 + 1) (1 + 1) := h
    exact counterexample_zero_one ((two_contact_add_right 0 1 1).mp h')
  · intro h
    have h' : TwoContactStatement (2 + 1) (0 + 1) := (two_contact_add_right 2 0 1).mpr h
    exact counterexample_zero_one h'
  · intro h
    have h' : TwoContactStatement (0 + 1) (1 + 1) := (two_contact_comm 2 1).mp h
    exact counterexample_zero_one ((two_contact_add_right 0 1 1).mp h')
  · intro h
    have h' : TwoContactStatement (0 + 2) (0 + 2) := h
    exact counterexample_zero_zero ((two_contact_add_right 0 0 2).mp h')

end

end TruthMines.BorsukLowDimension.TwoContactFrameBlocker
