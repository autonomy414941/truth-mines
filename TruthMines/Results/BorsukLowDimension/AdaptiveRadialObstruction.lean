module

public import TruthMines.Core.Geometry.QuaternionRotation

/-!
# A diametral pair outside every radial half-diameter ball

The first four contact points occur in two reflected pairs. In the middle two
coordinates their midpoints and the fifth contact form a triangle around zero.
The two interior tips differ only in the last coordinate. Each of their
projections on a contact line is short enough that its perpendicular distance
to that line exceeds one half.

In units of `1/100`, the contacts are `(±50,-19,√939,0)`,
`(0,-19,-50,±√939)` and `(0,√3800,0,0)`. The tips are `(25,0,0,±50)`.
Their squared norms in diameter-one units are `19/50` and `5/16`,
respectively.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.AdaptiveRadialObstruction

open TruthMines.Core.Geometry.QuaternionRotation (mk4 norm_sq_eq_four)

local notation "E" => EuclideanSpace ℝ (Fin 4)

noncomputable section

/-- Four radial balls and a smaller-diameter remainder, with access to the
whole compact set when choosing centres. The origin is a circumcentre and
`r` denotes the squared circumradius in diameter-one units. -/
def radialCoverAt (r : ℝ) : Prop :=
  ∀ K : Set E, IsCompact K →
    (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) → (∃ x ∈ K, ∃ y ∈ K, dist x y = 1) →
    (∀ x ∈ K, ‖x‖ ^ 2 ≤ r) → (∀ c : E, ∃ p ∈ K, r ≤ dist p c ^ 2) →
    ∃ centers : Fin 4 → E,
      (∀ i, ∃ p ∈ K, ‖p‖ ^ 2 = r ∧ ∃ t : ℝ, centers i = t • p) ∧
      ∃ d : ℝ, d < 1 ∧ ∀ x ∈ K, ∀ y ∈ K,
        (∀ i, 1 / 2 < dist x (centers i)) →
        (∀ i, 1 / 2 < dist y (centers i)) → dist x y ≤ d

/-- Body-dependent radial omission throughout the five-contact middle band.
The formulation allows repeated contact lines and arbitrary real radial scales. -/
def Statement : Prop :=
  ∀ r : ℝ, 3 / 8 ≤ r → r < 3937 / 10000 → radialCoverAt r

private def point (a b c d : ℝ) : E := mk4 (a / 100) (b / 100) (c / 100) (d / 100)

private def w : ℝ := Real.sqrt 939
private def h : ℝ := Real.sqrt 3800

private def contacts : Fin 5 → E := ![
  point 50 (-19) w 0, point (-50) (-19) w 0,
  point 0 (-19) (-50) w, point 0 (-19) (-50) (-w), point 0 h 0 0]

private def tips : Fin 2 → E := ![point 25 0 0 50, point 25 0 0 (-50)]

private def body : Set E := Set.range contacts ∪ Set.range tips

private lemma w_sq : w ^ 2 = 939 := Real.sq_sqrt (by norm_num)
private lemma h_sq : h ^ 2 = 3800 := Real.sq_sqrt (by norm_num)

private lemma w_bounds : 0 < w ∧ w < 307 / 10 := by
  have hw : 0 < w := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hw, by nlinarith only [hw, w_sq]⟩

private lemma h_bounds : 0 < h ∧ h < 62 := by
  have hh : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hh, by nlinarith only [hh, h_sq]⟩

private def dot (x y : E) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private lemma norm_sq (x : E) : ‖x‖ ^ 2 = dot x x := by
  rw [norm_sq_eq_four]; simp [dot, pow_two]

private lemma dist_sq (x y : E) : dist x y ^ 2 = dot x x - 2 * dot x y + dot y y := by
  rw [dist_eq_norm_sub, norm_sq_eq_four]
  simp only [PiLp.sub_apply, dot]
  ring

private lemma contact_sq (i : Fin 5) : dot (contacts i) (contacts i) = 19 / 50 := by
  fin_cases i <;> norm_num [dot, contacts, point, Matrix.cons_val_succ] <;>
    nlinarith only [w_sq, h_sq]

private lemma tip_sq (i : Fin 2) : dot (tips i) (tips i) = 5 / 16 := by
  fin_cases i <;> norm_num [dot, tips, point, Matrix.cons_val_succ]

private lemma contact_separation (i j : Fin 5) : -(3 / 25 : ℝ) ≤ dot (contacts i) (contacts j) := by
  fin_cases i <;> fin_cases j <;> norm_num [dot, contacts, point, Matrix.cons_val_succ] <;>
    nlinarith only [w_sq, h_sq, w_bounds.1, w_bounds.2, h_bounds.2]

private lemma tip_projection (i : Fin 2) (j : Fin 5) :
    -(307 / 2000 : ℝ) ≤ dot (tips i) (contacts j) ∧
      dot (tips i) (contacts j) ≤ 307 / 2000 := by
  fin_cases i <;> fin_cases j <;> norm_num [dot, tips, contacts, point, Matrix.cons_val_succ] <;>
    constructor <;> linarith only [w_bounds.1, w_bounds.2]

private lemma tip_distance : dist (tips 0) (tips 1) = 1 := by
  have heq : dist (tips 0) (tips 1) ^ 2 = 1 := by
    rw [dist_sq, tip_sq, tip_sq]
    norm_num [tips, point, dot, Matrix.cons_val_succ]
  nlinarith only [heq, dist_nonneg (x := tips 0) (y := tips 1)]

private lemma body_diameter : ∀ x ∈ body, ∀ y ∈ body, dist x y ≤ 1 := by
  have hc (i j : Fin 5) : dist (contacts i) (contacts j) ≤ 1 := by
    have he := dist_sq (contacts i) (contacts j)
    rw [contact_sq, contact_sq] at he
    nlinarith only [he, contact_separation i j, dist_nonneg (x := contacts i) (y := contacts j)]
  have ht (i : Fin 2) (j : Fin 5) : dist (tips i) (contacts j) ≤ 1 := by
    have he := dist_sq (tips i) (contacts j)
    rw [tip_sq, contact_sq] at he
    nlinarith only [he, (tip_projection i j).1, dist_nonneg (x := tips i) (y := contacts j)]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact hc i j
  · rw [dist_comm]; exact ht j i
  · exact ht i j
  · fin_cases i <;> fin_cases j <;> simp [dist_comm, tip_distance]

/-- Positive weights on both pairs and the apex balance the five contacts. -/
private lemma supports (c : E) : ∃ i, 19 / 50 + ‖c‖ ^ 2 ≤ dist (contacts i) c ^ 2 := by
  by_contra! hn
  have hp (i : Fin 5) : 0 < dot (contacts i) c := by
    have hi := hn i
    rw [dist_sq, contact_sq, norm_sq] at hi
    linarith
  have bal : 50 * h * (dot (contacts 0) c + dot (contacts 1) c) +
      w * h * (dot (contacts 2) c + dot (contacts 3) c) +
      38 * (50 + w) * dot (contacts 4) c = 0 := by
    norm_num [dot, contacts, point, Matrix.cons_val_succ]
    ring
  have hw := w_bounds.1
  have hh := h_bounds.1
  have hpos : 0 < 50 * h * (dot (contacts 0) c + dot (contacts 1) c) +
      w * h * (dot (contacts 2) c + dot (contacts 3) c) +
      38 * (50 + w) * dot (contacts 4) c := by
    exact add_pos (add_pos (mul_pos (by positivity) (add_pos (hp 0) (hp 1)))
      (mul_pos (mul_pos hw hh) (add_pos (hp 2) (hp 3)))) (mul_pos (by positivity) (hp 4))
  linarith

private lemma outside_line (i : Fin 2) (j : Fin 5) (t : ℝ) :
    1 / 2 < dist (tips i) (t • contacts j) := by
  let u := dot (tips i) (contacts j)
  have hm : dot (tips i) (t • contacts j) = t * u := by
    simp [dot, u, PiLp.smul_apply]; ring
  have hn : dot (t • contacts j) (t • contacts j) = t ^ 2 * dot (contacts j) (contacts j) := by
    simp [dot, PiLp.smul_apply]; ring
  have hd := dist_sq (tips i) (t • contacts j)
  rw [tip_sq, hm, hn, contact_sq] at hd
  obtain ⟨lo, hi⟩ := tip_projection i j
  have hu : (u + 307 / 2000) * (307 / 2000 - u) ≥ 0 :=
    mul_nonneg (by dsimp [u]; linarith) (by dsimp [u]; linarith)
  nlinarith only [hd, hu, sq_nonneg (19 / 50 * t - u),
    dist_nonneg (x := tips i) (y := t • contacts j)]

/-- One finite set and one fixed unit chord avoid all half-diameter balls on all
contact lines. The bound for arbitrary centres `c` also gives uniqueness of the
circumcentre. -/
theorem exists_uncovered_chord :
    ∃ K : Set E, K.Finite ∧
      (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) ∧
      (∀ p ∈ K, ‖p‖ ^ 2 ≤ 19 / 50) ∧
      (∀ c : E, ∃ p ∈ K, 19 / 50 + ‖c‖ ^ 2 ≤ dist p c ^ 2) ∧
      ∃ x ∈ K, ∃ y ∈ K, dist x y = 1 ∧
        ∀ p ∈ K, ‖p‖ ^ 2 = 19 / 50 → ∀ t : ℝ,
          1 / 2 < dist x (t • p) ∧ 1 / 2 < dist y (t • p) := by
  have tm (i : Fin 2) : tips i ∈ body := Or.inr ⟨i, rfl⟩
  refine ⟨body, (Set.finite_range contacts).union (Set.finite_range tips),
    body_diameter, ?_, ?_, tips 0, tm 0, tips 1, tm 1, tip_distance, ?_⟩
  · rintro p (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · rw [norm_sq, contact_sq]
    · rw [norm_sq, tip_sq]; norm_num
  · intro c
    obtain ⟨i, hi⟩ := supports c
    exact ⟨contacts i, Or.inl ⟨i, rfl⟩, hi⟩
  · rintro p (⟨j, rfl⟩ | ⟨i, rfl⟩) hr t
    · exact ⟨outside_line 0 j t, outside_line 1 j t⟩
    · rw [norm_sq, tip_sq] at hr
      norm_num at hr

/-- A body-dependent choice of four radial centres fails at squared
circumradius `19/50`. -/
theorem counterexample_at_radius : ¬ radialCoverAt (19 / 50) := by
  intro claim
  obtain ⟨K, hfin, hdiam, hball, hcirc, x, hx, y, hy, hxy, hmiss⟩ :=
    exists_uncovered_chord
  have lower (c : E) : ∃ p ∈ K, 19 / 50 ≤ dist p c ^ 2 := by
    obtain ⟨p, hp, h⟩ := hcirc c
    exact ⟨p, hp, by linarith [sq_nonneg ‖c‖]⟩
  obtain ⟨centers, radial, d, hd, small⟩ :=
    claim K hfin.isCompact hdiam ⟨x, hx, y, hy, hxy⟩ hball lower
  have miss (i : Fin 4) : 1 / 2 < dist x (centers i) ∧ 1 / 2 < dist y (centers i) := by
    obtain ⟨p, hp, hr, t, he⟩ := radial i
    rw [he]
    exact hmiss p hp hr t
  have h := small x hx y hy (fun i => (miss i).1) (fun i => (miss i).2)
  linarith

/-- The middle band contains a squared radius where adaptive radial omission fails. -/
theorem counterexample : ¬ Statement :=
  fun claim => counterexample_at_radius (claim (19 / 50) (by norm_num) (by norm_num))

end
end TruthMines.BorsukLowDimension.AdaptiveRadialObstruction
