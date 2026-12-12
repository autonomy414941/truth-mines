import TruthMines.HadwigerNelson.WaveChoices
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A criterion for six-colouring unit segments

A uniform bound on the angular obstruction integrated over a sector
suffices for arbitrary finite sets of edges in the real Euclidean plane.
Directions are taken at both endpoints. No bound on vertex degrees or
separation between vertices is required.
-/

noncomputable section

open Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def bearing (p q : Plane) : ℝ :=
  if p 1 ≤ q 1 then arccos (q 0 - p 0) else -arccos (q 0 - p 0)

def horizontal (p : Plane) (θ : ℝ) : ℝ := cos θ * p 0 - sin θ * p 1

def vertical (p : Plane) (θ : ℝ) : ℝ := sin θ * p 0 + cos θ * p 1

theorem bearing_unit {p q : Plane} (hpq : dist p q = 1) :
    cos (bearing p q) = q 0 - p 0 ∧ sin (bearing p q) = q 1 - p 1 := by
  have he : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
    have h := EuclideanSpace.dist_sq_eq q p
    rw [dist_comm, hpq, Fin.sum_univ_two] at h
    simpa only [one_pow, Real.dist_eq, sq_abs] using h.symm
  have h₀ : -1 ≤ q 0 - p 0 := by nlinarith [sq_nonneg (q 1 - p 1)]
  have h₁ : q 0 - p 0 ≤ 1 := by nlinarith [sq_nonneg (q 1 - p 1)]
  have ha : √(1 - (q 0 - p 0) ^ 2) = |q 1 - p 1| := by
    rw [show 1 - (q 0 - p 0) ^ 2 = (q 1 - p 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  unfold bearing
  split
  next h => rw [cos_arccos h₀ h₁, sin_arccos, ha, abs_of_nonneg (sub_nonneg.mpr h)]; exact ⟨rfl, rfl⟩
  next h =>
    rw [cos_neg, sin_neg, cos_arccos h₀ h₁, sin_arccos, ha,
      abs_of_nonpos (by linarith), neg_neg]
    exact ⟨rfl, rfl⟩

theorem move_unit {p q : Plane} (hpq : dist p q = 1) (θ u y : ℝ) :
    u + horizontal q θ - (u + horizontal p θ) = cos (θ + bearing p q) ∧
    y + vertical q θ - (y + vertical p θ) = sin (θ + bearing p q) := by
  obtain ⟨hc, hs⟩ := bearing_unit hpq
  unfold horizontal vertical
  rw [cos_add, sin_add, hc, hs]
  constructor <;> ring

def endpoints (E : Finset (Plane × Plane)) : Finset Plane :=
  E.image Prod.fst ∪ E.image Prod.snd

/-- Directions of the supplied segments at an endpoint, oriented away from it. -/
def star (E : Finset (Plane × Plane)) (p : Plane) : Finset ℝ :=
  (E.filter (fun e => e.1 = p)).image (fun e => bearing p e.2) ∪
  (E.filter (fun e => e.2 = p)).image (fun e => bearing p e.1)

theorem endpoints_of_mem {E : Finset (Plane × Plane)} {e : Plane × Plane} (he : e ∈ E) :
    e.1 ∈ endpoints E ∧ e.2 ∈ endpoints E :=
  ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem Prod.fst he)),
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem Prod.snd he))⟩

theorem star_of_mem {E : Finset (Plane × Plane)} {e : Plane × Plane} (he : e ∈ E) :
    bearing e.1 e.2 ∈ star E e.1 ∧ bearing e.2 e.1 ∈ star E e.2 := by
  constructor
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩))

theorem total_directions (E : Finset (Plane × Plane)) :
    ∑ p ∈ endpoints E, (star E p).card ≤ 2 * E.card := by
  have h (f : Plane × Plane → Plane) (hf : ∀ e ∈ E, f e ∈ endpoints E) :
      ∑ p ∈ endpoints E, (E.filter (fun e => f e = p)).card = E.card := by
    have hu (p : Plane) : (E.filter (fun e => f e = p)).card =
        ∑ e ∈ E, if f e = p then (1 : ℕ) else 0 := by rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [hu]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun e he =>
      (Finset.sum_ite_eq (endpoints E) (f e) (fun _ => (1 : ℕ))).trans
        (ite_eq_left (hf e he)))).trans (by simp)
  have he (p : Plane) : (star E p).card ≤
      (E.filter (fun e => e.1 = p)).card + (E.filter (fun e => e.2 = p)).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  refine (Finset.sum_le_sum (s := endpoints E) (fun p _ => he p)).trans ?_
  rw [Finset.sum_add_distrib, h Prod.fst (fun _ he => (endpoints_of_mem he).1),
    h Prod.snd (fun _ he => (endpoints_of_mem he).2), two_mul]

def marked (E : Finset (Plane × Plane)) (w : ℝ) (p : Plane) (θ u y : ℝ) : Prop :=
  fault (star E p) w (u + horizontal p θ) (y + vertical p θ) θ

theorem colour_of_usable {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) {w θ u y : ℝ}
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20)
    (h : ∀ p ∈ endpoints E, ∃ b, usable (star E p) w (u + horizontal p θ) (y + vertical p θ) θ b) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  let X (p : Plane) := u + horizontal p θ
  let Y (p : Plane) := y + vertical p θ
  have ha (p : Plane) : ∃ b, p ∈ endpoints E → usable (star E p) w (X p) (Y p) θ b := by
    by_cases hp : p ∈ endpoints E
    · obtain ⟨b, hb⟩ := h p hp
      exact ⟨b, fun _ => hb⟩
    · exact ⟨false, fun h' => (hp h').elim⟩
  choose b hb using ha
  refine ⟨fun p => encode (palette w (X p) (Y p) (b p)), ?_⟩
  intro e he
  obtain ⟨hp, hq⟩ := endpoints_of_mem he
  obtain ⟨hf, hg⟩ := star_of_mem he
  obtain ⟨hx, hy⟩ := move_unit (hE e he) θ u y
  obtain ⟨hx', hy'⟩ := move_unit ((dist_comm e.2 e.1).trans (hE e he)) θ u y
  exact encode.injective.ne (choices_differ hw hw' (hb e.1 hp) (hb e.2 hq) hf hx hy hg hx' hy')

theorem colour_of_unmarked {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) {w θ u y : ℝ}
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20) (h : ∀ p ∈ endpoints E, ¬marked E w p θ u y) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  exact colour_of_usable hE hw hw' (θ := θ) (u := u) (y := y)
    (fun p hp => exists_usable (by linarith) (h p hp))

theorem marked_mass (E : Finset (Plane × Plane)) {w : ℝ}
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20) (p : Plane) :
    mass w (fun θ u y => flag (marked E w p θ u y)) =
    2 * sector (reflected (star E p)) w + 2 * sector (star E p) w :=
  placement_mass _ (by linarith) (by linarith) (horizontal p) (vertical p)

theorem marked_meas (E : Finset (Plane × Plane)) (w : ℝ) (p : Plane) :
    Measurable fun z : ℝ × ℝ × ℝ => marked E w p z.1 z.2.1 z.2.2 := by
  unfold marked horizontal vertical
  fun_prop

/-- Sufficient condition in terms of an angular bound for one sector.
The coefficient eight is four sectors times two endpoints. -/
theorem six_of_sector {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) {w C : ℝ}
    (hw : 9 / 5 ≤ w) (hw' : w ≤ 37 / 20) (hC : 0 ≤ C)
    (hs : ∀ S : Finset ℝ, sector S w ≤ S.card * C) (hsize : 8 * E.card * C < π * w) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  by_contra hn
  have h (θ u y : ℝ) : ∃ p ∈ endpoints E, marked E w p θ u y := by
    by_contra! h
    exact hn (colour_of_unmarked hE hw hw' h)
  have he := mass_cover (endpoints E) (by linarith : 0 < w) (marked E w) (marked_meas E w) h
  have hd : (∑ p ∈ endpoints E, ((star E p).card : ℝ)) ≤ 2 * E.card := by
    exact_mod_cast total_directions E
  refine (not_le_of_gt hsize) (he.trans ?_)
  calc
    _ ≤ ∑ p ∈ endpoints E, (star E p).card * (4 * C) := by
      apply Finset.sum_le_sum
      intro p _
      rw [marked_mass E hw hw']
      have h' := hs (reflected (star E p))
      rw [card_reflected] at h'
      linarith [hs (star E p)]
    _ ≤ 8 * E.card * C := by
      rw [← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right hd hC]

end TruthMines.HadwigerNelson
