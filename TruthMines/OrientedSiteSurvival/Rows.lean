module

public import TruthMines.OrientedSiteSurvival.Commutation
public import TruthMines.OrientedSiteSurvival.Cone

/-!
# The candidate extinction bound and its two reading directions
-/

@[expose] public section

namespace TruthMines.OrientedSiteSurvival

noncomputable section

abbrev Row := List Bool

namespace Table

variable {d : Table}

lemma mass_dry (h : d.Boundary) (x : Col) : mass (d.T false x) = mass x := by
  induction x using col_induction with
  | hz => simp
  | he i =>
    by_cases hi : i < 7
    · rw [h.total _ hi, mass_e]
    rw [d.T_tail _ (le_of_not_gt hi)]
    simp [stencil]
    ring
  | ha x y hx hy => simp [hx, hy]
  | hs c x hx => simp [hx]

lemma first (h : d.Boundary) (tag : Tag) (ht : tag = none ∨ tag = edge)
    (x : Col) : d.D tag (e 0) x = d.g 0 * mass x := by
  induction x using col_induction with
  | hz => simp
  | he i =>
    simp only [D_e, mass_e, mul_one]
    rcases ht with rfl | rfl
    · simp [kernel]
    by_cases hi : i < 7
    · exact h.left _ hi
    · exact d.far_r _ (by omega) (by omega)
  | ha x y hx hy => simp [hx, hy, mul_add]
  | hs c x hx => simp [hx]; ring

lemma last (h : d.Boundary) (tag : Tag) (ht : tag = none ∨ tag = edge)
    (x : Col) : d.D tag x (e 0) = d.g 0 * mass x := by
  induction x using col_induction with
  | hz => simp
  | he i =>
    simp only [D_e, mass_e, mul_one]
    rcases ht with rfl | rfl
    · simp [kernel]
    by_cases hi : i < 7
    · exact h.right _ hi
    · exact d.far_l _ (by omega) (by omega)
  | ha x y hx hy => simp [hx, hy, mul_add]
  | hs c x hx => simp [hx]; ring

lemma adjoint (h : d.Boundary) (b : Bool) (x y : Col) :
    d.D none (d.T b x) y = d.D none x (d.T b y) := by
  induction x using col_induction with
  | hz => simp
  | he i =>
    induction y using col_induction with
    | hz => simp
    | he j =>
      by_cases hij : 12 ≤ i ∨ 12 ≤ j
      · exact commute h none none rfl _ _ hij
      · exact h.symmetric _ _ _ (by omega) (by omega)
    | ha x y hx hy => simp [hx, hy]
    | hs c x hx => simp [hx]
  | ha x y hx hy => simp [hx, hy]
  | hs c x hx => simp [hx]

variable (d)

def forward (d : Table) : Row → Col → Col
  | [], x => x
  | b :: w, x => d.forward w (d.T b x)

def backward (d : Table) : Row → Col
  | [] => e 0
  | b :: w => d.T b (d.backward w)

/-- Candidate upper bound on the probability that a wet row dies out. -/
def potential (w : Row) : ℝ := mass (d.backward w)

lemma forward_append (v w : Row) (x : Col) :
    d.forward (v ++ w) x = d.forward w (d.forward v x) := by
  induction v generalizing x <;> simp [forward, *]

variable {d}

lemma move (h : d.Boundary) (v : Row) (x : Col) :
    d.D none (d.forward v x) (e 0) = d.D none x (d.backward v) := by
  induction v generalizing x with
  | nil => rfl
  | cons b v ih => rw [forward, ih, backward, adjoint h]

lemma reverse_read (h : d.Boundary) (w : Row) :
    mass (d.forward w (e 0)) = d.potential w := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [← last h none (.inl rfl), potential, ← first h none (.inl rfl), move h]

lemma potential_nonneg (h : d.ConeTest) (w : Row) : 0 ≤ d.potential w := by
  apply Cone.nonneg
  induction w with
  | nil => exact .origin
  | cons b w ih => exact preserves h b ih

end Table

end

end TruthMines.OrientedSiteSurvival
