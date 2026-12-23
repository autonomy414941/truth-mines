module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The total turning of a simple polygonal path

For a list of points of the plane, `turning` is the sum of the turning angles of the polygonal path
through the points, and `view p` is the total angle by which the path moves as seen from `p`. The
discrete form of Hopf's argument for the theorem of turning tangents gives, for a simple path from
`a` to `z`, that its turning is the sum of its views from `a` and from `z` (`turning_eq_view`).

Consider a simple closed path `v, c, …, z, v` and a path from a point `s` to `v`. If `s` sees the
closed path in a half-plane, and if the path from `s` to `v` meets neither the path `c, …, z` nor
the segment `[c, z]`, this gives the exact value of the turning (`turning_loop`). If each end point
of a simple path sees the path in the half-plane which is symmetric around the edge at this end
point, the turning is at most `π` in absolute value (`abs_turning_le_pi`).

"Simple" is used in the form of a separation property: two disjoint segments `[a, b]` and `[c, d]`
satisfy `Separated a b c d`, which says that the differences between points of the first and points
of the second segment are in an open half-plane.

Reference: H. Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*, Compositio Math. 2
(1935) 50–62.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Complex Real

/-- The oriented angle from `z` to `w`, in `(-π, π]`. It is `0` if one of them is `0`. -/
noncomputable def turnAngle (z w : ℂ) : ℝ := arg (w / z)

/-- The scalar product of the plane. -/
def planeDot (u z : ℂ) : ℝ := z.re * u.re + z.im * u.im

theorem planeDot_add (u z w : ℂ) : planeDot u (z + w) = planeDot u z + planeDot u w := by
  simp only [planeDot, add_re, add_im]; ring

theorem re_div_eq_planeDot (u z : ℂ) : (z / u).re = planeDot u z / normSq u := by
  rw [div_re, planeDot]; ring

@[simp]
theorem turnAngle_zero_right (z : ℂ) : turnAngle z 0 = 0 := by simp [turnAngle]

@[simp]
theorem turnAngle_zero_left (z : ℂ) : turnAngle 0 z = 0 := by simp [turnAngle]

theorem turnAngle_sub_comm (a b z : ℂ) : turnAngle (a - z) (b - z) = turnAngle (z - a) (z - b) := by
  rw [turnAngle, turnAngle, ← neg_sub z b, ← neg_sub z a, neg_div_neg_eq]

theorem ne_zero_of_planeDot_pos {u z : ℂ} (h : 0 < planeDot u z) : u ≠ 0 ∧ z ≠ 0 := by
  constructor <;> rintro rfl <;> simp [planeDot] at h

theorem abs_arg_div_lt {u z : ℂ} (h : 0 < planeDot u z) : |arg (z / u)| < π / 2 := by
  refine abs_arg_lt_pi_div_two_iff.2 (.inl ?_)
  rw [re_div_eq_planeDot]
  exact div_pos h (normSq_pos.2 (ne_zero_of_planeDot_pos h).1)

theorem abs_arg_div_le {u z : ℂ} (h : 0 ≤ planeDot u z) : |arg (z / u)| ≤ π / 2 := by
  refine abs_arg_le_pi_div_two_iff.2 ?_
  rw [re_div_eq_planeDot]
  exact div_nonneg h (normSq_nonneg u)

/-- In a half-plane the angle is a difference of arguments. -/
theorem turnAngle_eq_sub {u z w : ℂ} (hu : u ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : 0 < planeDot u z ∧ 0 ≤ planeDot u w ∨ 0 ≤ planeDot u z ∧ 0 < planeDot u w) :
    turnAngle z w = arg (w / u) - arg (z / u) := by
  have key : |arg (w / u) - arg (z / u)| < π := by
    refine (abs_sub _ _).trans_lt ?_
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · linarith [abs_arg_div_lt h₁, abs_arg_div_le h₂]
    · linarith [abs_arg_div_le h₁, abs_arg_div_lt h₂]
  have h₁ : w / u = z / u * (w / z) := by field_simp
  have h₂ := arg_mul_coe_angle (div_ne_zero hz hu) (div_ne_zero hw hz)
  rw [← h₁] at h₂
  have h₃ : ((arg (w / u) - arg (z / u) : ℝ) : Angle) = (arg (w / z) : Angle) := by
    rw [Angle.coe_sub, h₂, add_sub_cancel_left]
  have h₄ := congrArg Angle.toReal h₃
  rw [Angle.toReal_coe_eq_self_iff.2 ⟨(abs_lt.1 key).1, (abs_lt.1 key).2.le⟩,
    arg_coe_angle_toReal_eq_arg] at h₄
  exact h₄.symm

theorem turnAngle_add {u z w r : ℂ} (hz : 0 < planeDot u z) (hw : 0 < planeDot u w)
    (hr : 0 < planeDot u r) : turnAngle z w + turnAngle w r = turnAngle z r := by
  have hu := (ne_zero_of_planeDot_pos hz).1
  have hz₀ := (ne_zero_of_planeDot_pos hz).2
  have hw₀ := (ne_zero_of_planeDot_pos hw).2
  have hr₀ := (ne_zero_of_planeDot_pos hr).2
  rw [turnAngle_eq_sub hu hz₀ hw₀ (.inl ⟨hz, hw.le⟩),
    turnAngle_eq_sub hu hw₀ hr₀ (.inl ⟨hw, hr.le⟩), turnAngle_eq_sub hu hz₀ hr₀ (.inl ⟨hz, hr.le⟩)]
  ring

/-- The sum of the turning angles of the polygonal path through the points of a list. -/
noncomputable def turning : List ℂ → ℝ
  | a :: b :: c :: l => turnAngle (b - a) (c - b) + turning (b :: c :: l)
  | _ => 0

/-- The total angle by which the path through the points of a list moves, as seen from `p`. Steps
from `p` or to `p` contribute `0`. -/
noncomputable def view (p : ℂ) : List ℂ → ℝ
  | a :: b :: l => turnAngle (a - p) (b - p) + view p (b :: l)
  | _ => 0

/-- The differences between the points of `[c, d]` and the points of `[a, b]` are in an open
half-plane. This holds if the two segments are disjoint. -/
def Separated (a b c d : ℂ) : Prop :=
  ∃ u, 0 < planeDot u (c - a) ∧ 0 < planeDot u (d - a) ∧ 0 < planeDot u (c - b) ∧
    0 < planeDot u (d - b)

/-- The directions of `[a, b]` and `[b, c]` are not opposite. -/
def Corner (a b c : ℂ) : Prop := ∃ u, 0 < planeDot u (b - a) ∧ 0 < planeDot u (c - b)

/-- The path does not go back along an edge, and edges without a common vertex are disjoint. -/
def SimplePath : List ℂ → Prop
  | a :: b :: c :: l => Corner a b c ∧ (c :: l).IsChain (Separated a b) ∧ SimplePath (b :: c :: l)
  | _ => True

theorem Corner.turnAngle_add {a b c : ℂ} (h : Corner a b c) :
    turnAngle (b - a) (c - a) + turnAngle (c - a) (c - b) = turnAngle (b - a) (c - b) := by
  obtain ⟨u, h₁, h₂⟩ := h
  refine SelfAvoidingWalk.turnAngle_add h₁ ?_ h₂
  rw [← sub_add_sub_cancel c b a, planeDot_add]
  exact add_pos h₂ h₁

/-- The views from the two end points of a segment that the path does not meet. -/
theorem view_add_turnAngle {a b : ℂ} (l : List ℂ) :
    ∀ c, (c :: l).IsChain (Separated a b) →
      view a (c :: l) +
          turnAngle ((c :: l).getLast (by simp) - a) ((c :: l).getLast (by simp) - b) =
        turnAngle (c - a) (c - b) + view b (c :: l) := by
  induction l with
  | nil => intro c _; simp [view]
  | cons d l ih =>
    intro c h
    rw [List.isChain_cons_cons] at h
    obtain ⟨⟨u, h₁, h₂, h₃, h₄⟩, h⟩ := h
    have h₅ := ih d h
    rw [List.getLast_cons (by simp)]
    simp only [view]
    linarith [turnAngle_add h₁ h₂ h₄, turnAngle_add h₁ h₃ h₄]

/-- **Hopf's theorem of turning tangents**, discrete form: the turning of a simple path is the sum
of the views of the path from its two end points. -/
theorem turning_eq_view (l : List ℂ) :
    ∀ a, SimplePath (a :: l) →
      turning (a :: l) = view a (a :: l) + view ((a :: l).getLast (by simp)) (a :: l) := by
  induction l with
  | nil => intro a _; simp [view, turning]
  | cons b l ih =>
    intro a h
    match l, ih, h with
    | [], _, _ => simp [view, turning]
    | c :: l, ih, h =>
      obtain ⟨h₁, h₂, h₃⟩ := h
      have h₄ := ih b h₃
      have h₅ := view_add_turnAngle l c h₂
      rw [List.getLast_cons (by simp)] at h₄
      rw [List.getLast_cons (by simp), List.getLast_cons (by simp)]
      simp only [view, turning, sub_self, turnAngle_zero_left, zero_add] at h₄ h₅ ⊢
      rw [turnAngle_sub_comm a b]
      linarith [h₁.turnAngle_add]

/-- If the view of each step is a difference of values of `φ`, the view of the path is, too. -/
theorem view_eq_sub {p : ℂ} {φ : ℂ → ℝ} (l : List ℂ) :
    ∀ c, (c :: l).IsChain (fun q r ↦ turnAngle (q - p) (r - p) = φ r - φ q) →
      view p (c :: l) = φ ((c :: l).getLast (by simp)) - φ c := by
  induction l with
  | nil => intro c _; simp [view]
  | cons d l ih =>
    intro c h
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons (by simp), view, h.1, ih d h.2]
    ring

/-- If `p` sees the whole path in an open half-plane, the view of the path from `p` is the angle
between its two end points. -/
theorem view_eq_turnAngle {u p c : ℂ} {l : List ℂ} (h : ∀ q ∈ c :: l, 0 < planeDot u (q - p)) :
    view p (c :: l) = turnAngle (c - p) ((c :: l).getLast (by simp) - p) := by
  have key : ∀ q ∈ c :: l, ∀ r ∈ c :: l,
      turnAngle (q - p) (r - p) = arg ((r - p) / u) - arg ((q - p) / u) := fun q hq r hr ↦
    turnAngle_eq_sub (ne_zero_of_planeDot_pos (h q hq)).1 (ne_zero_of_planeDot_pos (h q hq)).2
      (ne_zero_of_planeDot_pos (h r hr)).2 (.inl ⟨h q hq, (h r hr).le⟩)
  rw [view_eq_sub (φ := fun q ↦ arg ((q - p) / u)) l c
    (List.Pairwise.isChain (List.pairwise_of_forall_mem_list key)),
    key c (by simp) _ (List.getLast_mem _)]

/-- The view of the path `c :: l` from the first point of a path `v :: P` and from its last point,
if the two paths do not meet. -/
theorem view_transport {c : ℂ} {l : List ℂ} (P : List ℂ) :
    ∀ v, (v :: P).IsChain (fun p q ↦ (c :: l).IsChain (Separated p q)) →
      view v (c :: l) + view ((c :: l).getLast (by simp)) (v :: P) =
        view c (v :: P) + view ((v :: P).getLast (by simp)) (c :: l) := by
  induction P with
  | nil => intro v _; simp [view]
  | cons p P ih =>
    intro v h
    rw [List.isChain_cons_cons] at h
    have h₁ := view_add_turnAngle l c h.1
    have h₂ := ih p h.2
    rw [List.getLast_cons (show p :: P ≠ [] by simp)]
    simp only [view] at h₁ h₂ ⊢
    rw [turnAngle_sub_comm v p, turnAngle_sub_comm v p c]
    linarith

theorem view_concat (p v : ℂ) (l : List ℂ) :
    ∀ c, view p (c :: (l ++ [v])) =
      view p (c :: l) + turnAngle ((c :: l).getLast (by simp) - p) (v - p) := by
  induction l with
  | nil => intro c; simp [view]
  | cons d l ih =>
    intro c
    rw [List.getLast_cons (by simp), List.cons_append, view, ih d, view]
    ring

/-- The turning of a closed path at `v`, without the angle at `v` itself. -/
theorem turning_closed {v c d z : ℂ} {l : List ℂ} (hz : (c :: d :: l).getLast (by simp) = z)
    (h₁ : SimplePath (v :: c :: d :: l)) (h₂ : SimplePath (c :: d :: (l ++ [v])))
    (h₃ : Corner c v z) :
    turning (v :: c :: d :: (l ++ [v])) =
      2 * view v (c :: d :: l) + turnAngle (z - v) (v - c) := by
  have e₁ := turning_eq_view _ _ h₁
  have e₂ := turning_eq_view _ _ h₁.2.2
  have e₃ := turning_eq_view _ _ h₂
  have e₄ := view_concat c v (d :: l) c
  have e₅ := view_concat v v (d :: l) c
  rw [List.getLast_cons (by simp)] at e₁
  simp only [← List.cons_append, List.getLast_append_singleton] at e₃
  simp only [hz, List.cons_append] at e₁ e₂ e₃ e₄ e₅
  rw [e₄, e₅, sub_self, turnAngle_zero_right] at e₃
  simp only [turning, view, sub_self, turnAngle_zero_left, zero_add, add_zero] at e₁ e₂ e₃ ⊢
  have e₆ := h₃.turnAngle_add
  have e₇ := turnAngle_sub_comm v c z
  have e₈ : turnAngle (z - v) (v - c) = turnAngle (z - v) (z - c) + turnAngle (z - c) (v - c) := by
    obtain ⟨u, hu₁, hu₂⟩ := h₃
    refine (turnAngle_add hu₂ ?_ hu₁).symm
    rw [← sub_add_sub_cancel z v c, planeDot_add]
    exact add_pos hu₂ hu₁
  linarith

/-- **The turning of a closed path at the end of a path.** The path goes from `s`, the last point of
`v :: P`, to `v`, and then around the simple closed path `v, c, d, …, z, v`. Suppose that
`s` sees the closed path in a half-plane, and that `v :: P` meets neither the path `c, d, …, z` nor
the segment `[c, z]`. Then the closed path does not turn around the direction from `v` to the path
`v :: P`, so its turning, without the angle at `v`, is given by the directions of `c` and `z` from
`v`. -/
theorem turning_loop {u v c d z : ℂ} {l P : List ℂ}
    (hz : (c :: d :: l).getLast (by simp) = z)
    (h₁ : SimplePath (v :: c :: d :: l)) (h₂ : SimplePath (c :: d :: (l ++ [v])))
    (h₃ : Corner c v z)
    (h₄ : (v :: P).IsChain (fun p q ↦ (c :: d :: l).IsChain (Separated p q)))
    (h₅ : (v :: P).IsChain (Separated c z))
    (h₆ : ∀ q ∈ c :: d :: l, 0 < planeDot u (q - (v :: P).getLast (by simp))) :
    turning (v :: c :: d :: (l ++ [v])) =
      2 * turnAngle (c - v) (z - v) + turnAngle (z - v) (v - c) := by
  rw [turning_closed hz h₁ h₂ h₃]
  have e₁ := view_transport P v h₄
  have e₂ := view_add_turnAngle P v h₅
  rw [view_eq_turnAngle h₆] at e₁
  rw [hz] at e₁
  rw [turnAngle_sub_comm _ _ ((v :: P).getLast (by simp))] at e₁
  rw [turnAngle_sub_comm c z v]
  linarith

/-- The turning of a simple path is at most `π` in absolute value if the two end points see the path
in the half-planes which are symmetric around the first and the last step. -/
theorem abs_turning_le_pi {w c z s : ℂ} {l : List ℂ} (hz : (c :: l).getLast (by simp) = z)
    (hws : w ≠ s) (h : SimplePath (w :: c :: (l ++ [s])))
    (h₁ : ∀ q ∈ c :: l, 0 < planeDot (z - s) (q - s)) (h₂ : 0 ≤ planeDot (z - s) (w - s))
    (h₃ : ∀ q ∈ c :: l, 0 < planeDot (c - w) (q - w)) (h₄ : 0 ≤ planeDot (c - w) (s - w)) :
    |turning (w :: c :: (l ++ [s]))| ≤ π := by
  have hzm : z ∈ c :: l := hz ▸ List.getLast_mem _
  have hcm : c ∈ c :: l := by simp
  have hc := ne_zero_of_planeDot_pos (h₁ c hcm)
  have hz' := ne_zero_of_planeDot_pos (h₃ z hzm)
  have e₁ := turning_eq_view _ _ h
  have e₂ := view_concat s s l c
  have e₃ := view_concat w s l c
  rw [List.getLast_cons (by simp)] at e₁
  simp only [← List.cons_append, List.getLast_append_singleton] at e₁
  simp only [hz, List.cons_append] at e₁ e₂ e₃
  rw [view_eq_turnAngle h₁, hz, sub_self, turnAngle_zero_right, add_zero,
    turnAngle_eq_sub hc.1 hc.2 hc.1 (.inl ⟨h₁ c hcm, (h₁ z hzm).le⟩), div_self hc.1, arg_one] at e₂
  rw [view_eq_turnAngle h₃, hz,
    turnAngle_eq_sub hz'.1 hz'.1 hz'.2 (.inl ⟨h₃ c hcm, (h₃ z hzm).le⟩),
    turnAngle_eq_sub hz'.1 hz'.2 (sub_ne_zero.2 hws.symm) (.inl ⟨h₃ z hzm, h₄⟩), div_self hz'.1,
    arg_one] at e₃
  rw [e₁, view, view, e₂, e₃, sub_self, turnAngle_zero_left,
    turnAngle_eq_sub hc.1 (sub_ne_zero.2 hws) hc.2 (.inr ⟨h₂, h₁ c hcm⟩)]
  have h₅ := abs_le.1 (abs_arg_div_le h₂)
  have h₆ := abs_le.1 (abs_arg_div_le h₄)
  rw [abs_le]
  constructor <;> linarith [h₅.1, h₅.2, h₆.1, h₆.2]

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
