import TruthMines.HadwigerNelson.StarCriterion
import TruthMines.HadwigerNelson.CircularEstimate

/-!
# Counting at the other endpoint

Fix a default cut in each row. Every obstruction to the default choice
can also be registered at the vertex that causes it, called its anchor.
At that end one registration suffices even if many directions would
register. Reflection in the vertical axis exchanges the two palettes.
-/

noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

def offsetRow (t : ℝ) : ℝ := if 1 / 4 ≤ t then t - 1 / 4 else t + 1 / 4

structure Wave where
  w : ℝ
  r : ℝ → ℝ
  width : 9 / 5 ≤ w
  width' : w ≤ 37 / 20
  meas : Measurable r
  even : ∀ t ∈ Icc (0 : ℝ) (1 / 2), r (1 / 2 - t) = r t
  balance : ∀ t ∈ Icc (0 : ℝ) (1 / 2), r (offsetRow t) = w - r t
  side : ∀ t ∈ Icc (0 : ℝ) (1 / 2), w - 1 ≤ r t ∧ r t ≤ 1
  cut : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 8), Cut w (r t)

namespace Wave

variable (W : Wave)

theorem pos : 0 < W.w := by linarith [W.width]

theorem other {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) :
    W.r (3 / 4 - t) = W.w - W.r t := by
  have h := W.balance t ⟨by linarith, ht'⟩
  rw [offsetRow, ite_eq_left ht] at h
  rw [show 3 / 4 - t = 1 / 2 - (t - 1 / 4) by ring,
    W.even _ ⟨by linarith, by linarith⟩, h]

def guard (t x dx dy : ℝ) : Prop :=
  W.w - 1 ≤ x ∧ x ≤ W.r t ∧ Risk W.w t x dx dy

def far (X Y dx dy : ℝ) : Prop :=
  W.guard (localHeight W.w X Y) (localCoord W.w X) dx dy

/-- Registration at the anchor for one direction. -/
def incoming (X Y θ : ℝ) : Prop :=
  W.far (X + cos θ) (Y + sin θ) (-cos θ) (-sin θ) ∨
    W.far (-(X + cos θ)) (Y + sin θ) (cos θ) (-sin θ)

def seen (S : Finset ℝ) (X Y θ : ℝ) : Prop :=
  ∃ φ ∈ S, W.incoming X Y (θ + φ)

@[fun_prop] theorem measurable_guard {ι : Type*} [MeasurableSpace ι] {t x dx dy : ι → ℝ}
    (ht : Measurable t) (hx : Measurable x) (hdx : Measurable dx) (hdy : Measurable dy) :
    Measurable (fun i => W.guard (t i) (x i) (dx i) (dy i)) := by
  unfold guard
  have mr := W.meas
  fun_prop

@[fun_prop] theorem measurable_far {ι : Type*} [MeasurableSpace ι] {X Y dx dy : ι → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hdx : Measurable dx) (hdy : Measurable dy) :
    Measurable (fun i => W.far (X i) (Y i) (dx i) (dy i)) := by
  unfold far localHeight phase
  fun_prop

@[fun_prop] theorem measurable_incoming {ι : Type*} [MeasurableSpace ι] {X Y θ : ι → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable (fun i => W.incoming (X i) (Y i) (θ i)) := by
  unfold incoming
  fun_prop

@[fun_prop] theorem measurable_seen {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {X Y θ : ι → ℝ} (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable (fun i => W.seen S (X i) (Y i) (θ i)) := by
  unfold seen
  apply measurable_any
  intro i
  fun_prop

theorem incoming_periodic (X Y : ℝ) : Periodic (W.incoming X Y) turn := by
  intro θ
  simp only [incoming, turn, cos_add_two_pi, sin_add_two_pi]

theorem seen_periodic (S : Finset ℝ) (X Y : ℝ) : Periodic (W.seen S X Y) turn := by
  intro θ
  unfold seen
  simp_rw [add_right_comm θ turn, W.incoming_periodic X Y _]

theorem incoming_mirror (X Y θ : ℝ) :
    W.incoming (-X) Y (π - θ) ↔ W.incoming X Y θ := by
  simp only [incoming, cos_pi_sub, sin_pi_sub, ← neg_add, neg_neg, or_comm]

theorem reflect_depth {X Y : ℝ} (hx : 0 < localCoord W.w X) :
    localCoord W.w (-X) = W.w - localCoord W.w X ∧
      localHeight W.w (-X) Y = height W.w X Y true := by
  let k := ⌊X / W.w⌋
  have hu := (localCoord_mem W.pos X).2
  have he : ⌊-X / W.w⌋ = -k - 1 := by
    refine Int.floor_eq_iff.mpr ?_
    unfold localCoord at hx hu
    unfold k
    push_cast
    rw [le_div_iff₀ W.pos, div_lt_iff₀ W.pos]
    constructor <;> linarith
  constructor
  · unfold localCoord
    rw [he]
    unfold k
    push_cast
    ring
  · simp only [localHeight, phase, he, height, level, ite_true]
    have h := (localCoord_periodic (by norm_num : (0 : ℝ) < 1 / 2)).int_mul (3 * k + 1)
      (Y - 3 / 4 * (k : ℝ) + 1 / 4)
    refine Eq.trans (congrArg (localCoord (1 / 2)) ?_) h
    push_cast
    ring


theorem radius_choice (X Y : ℝ) :
    ∃ b, depth W.w X b ≤ W.r (height W.w X Y b) := by
  let t := localHeight W.w X Y
  have ht : t ∈ Ico (0 : ℝ) (1 / 2) := localCoord_mem (by norm_num) _
  by_cases h : localCoord W.w X ≤ W.r t
  · exact ⟨false, by rw [height_left]; exact h⟩
  · refine ⟨true, ?_⟩
    rw [height_right]
    change W.w - localCoord W.w X ≤ W.r (offsetRow t)
    rw [W.balance t ⟨ht.1, ht.2.le⟩]
    linarith

theorem forcing {S : Finset ℝ} {X Y θ : ℝ}
    (h : ¬∃ b, usable S W.w X Y θ b) :
    ∃ φ ∈ S, W.far X Y (cos (θ + φ)) (sin (θ + φ)) ∨
      W.far (-X) Y (-cos (θ + φ)) (sin (θ + φ)) := by
  obtain ⟨b, hb⟩ := W.radius_choice X Y
  have ht : height W.w X Y b ∈ Ico (0 : ℝ) (1 / 2) := localCoord_mem (by norm_num) _
  have hn : ¬ (W.w - 1 ≤ depth W.w X b → ∀ φ ∈ S, ¬ Risk W.w (height W.w X Y b)
      (depth W.w X b) (face b (cos (θ + φ))) (sin (θ + φ))) :=
    fun hu => h ⟨b, hb.trans (W.side _ ⟨ht.1, ht.2.le⟩).2, hu⟩
  push Not at hn
  obtain ⟨hd, φ, hφ, hr⟩ := hn
  refine ⟨φ, hφ, ?_⟩
  cases b
  · rw [height_left] at hb hr
    exact Or.inl ⟨hd, hb, hr⟩
  · have hx : 0 < localCoord W.w X := by
      have h' := hb.trans (W.side _ ⟨ht.1, ht.2.le⟩).2
      change W.w - localCoord W.w X ≤ 1 at h'
      linarith [W.width]
    right
    unfold far
    obtain ⟨h₁, h₂⟩ := W.reflect_depth (Y := Y) hx
    rw [h₁, h₂]
    exact ⟨hd, hb, hr⟩

theorem cover {E : Finset (Plane × Plane)} (hE : ∀ e ∈ E, dist e.1 e.2 = 1)
    (hn : ¬∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2) (θ u y : ℝ) :
    ∃ q ∈ endpoints E, W.seen (star E q) (u + horizontal q θ) (y + vertical q θ) θ := by
  have hf : ¬∀ p ∈ endpoints E, ∃ b,
      usable (star E p) W.w (u + horizontal p θ) (y + vertical p θ) θ b :=
    fun h => hn (colour_of_usable hE W.width W.width' h)
  push Not at hf
  obtain ⟨p, hp, hn'⟩ := hf
  obtain ⟨φ, hφ, hg⟩ := W.forcing (not_exists.mpr hn')
  obtain ⟨q, hq, hd, hqφ, he⟩ : ∃ q ∈ endpoints E, dist p q = 1 ∧
      bearing q p ∈ star E q ∧ φ = bearing p q := by
    rcases Finset.mem_union.mp hφ with h | h
    · obtain ⟨⟨p', q⟩, h', he⟩ := Finset.mem_image.mp h
      obtain ⟨hE', rfl⟩ := Finset.mem_filter.mp h'
      exact ⟨_, (endpoints_of_mem hE').2, hE _ hE', (star_of_mem hE').2, he.symm⟩
    · obtain ⟨⟨q, p'⟩, h', he⟩ := Finset.mem_image.mp h
      obtain ⟨hE', rfl⟩ := Finset.mem_filter.mp h'
      exact ⟨_, (endpoints_of_mem hE').1, (dist_comm _ _).trans (hE _ hE'),
        (star_of_mem hE').1, he.symm⟩
  rw [he] at hg
  refine ⟨q, hq, _, hqφ, ?_⟩
  obtain ⟨hx, hy⟩ := move_unit hd θ u y
  obtain ⟨hx', hy'⟩ := move_unit ((dist_comm q p).trans hd) θ u y
  unfold incoming
  rw [show u + horizontal q θ + cos (θ + bearing q p) = u + horizontal p θ by linarith,
      show y + vertical q θ + sin (θ + bearing q p) = y + vertical p θ by linarith,
      show cos (θ + bearing q p) = -cos (θ + bearing p q) by linarith,
      show sin (θ + bearing q p) = -sin (θ + bearing p q) by linarith, neg_neg, neg_neg]
  exact hg

end Wave
end TruthMines.HadwigerNelson
