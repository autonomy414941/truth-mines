module

public import TruthMines.Results.HadwigerNelson.Allocation
public import TruthMines.Results.HadwigerNelson.StarCriterion
public import TruthMines.Results.HadwigerNelson.CircularEstimate

/-!
# Counting at the other endpoint

Fix a default cut in each row. Every obstruction to the default choice
can also be registered at the vertex that causes it, called its anchor.
At that end one registration suffices even if many directions would
register. Reflection in the vertical axis exchanges the two palettes.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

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
  W.w - 1 ≤ x ∧ x ≤ W.r t ∧ Risk W.w t x dx dy ∧ transfer W.w t (W.r t) x dx

def far (X Y dx dy : ℝ) : Prop :=
  W.guard (localHeight W.w X Y) (localCoord W.w X) dx dy

def bearingHit (X Y θ : ℝ) : Prop :=
  W.far (X + cos θ) (Y + sin θ) (-cos θ) (-sin θ)

def registration (S : Finset ℝ) (X Y θ : ℝ) : Prop :=
  ∃ φ ∈ S, W.bearingHit X Y (θ + φ)

def localTest (S : Finset ℝ) (t x θ : ℝ) : Prop :=
  W.w - 1 ≤ x ∧ x ≤ W.r t ∧ joint S W.w t (W.r t) x θ

def focus (S : Finset ℝ) (X Y θ : ℝ) : Prop :=
  W.localTest S (localHeight W.w X Y) (localCoord W.w X) θ

def alarm (S : Finset ℝ) (X Y θ : ℝ) : Prop :=
  W.registration S X Y θ ∨ W.focus S X Y θ

def seen (S : Finset ℝ) (X Y θ : ℝ) : Prop :=
  W.alarm S X Y θ ∨ W.alarm (reflected S) (-X) Y (π-θ)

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

@[fun_prop] theorem measurable_bearingHit {ι : Type*} [MeasurableSpace ι] {X Y θ : ι → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable (fun i => W.bearingHit (X i) (Y i) (θ i)) := by
  unfold bearingHit
  fun_prop

@[fun_prop] theorem measurable_registration {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {X Y θ : ι → ℝ} (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable (fun i => W.registration S (X i) (Y i) (θ i)) := by
  unfold registration
  apply measurable_any
  intro i
  fun_prop

@[fun_prop] theorem measurable_localTest {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {t x θ : ι → ℝ} (ht : Measurable t) (hx : Measurable x) (hθ : Measurable θ) :
    Measurable (fun i => W.localTest S (t i) (x i) (θ i)) := by
  unfold localTest
  have hm := W.meas
  fun_prop

@[fun_prop] theorem measurable_focus {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {X Y θ : ι → ℝ} (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable (fun i => W.focus S (X i) (Y i) (θ i)) := by
  unfold focus localHeight phase
  fun_prop

@[fun_prop] theorem measurable_alarm {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {X Y θ : ι → ℝ} (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable (fun i => W.alarm S (X i) (Y i) (θ i)) := by
  unfold alarm
  fun_prop

@[fun_prop] theorem measurable_seen {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {X Y θ : ι → ℝ} (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable (fun i => W.seen S (X i) (Y i) (θ i)) := by
  unfold seen
  fun_prop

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

theorem other_height (X Y : ℝ) (b : Bool) :
    height W.w X Y (!b) = offsetRow (height W.w X Y b) := by
  cases b
  · rw [height_left]
    exact height_right _ _ _
  · change height W.w X Y false = _
    rw [height_left, height_right]
    have h : localHeight W.w X Y ∈ Ico (0 : ℝ) (1/2) := localCoord_mem (by norm_num) _
    unfold offsetRow
    split <;> split <;> linarith [h.1,h.2]

theorem forcing {S : Finset ℝ} {X Y θ : ℝ}
    (h : ¬∃ b, usable S W.w X Y θ b) :
    (W.focus S X Y θ ∨ W.focus (reflected S) (-X) Y (π-θ)) ∨
    ∃ φ ∈ S, W.far X Y (cos (θ + φ)) (sin (θ + φ)) ∨
      W.far (-X) Y (-cos (θ + φ)) (sin (θ + φ)) := by
  obtain ⟨b, hb⟩ := W.radius_choice X Y
  have ht : height W.w X Y b ∈ Ico (0 : ℝ) (1 / 2) := localCoord_mem (by norm_num) _
  have bad (c : Bool) (hc : depth W.w X c ≤ 1) :
      W.w - 1 ≤ depth W.w X c ∧ ∃ φ ∈ S, Risk W.w (height W.w X Y c)
        (depth W.w X c) (face c (cos (θ + φ))) (sin (θ + φ)) := by
    have hn : ¬ (W.w - 1 ≤ depth W.w X c → ∀ φ ∈ S, ¬ Risk W.w (height W.w X Y c)
        (depth W.w X c) (face c (cos (θ + φ))) (sin (θ + φ))) :=
      fun hu => h ⟨c, hc, hu⟩
    push Not at hn
    exact hn
  have hd' := hb.trans (W.side _ ⟨ht.1, ht.2.le⟩).2
  obtain ⟨hd, φ, hφ, hr⟩ := bad b hd'
  have he : depth W.w X (!b) = W.w - depth W.w X b := by cases b <;> simp [depth]
  obtain ⟨_, ψ, hψ, hq⟩ := bad (!b) (by linarith)
  rw [W.other_height, he] at hq
  cases b
  · rw [height_left] at hb hr hq
    by_cases hk : transfer W.w (localHeight W.w X Y) (W.r (localHeight W.w X Y))
        (localCoord W.w X) (cos (θ+φ))
    · exact Or.inr ⟨φ,hφ,Or.inl ⟨hd,hb,hr,hk⟩⟩
    · exact Or.inl (Or.inl ⟨hd,hb,⟨φ,hφ,hr,hk⟩,ψ,hψ,hq⟩)
  · have hx : 0 < localCoord W.w X := by
      change W.w - localCoord W.w X ≤ 1 at hd'
      linarith [W.width]
    obtain ⟨h₁,h₂⟩ := W.reflect_depth (Y := Y) hx
    by_cases hk : transfer W.w (height W.w X Y true) (W.r (height W.w X Y true))
        (depth W.w X true) (-cos (θ+φ))
    · refine Or.inr ⟨φ,hφ,Or.inr ?_⟩
      rw [far,h₁,h₂]
      exact ⟨hd,hb,hr,hk⟩
    · refine Or.inl (Or.inr ?_)
      rw [focus,h₁,h₂]
      refine ⟨hd,hb,⟨-φ,Finset.mem_image_of_mem _ hφ,?_⟩,-ψ,Finset.mem_image_of_mem _ hψ,?_⟩
      · rw [← sub_eq_add_neg, sub_sub, cos_pi_sub, sin_pi_sub]
        exact ⟨hr,hk⟩
      · rw [← sub_eq_add_neg, sub_sub, cos_pi_sub, sin_pi_sub, neg_neg]
        exact hq

theorem cover {E : Finset (Plane × Plane)} (hE : ∀ e ∈ E, dist e.1 e.2 = 1)
    (hn : ¬∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2) (θ u y : ℝ) :
    ∃ q ∈ endpoints E, W.seen (star E q) (u + horizontal q θ) (y + vertical q θ) θ := by
  have hf : ¬∀ p ∈ endpoints E, ∃ b,
      usable (star E p) W.w (u + horizontal p θ) (y + vertical p θ) θ b :=
    fun h => hn (colour_of_usable hE W.width W.width' h)
  push Not at hf
  obtain ⟨p, hp, hn'⟩ := hf
  rcases W.forcing (not_exists.mpr hn') with (hp' | hp') | ⟨φ, hφ, hg⟩
  · exact ⟨p,hp,Or.inl (Or.inr hp')⟩
  · exact ⟨p,hp,Or.inr (Or.inr hp')⟩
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
  refine ⟨q, hq, ?_⟩
  obtain ⟨hx, hy⟩ := move_unit hd θ u y
  obtain ⟨hx', hy'⟩ := move_unit ((dist_comm q p).trans hd) θ u y
  suffices W.bearingHit (u + horizontal q θ) (y + vertical q θ) (θ + bearing q p) ∨
      W.bearingHit (-(u + horizontal q θ)) (y + vertical q θ) (π - (θ + bearing q p)) by
    rcases this with h | h
    · exact Or.inl (Or.inl ⟨_,hqφ,h⟩)
    · refine Or.inr (Or.inl ⟨-bearing q p,Finset.mem_image_of_mem _ hqφ,?_⟩)
      rwa [← sub_eq_add_neg,sub_sub]
  unfold bearingHit
  rw [cos_pi_sub, sin_pi_sub, neg_neg, ← neg_add]
  rw [show u + horizontal q θ + cos (θ + bearing q p) = u + horizontal p θ by linarith,
      show y + vertical q θ + sin (θ + bearing q p) = y + vertical p θ by linarith,
      show cos (θ + bearing q p) = -cos (θ + bearing p q) by linarith,
      show sin (θ + bearing q p) = -sin (θ + bearing p q) by linarith, neg_neg, neg_neg]
  exact hg

end Wave
end TruthMines.Results.HadwigerNelson
