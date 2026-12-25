module

public import TruthMines.Results.HadwigerNelson.AnchorPrice
public import TruthMines.Results.HadwigerNelson.ArcExcess

/-!
# Two angular windows at an anchor

The forward window uses heights above three eighths. The backward
window is aimed across a column boundary. A positive signed distance
between the wave and the circle guarantees an arc of registrations for
every anchor in a triangle.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

inductive Zone
  | high
  | across
  deriving DecidableEq

namespace Zone

def angles : Zone → ℝ → Prop
  | high => fun θ => 0 ≤ cos θ
  | across => fun θ => cos θ < 0

def range : Zone → ℝ → Prop
  | high => fun z => 2 / 5 ≤ z ∧ z < 1 / 2
  | across => fun z => 7 / 25 ≤ z ∧ z ≤ 19 / 40

def deviation (Z : Zone) (W : Wave) (z : ℝ) : ℝ :=
  if Z = across then run z - W.r z else W.r z - run z

theorem meas (Z : Zone) : Measurable Z.angles := by cases Z <;> unfold angles <;> fun_prop

theorem periodic (Z : Zone) : Periodic Z.angles turn := by
  intro θ
  cases Z <;> simp only [angles, turn, cos_add_two_pi]

theorem near {Z : Zone} (h : Z ≠ across) {z : ℝ} (hz : Z.range z) :
    2 / 5 ≤ z ∧ z < 1 / 2 := by
  cases Z
  · exact hz
  · exact (h rfl).elim

theorem range_bounds {Z : Zone} {z : ℝ} (hz : Z.range z) :
    1 / 5 ≤ z ∧ z ≤ 1 / 2 := by
  by_cases h : Z = across
  · subst Z
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · exact ⟨by linarith [(near h hz).1], (near h hz).2.le⟩

end Zone

theorem coord_small {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / 2) : localCoord (1 / 2) t = t := by
  have he : ⌊t / (1 / 2)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, by linarith⟩
  simp only [localCoord, he, Int.cast_zero, zero_mul, sub_zero]

theorem chord_diff {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (hk : b ≤ k * run b) :
    run a - run b ≤ k * (b - a) := by
  have hp := run_pos (ha.trans hab) hb
  have hl := run_sq (show a ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  have hr := run_sq (show b ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  apply le_of_mul_le_mul_right _ hp
  nlinarith [sq_nonneg (run a - run b), sq_nonneg (a - b),
    mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hab)]

namespace Wave

variable (W : Wave) {x z v θ : ℝ}

theorem bearing_periodic (x v : ℝ) : Periodic (W.bearingHit x v) turn := by
  intro θ
  simp only [bearingHit, turn, cos_add_two_pi, sin_add_two_pi]

theorem far_at {X Y dx dy : ℝ} {j : ℤ} (hX : 0 ≤ X - j * W.w)
    (hX' : X - j * W.w < W.w) :
    W.far X Y dx dy ↔ W.guard (localCoord (1/2) (Y - 3/4 * j)) (X - j * W.w) dx dy := by
  have hj : ⌊X / W.w⌋ = j := by
    refine Int.floor_eq_iff.mpr ⟨(le_div_iff₀ W.pos).mpr ?_, (div_lt_iff₀ W.pos).mpr ?_⟩
    all_goals linarith
  simp only [far, localHeight, phase, localCoord, hj]

/-- At height `z`, move the line of sight to the anchor at `(x,v)`. -/
theorem forward_hit {Z : Zone} (hZ : Z ≠ .across) (hz : Z.range z)
    (hx : x ∈ Icc (0 : ℝ) (1 / 40)) (hv : v ∈ Icc (0 : ℝ) (1 / 40))
    (hclear : x + run (z - v) ≤ W.r z)
    (hs : sin θ = z - v) (hc : cos θ = run (z - v)) :
    W.bearingHit x v θ ∧ W.bearingHit x (1/2 - v) (-θ) ∧ Z.angles θ := by
  obtain ⟨hz₁, hz₂⟩ := Zone.near hZ hz
  have hu : x + cos θ ≤ W.r z := by rwa [hc]
  have hl : 866 / 1000 ≤ cos θ := by
    rw [hc]
    exact run_half (by linarith [hv.2]) (by linarith [hv.1])
  have ha := W.width
  have hb := W.width'
  have h₁ : 0 ≤ x + cos θ - (0 : ℤ) * W.w := by push_cast; linarith [hx.1]
  have h₂ : x + cos θ - (0 : ℤ) * W.w < W.w := by push_cast; linarith [cos_le_one θ, hx.2]
  unfold bearingHit
  rw [cos_neg, sin_neg, W.far_at h₁ h₂, W.far_at h₁ h₂]
  push_cast
  rw [show v + sin θ - 3 / 4 * 0 = z by linarith,
      show 1 / 2 - v + -sin θ - 3 / 4 * 0 = 1 / 2 - z by linarith,
      coord_small (by linarith) hz₂, coord_small (by linarith : 0 ≤ 1 / 2 - z) (by linarith),
      zero_mul, sub_zero, guard, guard, W.even z ⟨by linarith, hz₂.le⟩, risk_reflect, transfer_mirror]
  have hr : Risk W.w z (x + cos θ) (-cos θ) (-sin θ) :=
    Or.inl ⟨by linarith [hx.1], by linarith, by linarith [hv.1], by linarith [hv.2]⟩
  have hg : W.w - 1 ≤ x + cos θ := by linarith [hx.1]
  have hk : transfer W.w z (W.r z) (x + cos θ) (-cos θ) := by
    rw [transfer, ite_eq_left (by linarith : -cos θ < 0)]
    exact Or.inr (by linarith)
  refine ⟨⟨hg, hu, hr, hk⟩, ⟨hg, hu, hr, hk⟩, ?_⟩
  cases Z
  · exact show 0 ≤ cos θ by linarith
  · exact (hZ rfl).elim


theorem backward_hit (hz : Zone.across.range z)
    (hx : x ∈ Icc (0 : ℝ) (1 / 40)) (hv : v ∈ Icc (0 : ℝ) (1 / 40))
    (hclear : 5*x/2 + W.r (z - v) ≤ run z)
    (hs : sin θ = -z) (hc : cos θ = -run z) :
    W.bearingHit x v θ ∧ W.bearingHit x (1/2 - v) (-θ) ∧ Zone.across.angles θ := by
  obtain ⟨hl, hh⟩ := hz
  let t := 3 / 4 - (z - v)
  have ht : 0 < t := by unfold t; linarith [hv.1]
  have ht' : t < 1 / 2 := by unfold t; linarith [hv.2]
  have hu : x + cos θ + W.w ≤ W.r t := by
    rw [W.other (by linarith [hv.2] : 1 / 4 ≤ z - v) (by linarith [hv.1])]
    linarith [hx.1]
  have hcos : cos θ ≤ -(866 / 1000) := by
    rw [hc]
    exact neg_le_neg (run_half (by linarith [hv.1]) (by linarith [hv.2]))
  have h₀ : W.w - 1 ≤ x + cos θ + W.w := by linarith [neg_one_le_cos θ, hx.1]
  have h₁ : 0 ≤ x + cos θ - (-1 : ℤ) * W.w := by push_cast; linarith [W.width]
  have h₂ : x + cos θ - (-1 : ℤ) * W.w < W.w := by push_cast; linarith [hx.2]
  have he : localCoord (1 / 2) (1 / 2 - t + 3 * (1 / 2)) = 1 / 2 - t := by
    have h := (localCoord_periodic (by norm_num : (0 : ℝ) < 1 / 2)).int_mul 3 (1 / 2 - t)
    push_cast at h
    exact h.trans (coord_small (by linarith) (by linarith))
  unfold bearingHit
  rw [cos_neg, sin_neg, W.far_at h₁ h₂, W.far_at h₁ h₂]
  push_cast
  rw [show v + sin θ - 3 / 4 * -1 = t by unfold t; linarith,
      show 1 / 2 - v + -sin θ - 3 / 4 * -1 = 1 / 2 - t + 3 * (1 / 2) by unfold t; linarith,
      coord_small ht.le ht', he, neg_one_mul, sub_neg_eq_add, guard, guard,
      W.even t ⟨ht.le, ht'.le⟩, risk_reflect, transfer_mirror]
  have hr : Risk W.w t (x + cos θ + W.w) (-cos θ) (-sin θ) :=
    Or.inr ⟨by linarith [hx.1], Or.inl (by unfold t; linarith [hv.1])⟩
  have hk : transfer W.w t (W.r t) (x + cos θ + W.w) (-cos θ) := by
    rw [transfer, ite_eq_right (by linarith : ¬ -cos θ < 0)]
    rw [W.other (by linarith [hv.2] : 1/4 ≤ z-v) (by linarith [hv.1])]
    linarith
  exact ⟨⟨h₀, hu, hr, hk⟩, ⟨h₀, hu, hr, hk⟩, by change cos θ < 0; linarith⟩

end Wave

/-- A height interval and its guaranteed arc length on a triangle in anchor space. -/
structure Window where
  a : ℝ
  b : ℝ
  margin : ℝ
  slope : ℝ
  length : ℝ

namespace Window

/-- The angular length is controlled by the horizontal chord at the
mean sine. For a backward arc the sines can be fixed as the anchor moves. -/
def base (p : Window) (Z : Zone) := (p.a + p.b) / 2 - if Z = .across then 0 else 1/40

def Clear (p : Window) (W : Wave) (Z : Zone) :=
  ∀ z ∈ Icc p.a p.b, ∀ x v : ℝ, 0 ≤ x → v ∈ Icc (0 : ℝ) (1/40) →
    x + p.slope * v ≤ p.margin →
    if Z = .across then 5*x/2 + W.r (z - v) ≤ run z else x + run (z - v) ≤ W.r z

structure Valid (p : Window) (W : Wave) (Z : Zone) : Prop where
  ordered : p.a ≤ p.b
  nonneg : 0 ≤ p.length
  positive : 0 < p.slope
  span : p.length * run (p.base Z) ≤ p.b - p.a
  inside : ∀ z ∈ Icc p.a p.b, Z.range z
  clear : p.Clear W Z

variable {p : Window} {W : Wave} {Z : Zone} {x v θ : ℝ}

def start (p : Window) (Z : Zone) (v : ℝ) :=
  if Z = .across then π + arcsin p.a else arcsin (p.a - v)

def stop (p : Window) (Z : Zone) (v : ℝ) :=
  if Z = .across then π + arcsin p.b else arcsin (p.b - v)

theorem mean_chord {a b d : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hd' : d ≤ (a + b) / 2) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a ≤ (arcsin b - arcsin a) * run d := by
  let u := (arcsin b + arcsin a) / 2
  have ha' := arcsin_nonneg.mpr ha
  have h := arcsin_le_arcsin hab
  have hb' := arcsin_le_pi_div_two b
  have hu : 0 ≤ u := by unfold u; linarith
  have hu' : u ≤ π / 2 := by unfold u; linarith
  have hc : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith, hu'⟩
  have hs := sin_add_sin (arcsin b) (arcsin a)
  have ht := sin_sub_sin (arcsin b) (arcsin a)
  rw [sin_arcsin (by linarith) hb, sin_arcsin (by linarith) (by linarith)] at hs ht
  have hm : d ≤ sin u := by
    have h₀ := sin_nonneg_of_nonneg_of_le_pi hu (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left (cos_le_one ((arcsin b - arcsin a) / 2)) h₀
    unfold u at *
    linarith
  have he : run (sin u) = cos u := by
    rw [run, ← cos_arcsin, arcsin_sin (by linarith) hu']
  have hn := run_antitone hd hm
  rw [he] at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h))
  have hl := sin_le (show 0 ≤ (arcsin b - arcsin a) / 2 by linarith)
  rw [ht]
  exact mul_le_mul_of_nonneg_right (by linarith) hc

theorem span_bounds (hp : p.Valid W Z) (hv : v ∈ Icc (0 : ℝ) (1 / 40)) :
    p.length ≤ p.stop Z v - p.start Z v ∧ p.stop Z v - p.start Z v ≤ turn := by
  obtain ⟨hl, _⟩ := Zone.range_bounds (hp.inside p.a ⟨le_rfl, hp.ordered⟩)
  obtain ⟨_, hh⟩ := Zone.range_bounds (hp.inside p.b ⟨hp.ordered, le_rfl⟩)
  have hc {a b : ℝ} (ha : 0 ≤ a) (hm : p.base Z ≤ (a + b) / 2)
      (hab : a ≤ b) (hb : b < 1) (he : b - a = p.b - p.a) :
      p.length ≤ arcsin b - arcsin a ∧ arcsin b - arcsin a ≤ turn := by
    have h₀ : 0 ≤ p.base Z := by unfold base; split <;> linarith [hp.ordered]
    constructor
    · apply le_of_mul_le_mul_right _ (run_pos h₀ (by linarith))
      exact hp.span.trans (he.symm.trans_le (mean_chord h₀ ha hm hab hb.le))
    · unfold turn
      linarith [arcsin_le_pi_div_two b, arcsin_nonneg.mpr ha, pi_pos]
  unfold start stop
  split
  next h =>
    rw [add_sub_add_left_eq_sub]
    apply hc (by linarith) _ hp.ordered (by linarith) rfl
    simp [base, h]
  next h =>
    apply hc
    · linarith [hv.2]
    · rw [base, ite_eq_right h]; linarith [hv.2]
    · linarith [hp.ordered]
    · linarith [hv.1]
    · ring

private theorem trig {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hu : arcsin a ≤ u) (hu' : u ≤ arcsin b) :
    a ≤ sin u ∧ sin u ≤ b ∧ cos u = run (sin u) := by
  have hl := arcsin_nonneg.mpr ha
  have hh := arcsin_le_pi_div_two b
  have h₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ arcsin a)
    (hu'.trans hh) hu
  have h₂ := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ u) hh hu'
  rw [sin_arcsin (by linarith) (by linarith)] at h₁ h₂
  exact ⟨h₁, h₂, by
    rw [run, ← cos_arcsin, arcsin_sin (by linarith [pi_pos]) (by linarith)]⟩

theorem hits (hp : p.Valid W Z) (hx : x ∈ Icc (0 : ℝ) (1 / 40))
    (hv : v ∈ Icc (0 : ℝ) (1 / 40)) (htri : x + p.slope * v ≤ p.margin)
    (hθ : InArc (p.start Z v) (p.stop Z v) θ) :
    W.bearingHit x v θ ∧ W.bearingHit x (1/2 - v) (-θ) ∧ Z.angles θ := by
  obtain ⟨hl, _⟩ := Zone.range_bounds (hp.inside p.a ⟨le_rfl, hp.ordered⟩)
  obtain ⟨_, hh⟩ := Zone.range_bounds (hp.inside p.b ⟨hp.ordered, le_rfl⟩)
  obtain ⟨k, hk, hk'⟩ := hθ
  have hc := (Real.cos_periodic.int_mul k) θ
  have hn := (Real.sin_periodic.int_mul k) θ
  change cos (θ + k * turn) = _ at hc
  change sin (θ + k * turn) = _ at hn
  by_cases h : Z = .across
  · subst Z
    simp only [start, stop, ite_true] at hk hk'
    obtain ⟨ha, hb, he⟩ := trig (by linarith : 0 ≤ p.a)
      hp.ordered (by linarith : p.b ≤ 1) (u := θ + k * turn - π) (by linarith) (by linarith)
    rw [sin_sub_pi, hn] at ha hb
    rw [cos_sub_pi, sin_sub_pi, hc, hn] at he
    have hz : -sin θ ∈ Icc p.a p.b := ⟨ha, hb⟩
    refine W.backward_hit (hp.inside _ hz) hx hv
      (hp.clear _ hz x v hx.1 hv htri) (neg_neg _).symm ?_
    rw [← he, neg_neg]
  · simp only [start, stop, ite_eq_right h] at hk hk'
    obtain ⟨ha, hb, he⟩ := trig (by linarith [hv.2] : 0 ≤ p.a - v)
      (by linarith [hp.ordered]) (by linarith [hv.1] : p.b - v ≤ 1) hk hk'
    rw [hn] at ha hb
    rw [hc, hn] at he
    have hz : sin θ + v ∈ Icc p.a p.b := ⟨by linarith, by linarith⟩
    have hg := hp.clear _ hz x v hx.1 hv htri
    rw [ite_eq_right h] at hg
    refine W.forward_hit h (hp.inside _ hz) hx hv hg (by ring) ?_
    rwa [add_sub_cancel_right]

end Window

def zoneEvent (W : Wave) (Z : Zone) (rev : Bool) (x v θ : ℝ) : Prop :=
  W.bearingHit x (if rev then 1 / 2 - v else v) θ ∧ Z.angles (face rev θ)

theorem zone_meas (W : Wave) (Z : Zone) (rev : Bool) (x v : ℝ) :
    Measurable (zoneEvent W Z rev x v) := by
  unfold zoneEvent
  refine Measurable.and (by fun_prop) (Z.meas.comp (f := face rev) ?_)
  change Measurable (fun θ : ℝ => face rev θ)
  cases rev <;> simp only [face, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem zone_periodic (W : Wave) (Z : Zone) (rev : Bool) (x v : ℝ) :
    Periodic (zoneEvent W Z rev x v) turn := by
  intro θ
  unfold zoneEvent
  rw [W.bearing_periodic]
  cases rev
  · rw [show face false (θ + turn) = face false θ + turn by rfl, Z.periodic]
  · have h := Z.periodic (-(θ + turn))
    rw [show -(θ + turn) + turn = -θ by ring] at h
    exact congrArg (And _) h.symm

theorem zone_total (W : Wave) (S : Finset ℝ) (rev : Bool) (x v : ℝ) :
    excess S (zoneEvent W .high rev x v) +
      excess S (zoneEvent W .across rev x v) ≤
        W.discount S x (if rev then 1/2 - v else v) := by
  let f (z : Zone) := zoneEvent W z rev x v
  have he : (fun θ => f .high θ ∨ f .across θ) =
      W.bearingHit x (if rev then 1/2 - v else v) := by
    ext θ
    unfold f zoneEvent
    simp only [Zone.angles]
    grind
  have hm (z : Zone) : Measurable (f z) := zone_meas ..
  have h := excess_union S (hm .high) (hm .across) (fun _ ha hb => not_lt.mpr ha.2 hb.2)
  rw [he] at h
  exact h

theorem Window.earns {p : Window} {W : Wave} {Z : Zone} {x v : ℝ}
    (S : Finset ℝ) (rev : Bool) (hp : p.Valid W Z) (hx : x ∈ Icc (0 : ℝ) (1 / 40))
    (hv : v ∈ Icc (0 : ℝ) (1 / 40)) (htri : x + p.slope * v ≤ p.margin) :
    overlap S p.length ≤ excess S (zoneEvent W Z rev x v) := by
  obtain ⟨hl, hh⟩ := span_bounds hp hv
  have ho : p.start Z v ≤ p.stop Z v := sub_nonneg.mp (hp.nonneg.trans hl)
  refine (overlap_mono S hl).trans ?_
  cases rev
  · rw [← excess_arc S ho hh]
    refine excess_mono S (by fun_prop) (zone_meas ..) (arc_periodic _ _) (zone_periodic _ _ _ _ _) ?_
    intro θ hθ
    obtain ⟨hr, _, ha⟩ := hits hp hx hv htri hθ
    exact ⟨hr, ha⟩
  · rw [show p.stop Z v - p.start Z v = -p.start Z v - -p.stop Z v by ring,
      ← excess_arc S (neg_le_neg ho) (by linarith)]
    refine excess_mono S (by fun_prop) (zone_meas ..) (arc_periodic _ _) (zone_periodic _ _ _ _ _) ?_
    rintro θ ⟨k, hk, hk'⟩
    have hθ : InArc (p.start Z v) (p.stop Z v) (-θ) := by
      refine ⟨-k, ?_, ?_⟩ <;> push_cast <;> linarith
    obtain ⟨_, hr, ha⟩ := hits hp hx hv htri hθ
    rw [neg_neg] at hr
    exact ⟨hr, ha⟩

end TruthMines.Results.HadwigerNelson
