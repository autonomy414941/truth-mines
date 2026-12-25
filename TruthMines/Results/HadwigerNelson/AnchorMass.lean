module

public import TruthMines.Results.HadwigerNelson.Anchor

/-!
# Translating the anchor count

The anchor test is periodic on a slanted lattice. Integrating out a vertex
translation first allows us to count in one rectangle, even though the
translation depends on the rotation. We count the two reflected palettes
separately.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

structure LatticeEvent (w : ℝ) (p : ℝ → ℝ → Prop) : Prop where
  vertical : ∀ X Y, p X (Y + 1 / 2) = p X Y
  across : ∀ X Y, p (X + w) (Y + 3 / 4) = p X Y

def box (w : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..w, ∫ t in (0 : ℝ)..1 / 2, f x t

theorem LatticeEvent.move {w : ℝ} {p : ℝ → ℝ → Prop} (hp : LatticeEvent w p) (a b : ℝ) :
    (∫ u in (0 : ℝ)..w, ∫ y in (0 : ℝ)..1 / 2, flag (p (u + a) (y + b))) =
      box w (fun x t => flag (p x t)) := by
  let f (x : ℝ) := ∫ t in (0 : ℝ)..1 / 2, flag (p x t)
  have hy (x d : ℝ) : (∫ t in (0 : ℝ)..1 / 2, flag (p x (t + d))) = f x :=
    integral_translate (f := fun t => flag (p x t)) (fun t => congrArg flag (hp.vertical x t)) d
  have hx : Periodic f w := fun x => by
    rw [← hy (x + w) (3 / 4)]
    simp_rw [hp.across]
    rfl
  simp_rw [hy]
  exact integral_translate hx a

theorem LatticeEvent.move_mirror {w : ℝ} {p : ℝ → ℝ → Prop} (hp : LatticeEvent w p)
    (a b : ℝ) :
    (∫ u in (0 : ℝ)..w, ∫ y in (0 : ℝ)..1 / 2, flag (p (-(u + a)) (y + b))) =
      box w (fun x t => flag (p x t)) := by
  rw [← hp.move (-(w + a)) b]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := w)
    (fun u => ∫ y in (0 : ℝ)..1 / 2, flag (p (u + -(w + a)) (y + b))) w
  simp only [sub_self, sub_zero, show ∀ u : ℝ, w - u + -(w + a) = -(u + a) by intro; ring] at h
  exact h

theorem box_swap {w : ℝ} (hw : 0 < w) (p : ℝ → ℝ → ℝ → Prop)
    (hm : Measurable fun z : ℝ × ℝ × ℝ => p z.1 z.2.1 z.2.2) :
    (∫ θ in (0 : ℝ)..turn, box w (fun x t => flag (p x t θ))) =
      box w (fun x t => sweep (p x t)) := by
  unfold box sweep
  rw [swap_intervals (f := fun θ x => ∫ t in (0 : ℝ)..1 / 2, flag (p x t θ))
    turn_pos.le hw.le
    (by
      apply measurable_interval
      exact measurable_flag (hm.comp (measurable_fst.snd.prodMk
        (measurable_snd.prodMk measurable_fst.fst))))
    (fun _ _ => abs_interval (fun _ => abs_flag _))]
  apply intervalIntegral.integral_congr
  intro x _
  exact swap_intervals turn_pos.le (by norm_num)
    (measurable_flag (hm.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))))
    (fun _ _ => abs_flag _)

theorem box_flag_or {w : ℝ} (hw : 0 < w) {p q : ℝ → ℝ → Prop}
    (hp : Measurable fun z : ℝ × ℝ => p z.1 z.2)
    (hq : Measurable fun z : ℝ × ℝ => q z.1 z.2) :
    box w (fun x t => flag (p x t ∨ q x t)) ≤
      box w (fun x t => flag (p x t)) + box w (fun x t => flag (q x t)) := by
  have hi {r : ℝ → ℝ → Prop} (hr : Measurable fun z : ℝ × ℝ => r z.1 z.2) :
      IntervalIntegrable (fun x => ∫ t in (0 : ℝ)..1 / 2, flag (r x t)) volume 0 w :=
    ii_of_bound (measurable_interval _ _ (measurable_flag hr))
      (fun x => abs_interval (fun t => abs_flag (r x t))) _ _
  unfold box
  rw [← intervalIntegral.integral_add (hi hp) (hi hq)]
  apply intervalIntegral.integral_mono_on hw.le (hi (hp.or hq)) ((hi hp).add (hi hq))
  intro x _
  have hp' : Measurable (p x) := hp.comp (measurable_const.prodMk measurable_id)
  have hq' : Measurable (q x) := hq.comp (measurable_const.prodMk measurable_id)
  rw [← intervalIntegral.integral_add (ii_flag hp' _ _) (ii_flag hq' _ _)]
  exact intervalIntegral.integral_mono_on (by norm_num) (ii_flag (hp'.or hq') _ _)
    ((ii_flag hp' _ _).add (ii_flag hq' _ _)) (fun _ _ => flag_or ..)

theorem ii_box_flag (w : ℝ) {p : ℝ → ℝ → ℝ → Prop}
    (hp : Measurable fun z : ℝ × ℝ × ℝ => p z.1 z.2.1 z.2.2) :
    IntervalIntegrable (fun θ => box w (fun x t => flag (p θ x t))) volume 0 turn := by
  apply ii_of_bound _ (fun θ => abs_interval (a := 0) (b := w)
    (fun x => abs_interval (a := 0) (b := 1/2) (fun t => abs_flag (p θ x t))))
  apply measurable_interval
  apply measurable_interval
  exact measurable_flag (hp.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd)))

namespace Wave

variable (W : Wave)

theorem lattice_far (dx dy : ℝ) : LatticeEvent W.w (fun X Y => W.far X Y dx dy) := by
  constructor
  · intro X Y
    simp only [far, localHeight, phase, add_sub_right_comm Y (1 / 2),
      localCoord_periodic (by norm_num : (0 : ℝ) < 1 / 2) _]
  · intro X Y
    have he : phase W.w (X + W.w) (Y + 3 / 4) = phase W.w X Y := by
      unfold phase
      rw [add_div, div_self W.pos.ne', Int.floor_add_one]
      push_cast
      ring
    simp only [far, localHeight, he, localCoord_periodic W.pos X]

theorem registration_lattice (S : Finset ℝ) (θ : ℝ) :
    LatticeEvent W.w (fun X Y => W.registration S X Y θ) := by
  constructor
  · intro X Y
    unfold registration bearingHit
    simp_rw [add_right_comm Y (1 / 2), (W.lattice_far _ _).vertical _ _]
  · intro X Y
    unfold registration bearingHit
    simp_rw [add_right_comm X W.w, add_right_comm Y (3 / 4), (W.lattice_far _ _).across _ _]

theorem registration_periodic (S : Finset ℝ) (X Y : ℝ) :
    Periodic (W.registration S X Y) turn := by
  intro θ
  unfold registration bearingHit turn
  simp_rw [add_right_comm θ (2 * π), cos_add_two_pi, sin_add_two_pi]

theorem alarm_lattice (S : Finset ℝ) (θ : ℝ) :
    LatticeEvent W.w (fun X Y => W.alarm S X Y θ) := by
  constructor
  · intro X Y
    simp only [alarm, (W.registration_lattice S θ).vertical, focus, localHeight, phase,
      add_sub_right_comm Y (1 / 2), localCoord_periodic (by norm_num : (0 : ℝ) < 1 / 2) _]
  · intro X Y
    have he : phase W.w (X + W.w) (Y + 3 / 4) = phase W.w X Y := by
      unfold phase
      rw [add_div, div_self W.pos.ne', Int.floor_add_one]
      push_cast
      ring
    simp only [alarm, (W.registration_lattice S θ).across, focus, localHeight, he,
      localCoord_periodic W.pos X]

theorem alarm_periodic (S : Finset ℝ) (X Y : ℝ) : Periodic (W.alarm S X Y) turn := by
  intro θ
  rw [alarm, alarm, W.registration_periodic S X Y θ]
  simp only [focus, localTest, joint_periodic _ _ _ _ _ θ]

def anchor (S : Finset ℝ) : ℝ := box W.w (fun x t => sweep (W.registration S x t))

def combined (S : Finset ℝ) : ℝ := box W.w (fun x t => sweep (W.alarm S x t))

theorem combined_le (S : Finset ℝ) :
    W.combined S ≤ W.anchor S + box W.w (fun x t => sweep (W.focus S x t)) := by
  rw [combined,anchor, ← box_swap W.pos (W.alarm S) (by fun_prop),
    ← box_swap W.pos (W.registration S) (by fun_prop), ← box_swap W.pos (W.focus S) (by fun_prop)]
  have hi := ii_box_flag (p := fun θ x t => W.registration S x t θ) W.w (by fun_prop)
  have hj := ii_box_flag (p := fun θ x t => W.focus S x t θ) W.w (by fun_prop)
  rw [← intervalIntegral.integral_add hi hj]
  apply intervalIntegral.integral_mono_on turn_pos.le
    (ii_box_flag (p := fun θ x t => W.alarm S x t θ) W.w (by fun_prop)) (hi.add hj)
  intro θ _
  exact box_flag_or W.pos (by fun_prop) (by fun_prop)

theorem seen_mass (S : Finset ℝ) (a b : ℝ → ℝ) :
    mass W.w (fun θ u y => flag (W.seen S (u + a θ) (y + b θ) θ)) ≤
      W.combined S + W.combined (reflected S) := by
  let f (θ u y : ℝ) := W.alarm S u y θ
  let g (θ u y : ℝ) := W.alarm (reflected S) u y (π - θ)
  let k (θ u y : ℝ) := f θ (u + a θ) (y + b θ) ∨ g θ (-(u + a θ)) (y + b θ)
  have he (θ u y : ℝ) : W.seen S (u + a θ) (y + b θ) θ = k θ u y :=
    rfl
  have hx (θ : ℝ) : box W.w (fun u y => flag (k θ u y)) ≤
      box W.w (fun u y => flag (f θ u y)) + box W.w (fun u y => flag (g θ u y)) := by
    rw [← (W.alarm_lattice S θ).move (a θ) (b θ),
      ← (W.alarm_lattice (reflected S) (π - θ)).move_mirror (a θ) (b θ)]
    exact box_flag_or W.pos (by unfold f; fun_prop) (by unfold g; fun_prop)
  have hk (θ : ℝ) :
      box W.w (fun u y => flag (k θ u y)) = box W.w (fun u y => flag (W.seen S u y θ)) := by
    have hl : LatticeEvent W.w (fun u y => W.seen S u y θ) := by
      have hh := W.alarm_lattice (reflected S) (π - θ)
      constructor
      · intro X Y
        simp only [seen, (W.alarm_lattice S θ).vertical X Y, hh.vertical (-X) Y]
      · intro X Y
        have h₁ := hh.across (-(X + W.w)) (Y + 3 / 4)
        rw [show -(X + W.w) + W.w = -X by ring,
          show Y + 3 / 4 + 3 / 4 = Y + 1 / 2 + 1 / 2 + 1 / 2 by ring,
          hh.vertical, hh.vertical, hh.vertical] at h₁
        simp only [seen, (W.alarm_lattice S θ).across X Y, ← h₁]
    simp_rw [← he]
    exact hl.move _ _
  simp_rw [hk] at hx
  have hf := ii_box_flag (p := f) W.w (by unfold f; fun_prop)
  have hg := ii_box_flag (p := g) W.w (by unfold g; fun_prop)
  have hi := intervalIntegral.integral_mono_on turn_pos.le
    (ii_box_flag (p := fun θ u y => W.seen S u y θ) W.w (by fun_prop))
    (hf.add hg) (fun θ _ => hx θ)
  rw [intervalIntegral.integral_add hf hg, box_swap W.pos (W.alarm S) (by fun_prop),
    box_swap W.pos (fun x t θ => W.alarm (reflected S) x t (π - θ)) (by fun_prop)] at hi
  have hz (x t : ℝ) :
      sweep (fun θ => W.alarm (reflected S) x t (π - θ)) =
        sweep (W.alarm (reflected S) x t) := by
    have hp := W.alarm_periodic (reflected S) x t
    rw [← sweep_shift hp π, ← sweep_neg (p := fun θ => W.alarm (reflected S) x t (θ + π))
      (by intro θ; dsimp; rw [add_right_comm, hp])]
    simp only [sub_eq_neg_add]
  simp_rw [hz] at hi
  change (∫ θ in (0 : ℝ)..turn, box W.w
    (fun u y => flag (W.seen S (u + a θ) (y + b θ) θ))) ≤ _
  simp_rw [he, hk]
  exact hi

end Wave
end TruthMines.Results.HadwigerNelson
