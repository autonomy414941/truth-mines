module

public import TruthMines.Results.HadwigerNelson.AnchorMass

/-!
# Comparing registration with its multiplicity

The count with multiplicity factors into the degree and the cost of a
single direction. All dependence on the cut in this cost can be bounded
using the same row estimate as in the two-choice calculation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson.Wave

variable (W : Wave)

def fee (t x : ℝ) : ℝ := sweep (fun θ => W.guard t x (cos θ) (sin θ))

def charge (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..W.w, W.fee t x

def bill (t : ℝ) : ℝ := W.charge t + W.charge (3 / 4 - t)

def principal : ℝ := ∫ t in (1 / 4 : ℝ)..3 / 8, W.bill t

theorem fee_bound (t x : ℝ) : |W.fee t x| ≤ turn := abs_sweep _

@[fun_prop] theorem measurable_fee {ι : Type*} [MeasurableSpace ι] {t x : ι → ℝ}
    (ht : Measurable t) (hx : Measurable x) : Measurable fun i => W.fee (t i) (x i) := by
  unfold fee sweep
  apply measurable_interval
  fun_prop

theorem ii_fee (t a b : ℝ) : IntervalIntegrable (W.fee t) volume a b :=
  ii_of_bound (by fun_prop) (W.fee_bound t) _ _

@[fun_prop] theorem measurable_charge {ι : Type*} [MeasurableSpace ι] {t : ι → ℝ}
    (ht : Measurable t) : Measurable fun i => W.charge (t i) := by
  unfold charge
  apply measurable_interval
  fun_prop

theorem ii_charge (a b : ℝ) : IntervalIntegrable W.charge volume a b :=
  ii_of_bound (W.measurable_charge measurable_id) (fun t => abs_interval (W.fee_bound t)) _ _

theorem fee_mirror {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (x : ℝ) :
    W.fee (1 / 2 - t) x = W.fee t x := by
  have hp : Periodic (fun θ => W.guard (1 / 2 - t) x (cos θ) (sin θ)) turn := by
    intro θ
    simp only [turn, cos_add_two_pi, sin_add_two_pi]
  unfold fee
  rw [← sweep_neg hp]
  simp only [cos_neg, sin_neg, guard, W.even t ht, risk_reflect, transfer_mirror]

theorem charge_fold : (∫ t in (0 : ℝ)..1 / 2, W.charge t) = 2 * W.principal := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 4) W.charge (1 / 2)
  rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, sub_zero] at he
  have hf : (∫ t in (0 : ℝ)..1 / 4, W.charge t) = ∫ t in (1 / 4 : ℝ)..1 / 2, W.charge t := by
    rw [← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    intro t ht
    unfold charge
    simp_rw [W.fee_mirror (show t ∈ Icc (0 : ℝ) (1 / 2) from ⟨ht.1, by linarith [ht.2]⟩)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (W.ii_charge 0 (1 / 4)) (W.ii_charge _ _),
    hf, ← two_mul]
  congr 1
  have hg := intervalIntegral.integral_comp_sub_left (a := 1 / 4) (b := 3 / 8) W.charge (3 / 4)
  rw [show (3 / 4 : ℝ) - 3 / 8 = 3 / 8 by norm_num,
    show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num] at hg
  have hi := (W.ii_charge (3/4 - 1/4) (3/4 - 3/8)).comp_sub_left (3/4)
  simp only [sub_sub_cancel] at hi
  unfold principal bill
  rw [intervalIntegral.integral_add (W.ii_charge _ _) hi, hg,
    intervalIntegral.integral_add_adjacent_intervals (W.ii_charge _ _) (W.ii_charge _ _)]


theorem guard_box (θ : ℝ) :
    box W.w (fun x t => flag (W.bearingHit x t θ)) =
      ∫ t in (0 : ℝ)..1 / 2, ∫ x in (0 : ℝ)..W.w, flag (W.guard t x (-cos θ) (-sin θ)) := by
  unfold box bearingHit
  rw [(W.lattice_far (-cos θ) (-sin θ)).move]
  have he (x : ℝ) :
      (∫ y in (0 : ℝ)..1 / 2, flag (W.far x y (-cos θ) (-sin θ))) =
        ∫ t in (0 : ℝ)..1 / 2, flag (W.guard t (localCoord W.w (x + 0)) (-cos θ) (-sin θ)) := by
    unfold far localHeight phase
    rw [add_zero]
    simp_rw [sub_eq_add_neg]
    exact integral_localCoord (by norm_num : (0 : ℝ) < 1 / 2)
      (fun t => flag (W.guard t (localCoord W.w x) (-cos θ) (-sin θ))) _
  unfold box
  simp_rw [he]
  rw [integral_localCoord W.pos (fun x => ∫ t in (0 : ℝ)..1 / 2,
    flag (W.guard t x (-cos θ) (-sin θ)))]
  exact swap_intervals W.pos.le (by norm_num) (by fun_prop) (fun _ _ => abs_flag _)

/-- The expected number of registrations from a single direction. -/
theorem one_bearing :
    box W.w (fun x t => sweep (W.bearingHit x t)) = 2 * W.principal := by
  rw [← box_swap W.pos _ (by fun_prop), ← W.charge_fold]
  simp_rw [W.guard_box]
  rw [swap_intervals (f := fun θ t => ∫ x in (0 : ℝ)..W.w, flag (W.guard t x (-cos θ) (-sin θ)))
    turn_pos.le (by norm_num) (by apply measurable_interval; fun_prop)
    (fun _ _ => abs_interval (fun _ => abs_flag _))]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [swap_intervals (f := fun θ x => flag (W.guard t x (-cos θ) (-sin θ))) turn_pos.le W.pos.le
    (by fun_prop) (fun _ _ => abs_flag _)]
  apply intervalIntegral.integral_congr
  intro x _
  have hp : Periodic (fun θ => W.guard t x (cos θ) (sin θ)) turn := by
    intro θ
    simp only [turn, cos_add_two_pi, sin_add_two_pi]
  unfold fee
  rw [← sweep_shift hp π]
  simp only [cos_add_pi, sin_add_pi, sweep]

/-- Difference between counting each direction and registering only once. -/
def discount (S : Finset ℝ) (x t : ℝ) : ℝ :=
  S.card * sweep (W.bearingHit x t) - sweep (W.registration S x t)

theorem discount_eq (S : Finset ℝ) :
    box W.w (W.discount S) = 2 * S.card * W.principal - W.anchor S := by
  have hi {p : ℝ → ℝ → ℝ → Prop} (hp : Measurable fun z : ℝ × ℝ × ℝ => p z.1 z.2.1 z.2.2)
      (x : ℝ) (a b : ℝ) : IntervalIntegrable (fun t => sweep (p x t)) volume a b := by
    unfold sweep
    refine ii_of_bound ?_ (fun _ => abs_sweep _) _ _
    apply measurable_interval
    exact measurable_flag (hp.comp (measurable_const.prodMk measurable_id))
  have hj {p : ℝ → ℝ → ℝ → Prop} (hp : Measurable fun z : ℝ × ℝ × ℝ => p z.1 z.2.1 z.2.2) :
      IntervalIntegrable (fun x => ∫ t in (0 : ℝ)..1 / 2, sweep (p x t)) volume 0 W.w := by
    refine ii_of_bound ?_ (fun x => abs_interval (fun t => abs_sweep (p x t))) _ _
    unfold sweep
    apply measurable_interval
    apply measurable_interval
    exact measurable_flag (hp.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  have hb : Measurable fun z : ℝ × ℝ × ℝ => W.bearingHit z.1 z.2.1 z.2.2 := by fun_prop
  have hr : Measurable fun z : ℝ × ℝ × ℝ => W.registration S z.1 z.2.1 z.2.2 := by fun_prop
  rw [show 2 * (S.card : ℝ) * W.principal = S.card * (2 * W.principal) by ring, ← W.one_bearing]
  unfold anchor box discount
  simp_rw [intervalIntegral.integral_sub ((hi hb _ _ _).const_mul _) (hi hr _ _ _),
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub ((hj hb).const_mul _) (hj hr), intervalIntegral.integral_const_mul]

end TruthMines.Results.HadwigerNelson.Wave
