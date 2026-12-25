module

public import TruthMines.Results.HadwigerNelson.AnchorPrice

/-!
# The cost of the two kinds of obstruction

Integrate the single-bearing charge for events sent to the other
endpoint and the joint test for events retained here. The reflection
sending height `t` to `1/2-t` reverses the star. The two orientations
therefore share the same upper-half calculation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson.Wave

variable (W : Wave) (S : Finset ℝ)

def retained (t : ℝ) : ℝ := ∫ x in (0:ℝ)..W.w, sweep (W.localTest S t x)

def ledger (t : ℝ) : ℝ := S.card * W.charge t + W.retained S t

def row (t : ℝ) : ℝ := W.ledger S t + W.ledger S (3/4-t)

def sector : ℝ := ∫ t in (1/4:ℝ)..3/8, W.row S t

theorem ii_localTest (t a b : ℝ) :
    IntervalIntegrable (fun x => sweep (W.localTest S t x)) volume a b := by
  refine ii_of_bound ?_ (fun _ => abs_sweep _) _ _
  unfold sweep
  apply measurable_interval
  fun_prop

@[fun_prop] theorem measurable_retained {ι : Type*} [MeasurableSpace ι] {t : ι → ℝ}
    (ht : Measurable t) : Measurable fun i => W.retained S (t i) := by
  unfold retained sweep
  apply measurable_interval
  apply measurable_interval
  fun_prop

theorem ii_retained {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (fun t => W.retained S (f t)) volume a b :=
  ii_of_bound (W.measurable_retained S hf) (fun _ => abs_interval (fun _ => abs_sweep _)) _ _

theorem ii_ledger {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (fun t => W.ledger S (f t)) volume a b := by
  have hc : IntervalIntegrable (fun t => W.charge (f t)) volume a b :=
    ii_of_bound (W.measurable_charge hf) (fun _ => abs_interval (W.fee_bound _)) _ _
  exact (hc.const_mul _).add (W.ii_retained S hf _ _)

theorem ii_row {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (fun t => W.row S (f t)) volume a b :=
  (W.ii_ledger S hf a b).add (W.ii_ledger S (measurable_const.sub hf) a b)

theorem ledger_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    W.ledger S t = ∫ x in W.w-1..W.r t, cost S W.w t (W.r t) x := by
  let f := fun x => S.card * W.fee t x + sweep (W.localTest S t x)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    ((W.ii_fee t _ _).const_mul _).add (W.ii_localTest S t _ _)
  have h : W.ledger S t = ∫ x in (0:ℝ)..W.w, f x := by
    unfold ledger charge f
    rw [intervalIntegral.integral_add ((W.ii_fee t _ _).const_mul _) (W.ii_localTest S t _ _),
      intervalIntegral.integral_const_mul]
    rfl
  have hz : (∫ x in (0:ℝ)..W.w-1, f x) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := W.w-1) (E := ℝ) (μ := volume))
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le (by linarith [W.width] : 0 ≤ W.w-1)]
    intro x hx
    simp [f,fee,guard,localTest,sweep,show ¬W.w ≤ x+1 by linarith [hx.2]]
  have hz' : (∫ x in W.r t..W.w, f x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := W.r t) (b := W.w) (E := ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le (by linarith [W.width, (W.side t ht).2] : W.r t ≤ W.w)]
    intro x hx
    simp [f,fee,guard,localTest,sweep,not_le.mpr hx.1]
  rw [h, ← intervalIntegral.integral_add_adjacent_intervals (hi _ (W.w-1)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (W.w-1) (W.r t)) (hi _ _),
    hz,hz',zero_add,add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (W.side t ht).1]
  intro x hx
  simp only [f,fee,guard,localTest,hx.1,hx.2,true_and,cost,sent,sweep]

theorem retained_box :
    box W.w (fun x t => sweep (W.focus S x t)) = ∫ t in (0:ℝ)..1/2, W.retained S t := by
  have hv (x : ℝ) :
      (∫ y in (0:ℝ)..1/2, sweep (W.focus S x y)) =
      ∫ t in (0:ℝ)..1/2, sweep (W.localTest S t (localCoord W.w (x+0))) := by
    unfold focus localHeight phase
    rw [add_zero]
    simp_rw [sub_eq_add_neg]
    exact integral_localCoord (by norm_num : (0:ℝ) < 1/2)
      (fun t => sweep (W.localTest S t (localCoord W.w x))) _
  unfold box
  simp_rw [hv]
  rw [integral_localCoord W.pos (fun x => ∫ t in (0:ℝ)..1/2, sweep (W.localTest S t x))]
  exact swap_intervals W.pos.le (by norm_num) (by unfold sweep; apply measurable_interval; fun_prop)
    (fun _ _ => abs_sweep _)

theorem ledger_mirror {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/4) :
    W.ledger S t = W.ledger (reflected S) (1/2-t) := by
  have hh : t ∈ Icc (0:ℝ) (1/2) := ⟨ht,by linarith⟩
  have hs (x : ℝ) : sweep (W.localTest S t x) =
      sweep (W.localTest (reflected S) (1/2-t) x) := by
    have hp : Periodic (W.localTest (reflected S) (1/2-t) x) turn := by
      intro θ
      simp only [localTest,joint_periodic _ _ _ _ _ θ]
    rw [← sweep_neg hp]
    simp only [sweep,localTest, W.even t hh, joint_reflect S ht']
  unfold ledger charge retained
  simp_rw [card_reflected, W.fee_mirror hh, hs]

theorem sector_eq :
    W.sector S = ∫ t in (1/4:ℝ)..1/2, W.ledger S t := by
  have he := intervalIntegral.integral_comp_sub_left (a := 1/4) (b := 3/8) (W.ledger S) (3/4)
  rw [show (3/4:ℝ)-3/8=3/8 by norm_num, show (3/4:ℝ)-1/4=1/2 by norm_num] at he
  have hi : ∀ a b, IntervalIntegrable (W.ledger S) volume a b := W.ii_ledger S measurable_id
  unfold sector row
  rw [intervalIntegral.integral_add (hi _ _) (W.ii_ledger S (f := fun t => 3/4-t) (by fun_prop) _ _),
    he, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem overall :
    W.combined S ≤ W.anchor S + W.sector S + W.sector (reflected S) - 2*S.card*W.principal := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/4)
    (W.ledger (reflected S)) (1/2)
  rw [show (1/2:ℝ)-1/4=1/4 by norm_num,sub_zero] at he
  have hf : (∫ t in (0:ℝ)..1/4, W.ledger S t) = W.sector (reflected S) := by
    rw [W.sector_eq, ← he]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt (by norm_num : (0:ℝ) < 1/4)]
    intro t ht
    exact W.ledger_mirror S ht.1.le ht.2
  have hg : (∫ t in (0:ℝ)..1/2, W.ledger S t) = W.sector (reflected S) + W.sector S := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (W.ii_ledger S (f := fun t => t) measurable_id 0 (1/4))
      (W.ii_ledger S (f := fun t => t) measurable_id _ _)]
    exact congrArg₂ (·+·) hf (W.sector_eq S).symm
  unfold ledger at hg
  rw [intervalIntegral.integral_add ((W.ii_charge _ _).const_mul _)
    (W.ii_retained S (f := fun t => t) measurable_id _ _), intervalIntegral.integral_const_mul, W.charge_fold] at hg
  have hb := W.combined_le S
  rw [W.retained_box] at hb
  linarith

end TruthMines.Results.HadwigerNelson.Wave
