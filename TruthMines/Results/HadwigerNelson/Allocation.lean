module

public import TruthMines.Results.HadwigerNelson.Placement
public import TruthMines.Results.HadwigerNelson.ArcExcess

/-!
# Allocating each obstruction to one endpoint

For a same-column conflict use the obstructed vertex at heights between
one eighth and three eighths, and the other endpoint elsewhere. For an
across-column conflict the distance from the cut to the obstructed vertex
and the distance from the seam to the other vertex sum to `r + dx - w`.
Use the former vertex for the first three fifths of this interval and
the latter for the last two fifths. The two parts can exploit different
multiplicities in the very same placement.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

def offsetRow (t : ℝ) : ℝ := if 1 / 4 ≤ t then t - 1 / 4 else t + 1 / 4

def transfer (w t r x dx : ℝ) : Prop :=
  if dx < 0 then t < 1 / 8 ∨ 3 / 8 < t else 3 * (r + dx - w) ≤ 5 * (r - x)

theorem transfer_mirror (w t r x dx : ℝ) :
    transfer w (1/2-t) r x dx ↔ transfer w t r x dx := by
  unfold transfer
  split
  · constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
  · rfl

/-- Count a default obstruction here only when the alternative is blocked too. -/
def joint (S : Finset ℝ) (w t r x θ : ℝ) : Prop :=
  (∃ φ ∈ S, Risk w t x (cos (θ + φ)) (sin (θ + φ)) ∧ ¬transfer w t r x (cos (θ + φ))) ∧
  ∃ ψ ∈ S, Risk w (offsetRow t) (w - x) (-cos (θ + ψ)) (sin (θ + ψ))

def sent (w t r x θ : ℝ) : Prop :=
  Risk w t x (cos θ) (sin θ) ∧ transfer w t r x (cos θ)

@[fun_prop] theorem measurable_transfer {ι : Type*} [MeasurableSpace ι] {w t r x dx : ι → ℝ}
    (hw : Measurable w) (ht : Measurable t) (hr : Measurable r)
    (hx : Measurable x) (hdx : Measurable dx) :
    Measurable (fun i => transfer (w i) (t i) (r i) (x i) (dx i)) := by
  unfold transfer
  exact Measurable.ite (measurableSet_lt hdx measurable_const) (by fun_prop) (by fun_prop)

@[fun_prop] theorem measurable_joint {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {w t r x θ : ι → ℝ} (hw : Measurable w) (ht : Measurable t)
    (hr : Measurable r) (hx : Measurable x) (hθ : Measurable θ) :
    Measurable (fun i => joint S (w i) (t i) (r i) (x i) (θ i)) := by
  have hm : Measurable (fun i => offsetRow (t i)) :=
    Measurable.ite (measurableSet_le measurable_const ht) (by fun_prop) (by fun_prop)
  unfold joint
  apply Measurable.and <;> apply measurable_any <;> intro i <;> fun_prop

@[fun_prop] theorem measurable_sent {ι : Type*} [MeasurableSpace ι]
    {w t r x θ : ι → ℝ} (hw : Measurable w) (ht : Measurable t)
    (hr : Measurable r) (hx : Measurable x) (hθ : Measurable θ) :
    Measurable (fun i => sent (w i) (t i) (r i) (x i) (θ i)) := by
  unfold sent
  fun_prop

theorem joint_periodic (S : Finset ℝ) (w t r x : ℝ) : Periodic (joint S w t r x) turn := by
  intro θ
  unfold joint turn
  simp_rw [add_right_comm θ (2 * π), cos_add_two_pi, sin_add_two_pi]

theorem joint_reflect (S : Finset ℝ) {t : ℝ} (ht : t < 1/4) (w r x θ : ℝ) :
    joint (reflected S) w (1/2-t) r x (-θ) ↔ joint S w t r x θ := by
  have h : offsetRow (1/2-t) = 1/2 - offsetRow t := by
    rw [offsetRow, offsetRow, ite_eq_right (not_le.mpr ht),
      ite_eq_left (by linarith : 1/4 ≤ 1/2-t)]
    ring
  simp only [joint, reflected, Finset.exists_mem_image, ← neg_add, sin_neg, cos_neg,
    transfer_mirror, h, risk_reflect]

theorem joint_locked {S : Finset ℝ} {w t r x θ : ℝ} (ht : 1/4 ≤ t)
    (h : joint S w t r x θ) : locked S w t x θ := by
  obtain ⟨⟨φ,hφ,hp,_⟩, ψ,hψ,hq⟩ := h
  refine ⟨⟨φ,hφ,hp⟩, ψ,hψ, ?_⟩
  rw [sub_add_eq_add_sub, cos_sub_pi, sin_sub_pi,
    show 3/4-t = 1/2 - offsetRow t by rw [offsetRow, ite_eq_left ht]; ring, risk_reflect]
  exact hq

/-- Transferred events are counted here with multiplicity. Their excess
is subtracted later, at the other end of the edge. -/
def cost (S : Finset ℝ) (w t r x : ℝ) : ℝ :=
  S.card * sweep (sent w t r x) + sweep (joint S w t r x)

def saving (S : Finset ℝ) (w t r x : ℝ) : ℝ := S.card * price w t x - cost S w t r x

theorem ii_cost (S : Finset ℝ) (w t r a b : ℝ) :
    IntervalIntegrable (cost S w t r) volume a b := by
  have h {p : ℝ → ℝ → Prop} (hp : Measurable fun z : ℝ × ℝ => p z.1 z.2) :
      IntervalIntegrable (fun x => sweep (p x)) volume a b := by
    unfold sweep
    exact ii_of_bound (measurable_interval _ _ (measurable_flag hp)) (fun _ => abs_sweep _) _ _
  exact ((h (p := sent w t r) (by fun_prop)).const_mul _).add (h (p := joint S w t r) (by fun_prop))

theorem saving_nonneg (S : Finset ℝ) (r : ℝ) {w t x : ℝ} (ht : 1/4 ≤ t) (ht' : t ≤ 1/2)
    (hx : 867/1000 ≤ w-x) : 0 ≤ saving S w t r x := by
  let p := fun θ => Risk w t x (cos θ) (sin θ) ∧ ¬transfer w t r x (cos θ)
  have hp : Measurable p := by unfold p; fun_prop
  have hs : Measurable (sent w t r x) := by fun_prop
  have pp : Periodic p turn := by
    intro θ
    simp only [p, turn, cos_add_two_pi, sin_add_two_pi]
  have hj : sweep (joint S w t r x) ≤ sweep (meets S p) :=
    sweep_mono (by fun_prop) (meets_meas _ hp) (fun _ h => h.1)
  have hu : (fun θ => sent w t r x θ ∨ p θ) = blocked {0} w t x := by
    ext θ
    simp only [sent, p, blocked, Finset.mem_singleton, exists_eq_left, add_zero]
    by_cases h : transfer w t r x (cos θ) <;> simp [h]
  have ha := sweep_union_inter hs hp
  rw [hu] at ha
  have hb : sweep (blocked {0} w t x) ≤ price w t x := by
    simpa using blocked_le (S := {0}) ht ht' hx
  have hf : (fun θ => sent w t r x θ ∧ p θ) = fun _ => False := by
    ext θ
    exact iff_false_intro fun h => h.2.2 h.1.2
  rw [hf, show sweep (fun _ => False) = 0 by simp [sweep], add_zero] at ha
  have he := excess_nonneg S hp pp
  unfold excess at he
  unfold saving cost
  linarith [mul_le_mul_of_nonneg_left (ha.symm.trans_le hb) (Nat.cast_nonneg (α := ℝ) S.card)]

end TruthMines.Results.HadwigerNelson
