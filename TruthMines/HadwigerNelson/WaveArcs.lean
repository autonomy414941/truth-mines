import TruthMines.HadwigerNelson.ArcCoverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Angular obstructions to the two colours of a vertex

The variable `x` measures distance into a column of width `w`, and `t`
is height in a half-unit row. The same-colour neighbour can lie in the
same column or an adjacent column. In the central strip the vertex has
two possible colours. We count only placements where both are blocked.
-/

noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

/-- Conditions necessary for a neighbour at offset `(dx,dy)` to prevent
the choice counted from the left of the column. -/
def Risk (w t x dx dy : ℝ) : Prop :=
  (-dx ≤ x ∧ dx ≤ -(4 / 5) ∧ 0 ≤ t + dy ∧ t + dy ≤ 1 / 2) ∨
  (w - x ≤ dx ∧ (3 / 4 ≤ t + dy ∨ t + dy ≤ -(1 / 4)))

theorem risk_reflect (w t x dx dy : ℝ) :
    Risk w (1 / 2 - t) x dx (-dy) ↔ Risk w t x dx dy := by
  unfold Risk
  constructor <;> rintro (⟨a, b, c, d⟩ | ⟨a, b | b⟩)
  all_goals first
    | exact Or.inl ⟨a, b, by linarith, by linarith⟩
    | exact Or.inr ⟨a, Or.inl (by linarith)⟩
    | exact Or.inr ⟨a, Or.inr (by linarith)⟩

/-- A neighbour obstructs the first choice. -/
def blocked (S : Finset ℝ) (w t x θ : ℝ) : Prop :=
  ∃ φ ∈ S, Risk w t x (cos (θ + φ)) (sin (θ + φ))

/-- The two obstructions in the upper half of the row. The second choice
uses the other column boundary and a row offset by a quarter unit. -/
def locked (S : Finset ℝ) (w t x θ : ℝ) : Prop :=
  blocked S w t x θ ∧ blocked S w (3 / 4 - t) (w - x) (θ - π)

@[fun_prop] theorem measurable_risk {X : Type*} [MeasurableSpace X] {w t x u v : X → ℝ}
    (hw : Measurable w) (ht : Measurable t) (hx : Measurable x)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun i => Risk (w i) (t i) (x i) (u i) (v i)) := by
  unfold Risk
  fun_prop

@[fun_prop] theorem measurable_blocked {X : Type*} [MeasurableSpace X] (S : Finset ℝ)
    {w t x θ : X → ℝ} (hw : Measurable w) (ht : Measurable t)
    (hx : Measurable x) (hθ : Measurable θ) :
    Measurable (fun i => blocked S (w i) (t i) (x i) (θ i)) := by
  unfold blocked
  apply measurable_any
  intro i
  fun_prop

@[fun_prop] theorem measurable_locked {X : Type*} [MeasurableSpace X] (S : Finset ℝ)
    {w t x θ : X → ℝ} (hw : Measurable w) (ht : Measurable t)
    (hx : Measurable x) (hθ : Measurable θ) :
    Measurable (fun i => locked S (w i) (t i) (x i) (θ i)) := by
  unfold locked
  fun_prop

theorem locked_meas (S : Finset ℝ) (w t x : ℝ) : Measurable (locked S w t x) :=
  measurable_locked S measurable_const measurable_const measurable_const measurable_id

theorem blocked_periodic (S : Finset ℝ) (w t x : ℝ) : Periodic (blocked S w t x) turn := by
  intro θ
  unfold blocked turn
  simp_rw [add_right_comm θ (2 * π), cos_add_two_pi, sin_add_two_pi]

theorem locked_periodic (S : Finset ℝ) (w t x : ℝ) : Periodic (locked S w t x) turn := by
  intro θ
  unfold locked
  rw [blocked_periodic S w t x θ, add_sub_right_comm, blocked_periodic S w _ _ (θ - π)]

theorem sweep_locked_symm (S : Finset ℝ) (w t x : ℝ) :
    sweep (locked S w (3 / 4 - t) (w - x)) = sweep (locked S w t x) := by
  rw [← sweep_shift (locked_periodic S w (3 / 4 - t) (w - x)) (-π)]
  apply congrArg sweep
  funext θ
  unfold locked
  have h := blocked_periodic S w t x (θ - π - π)
  rw [show θ - π - π + turn = θ by unfold turn; ring] at h
  rw [← sub_eq_add_neg, sub_sub_cancel, sub_sub_cancel, ← h, and_comm]

/-- Horizontal component of a unit vector with given vertical component. -/
def run (t : ℝ) : ℝ := √(1 - t ^ 2)

theorem run_sq {t : ℝ} (h : t ∈ Icc (-1 : ℝ) 1) : run t ^ 2 = 1 - t ^ 2 := by
  unfold run
  exact Real.sq_sqrt (by nlinarith [h.1, h.2])

theorem run_nonneg (t : ℝ) : 0 ≤ run t := Real.sqrt_nonneg _

theorem run_le_one (t : ℝ) : run t ≤ 1 := by
  unfold run
  exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t])

theorem run_antitone {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : run s ≤ run t := by
  unfold run
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem arccos_run {t : ℝ} (ht : 0 ≤ t) : arccos (run t) = arcsin t := by
  rw [run, ← cos_arcsin]
  exact arccos_cos (arcsin_nonneg.mpr ht) ((arcsin_le_pi_div_two _).trans (by linarith [pi_pos]))

private theorem acute {θ : ℝ} (hx : 0 ≤ cos θ) (hy : 0 ≤ sin θ) :
    ∃ k : ℤ, θ + k * turn = arccos (cos θ) ∧ θ + k * turn = arcsin (sin θ) := by
  have hc : cos (arcsin (sin θ)) = cos θ := by
    rw [cos_arcsin, ← cos_sq', Real.sqrt_sq hx]
  have hs : sin (arcsin (sin θ)) = sin θ := sin_arcsin (neg_one_le_sin _) (sin_le_one _)
  have he : cos (arcsin (sin θ) - θ) = 1 := by
    rw [cos_sub, hc, hs, ← sq, ← sq, cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp he
  have hh : θ + k * turn = arcsin (sin θ) := by unfold turn; linarith
  refine ⟨k, ?_, hh⟩
  rw [hh, ← hc]
  exact (arccos_cos (arcsin_nonneg.mpr hy)
    ((arcsin_le_pi_div_two _).trans (by linarith [pi_pos]))).symm

/-- Three possible intervals in the part of the row relevant to the
first choice. The gate on `w - x` excludes a fourth interval. -/
theorem blocked_arcs {S : Finset ℝ} {w t x θ : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 867 / 1000 ≤ w - x) (h : blocked S w t x θ) :
    (Hit S (π + arccos x) (π + arcsin t) θ ∨
     Hit S (π - arcsin (1 / 2 - t)) (π - arccos x) θ) ∨
     Hit S (arcsin (3 / 4 - t)) (arccos (w - x)) θ := by
  obtain ⟨φ, hφ, h⟩ := h
  let α := θ + φ
  change Risk w t x (cos α) (sin α) at h
  rcases h with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb | hb⟩
  · rcases le_total (sin α) 0 with hs | hs
    · obtain ⟨k, hk, hl⟩ := acute (θ := α - π) (by rw [cos_sub_pi]; linarith)
        (by rw [sin_sub_pi]; linarith)
      rw [cos_sub_pi] at hk
      rw [sin_sub_pi] at hl
      refine Or.inl (Or.inl ⟨φ, hφ, k, ?_, ?_⟩)
      · change _ ≤ α + _
        linarith [arccos_le_arccos ha]
      · change α + _ ≤ _
        linarith [arcsin_le_arcsin (show -sin α ≤ t by linarith)]
    · obtain ⟨k, hk, hl⟩ := acute (θ := π - α) (by rw [cos_pi_sub]; linarith)
        (by rwa [sin_pi_sub])
      rw [cos_pi_sub] at hk
      rw [sin_pi_sub] at hl
      refine Or.inl (Or.inr ⟨φ, hφ, -k, ?_, ?_⟩)
      · change _ ≤ α + _
        push_cast
        linarith [arcsin_le_arcsin (show sin α ≤ 1 / 2 - t by linarith)]
      · change α + _ ≤ _
        push_cast
        linarith [arccos_le_arccos ha]
  · have hs : 3 / 4 - t ≤ sin α := by linarith
    obtain ⟨k, hk, hl⟩ := acute (θ := α) (by linarith) (by linarith)
    exact Or.inr ⟨φ, hφ, k, (arcsin_le_arcsin hs).trans_eq hl.symm,
      hk.trans_le (arccos_le_arccos ha)⟩
  · exfalso
    nlinarith [cos_sq_add_sin_sq α]

theorem Hit.ordered {S : Finset ℝ} {a b θ : ℝ} (h : Hit S a b θ) : a ≤ b := by
  obtain ⟨_, _, _, ha, hb⟩ := h
  exact ha.trans hb

theorem ac_gt_as {t x : ℝ} (ht : 0 ≤ t) (hx : -1 ≤ x) (hxt : x < run t) :
    arcsin t < arccos x := by
  rw [← arccos_run ht]
  exact arccos_lt_arccos hx hxt (run_le_one _)

theorem blocked_short {S : Finset ℝ} {w t x θ : ℝ}
    (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) (hx : -1 ≤ x) (hc : 867 / 1000 ≤ w - x)
    (hxt : x < run t) (h : blocked S w t x θ) :
    Hit S (arcsin (3 / 4 - t)) (arccos (w - x)) θ := by
  have ha := ac_gt_as (by linarith : 0 ≤ t) hx hxt
  rcases blocked_arcs ht ht' hc h with (h | h) | h
  · linarith [h.ordered]
  · linarith [h.ordered, arcsin_le_arcsin (show 1 / 2 - t ≤ t by linarith)]
  · exact h

/-- Signed width of the same-column arc. -/
def span (t x : ℝ) : ℝ := arcsin t - arccos x

/-- Upper bound on the angular obstruction to a single choice, per direction. -/
def price (w t x : ℝ) : ℝ :=
  max (span t x) 0 + max (span (1 / 2 - t) x) 0 +
    max (-span (3 / 4 - t) (w - x)) 0

@[fun_prop] theorem continuous_price (w t : ℝ) : Continuous (price w t) := by
  unfold price span
  fun_prop

theorem price_nonneg (w t x : ℝ) : 0 ≤ price w t x :=
  add_nonneg (add_nonneg (le_max_right ..) (le_max_right ..)) (le_max_right ..)

/-- Time occupied by the joint obstruction at fixed local coordinates. -/
def cost (S : Finset ℝ) (w t x : ℝ) : ℝ := sweep (locked S w t x)

theorem cost_symm (S : Finset ℝ) (w t x : ℝ) :
    cost S w (3 / 4 - t) (w - x) = cost S w t x := sweep_locked_symm S w t x

theorem blocked_three {S : Finset ℝ} {w t x : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 867 / 1000 ≤ w - x) :
    sweep (blocked S w t x) ≤ sweep (Hit S (π + arccos x) (π + arcsin t)) +
      sweep (Hit S (π - arcsin (1 / 2 - t)) (π - arccos x)) +
      sweep (Hit S (arcsin (3 / 4 - t)) (arccos (w - x))) := by
  refine (sweep_mono (measurable_blocked S measurable_const measurable_const measurable_const measurable_id) (((hit_meas ..).or (hit_meas ..)).or (hit_meas ..))
    (fun θ h => blocked_arcs ht ht' hx h)).trans ?_
  exact (sweep_or ((hit_meas ..).or (hit_meas ..)) (hit_meas ..)).trans
    (add_le_add_left (sweep_or (hit_meas ..) (hit_meas ..)) _)

theorem blocked_le {S : Finset ℝ} {w t x : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 867 / 1000 ≤ w - x) :
    sweep (blocked S w t x) ≤ S.card * price w t x := by
  refine (blocked_three ht ht' hx).trans ?_
  unfold price span
  rw [mul_add, mul_add]
  apply add_le_add
  · apply add_le_add
    · simpa only [add_sub_add_left_eq_sub] using sweep_hit_le S (π + arccos x) (π + arcsin t)
    · simpa only [sub_sub_sub_cancel_left] using
        sweep_hit_le S (π - arcsin (1 / 2 - t)) (π - arccos x)
  · rw [neg_sub]
    exact sweep_hit_le ..

theorem cost_blocked (S : Finset ℝ) (w t x : ℝ) :
    cost S w t x ≤ sweep (blocked S w t x) :=
  sweep_mono (locked_meas S w t x) (by fun_prop) (fun _ h => h.1)

theorem cost_le {S : Finset ℝ} {w t x : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 867 / 1000 ≤ w - x) :
    cost S w t x ≤ S.card * price w t x := by
  exact (cost_blocked S w t x).trans (blocked_le ht ht' hx)

theorem cost_save {S : Finset ℝ} {w t x L : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 867 / 1000 ≤ w - x) (hL : L ≤ span t x) :
    cost S w t x ≤ S.card * price w t x - overlap S L := by
  have ha := sweep_hit_save S (a := π + arccos x) (b := π + arcsin t)
    (L := L) (by rwa [add_sub_add_left_eq_sub])
  rw [add_sub_add_left_eq_sub] at ha
  have hb := sweep_hit_le S (π - arcsin (1 / 2 - t)) (π - arccos x)
  rw [sub_sub_sub_cancel_left] at hb
  have hc := sweep_hit_le S (arcsin (3 / 4 - t)) (arccos (w - x))
  have hd := mul_le_mul_of_nonneg_left (le_max_left (arcsin t - arccos x) 0)
    (Nat.cast_nonneg (α := ℝ) S.card)
  refine ((cost_blocked S w t x).trans (blocked_three ht ht' hx)).trans ?_
  unfold price span
  rw [neg_sub]
  linarith

/-- Both same-column arcs disappear before their circular thresholds. -/
theorem locked_short {S : Finset ℝ} {w t x θ : ℝ}
    (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 867 / 1000 ≤ x) (hc : 867 / 1000 ≤ w - x)
    (hxt : x < run t) (hcz : w - x < run (3 / 4 - t)) (h : locked S w t x θ) :
    Hit S (arcsin (3 / 4 - t)) (arccos (w - x)) θ ∧
    Hit S (π + arcsin t) (π + arccos x) θ := by
  refine ⟨blocked_short ht ht' (by linarith) hc hxt h.1, ?_⟩
  have h₂ := blocked_short (by linarith : 1 / 4 ≤ 3 / 4 - t) (by linarith)
    (by linarith : -1 ≤ w - x) (by linarith : 867 / 1000 ≤ w - (w - x)) hcz h.2
  rw [sub_sub_cancel, sub_sub_cancel, sub_eq_add_neg θ, hit_translate, sub_neg_eq_add,
    sub_neg_eq_add, add_comm _ π, add_comm _ π] at h₂
  exact h₂

/-- The gap between the single-choice estimate and the joint obstruction. -/
def saving (S : Finset ℝ) (w t x : ℝ) : ℝ := S.card * price w t x - cost S w t x

theorem saving_nonneg (S : Finset ℝ) {w t x : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hx : 867 / 1000 ≤ w - x) : 0 ≤ saving S w t x :=
  sub_nonneg.mpr (cost_le ht ht' hx)

/-- In this range each choice has only one possible arc. -/
structure Narrow (w t x : ℝ) : Prop where
  low : 1 / 4 ≤ t
  high : t ≤ 1 / 2
  left : 867 / 1000 ≤ x
  right : 867 / 1000 ≤ w - x
  below : x < run t
  before : w - x < run (3 / 4 - t)

/-- Separation of the alternate arcs after aligning the default arcs. -/
def shiftGap (t t' : ℝ) : ℝ :=
  (arcsin t' - arcsin t) + (arcsin (3 / 4 - t) - arcsin (3 / 4 - t'))

theorem shiftGap_flip (t t' : ℝ) : shiftGap (3 / 4 - t') (3 / 4 - t) = shiftGap t t' := by
  unfold shiftGap
  rw [sub_sub_cancel, sub_sub_cancel, add_comm]

theorem paired_saving (S : Finset ℝ) {w t x t' x' m U L : ℝ}
    (h : Narrow w t x) (h' : Narrow w t' x')
    (hm : m ≤ -span (3 / 4 - t) (w - x)) (hm' : m ≤ -span (3 / 4 - t') (w - x'))
    (hU : -span t x ≤ U) (hU' : -span t' x' ≤ U)
    (hg : shiftGap t t' ≤ U) (hL : L ≤ shiftGap t t' + U) :
    S.card * (m + L - 2 * U) - overlap S L ≤ saving S w t x + saving S w t' x' := by
  have ha := ac_gt_as (show 0 ≤ 3 / 4 - t by linarith [h.high])
    (by linarith [h.right] : -1 ≤ w - x) h.before
  have hb := ac_gt_as (show 0 ≤ t by linarith [h.low])
    (by linarith [h.left] : -1 ≤ x) h.below
  unfold span at hU hU' hm hm'
  unfold shiftGap at hg hL
  have hp := paired_sweep S (locked_meas S w t x) (locked_meas S w t' x')
    (locked_periodic S w t x) (locked_periodic S w t' x')
    (fun θ => locked_short h.low h.high h.left h.right h.below h.before)
    (fun θ => locked_short h'.low h'.high h'.left h'.right h'.below h'.before)
    (U := U) (L := L) ha.le (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have he (y z : ℝ) : -span (3 / 4 - y) (w - z) ≤ price w y z :=
    (le_max_left ..).trans (le_add_of_nonneg_left (add_nonneg (le_max_right ..) (le_max_right ..)))
  have he₁ := he t x
  have he₂ := he t' x'
  unfold span at he₁ he₂
  have hf : max (arccos (w - x) - arcsin (3 / 4 - t))
      (arccos (w - x') - arcsin (3 / 4 - t')) + m ≤ price w t x + price w t' x' := by
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)
  unfold saving cost
  linarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) S.card)]

end TruthMines.HadwigerNelson
