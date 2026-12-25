module

public import TruthMines.Results.HadwigerNelson.OverlapSupport
public import TruthMines.Results.HadwigerNelson.Placement

/-!
# Sweeping the separation of two arcs

At a fixed offset into the first arc, count its directions for which
*all* directions miss the second arc. Integrating this count gives a
discount on the ordinary union bound. Conversely its integral over
any interval of separations can be bounded below using just the
coverage of that interval and the length of the second arc.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

/-- Count a direction only if the translated direction set misses the target. -/
def misses (S : Finset ℝ) (B u : ℝ) : ℝ :=
  ∑ φ ∈ S, flag (¬ Hit S 0 B (u - φ))

@[fun_prop] theorem measurable_misses {X : Type*} [MeasurableSpace X] (S : Finset ℝ)
    {B u : X → ℝ} (hB : Measurable B) (hu : Measurable u) :
    Measurable fun x => misses S (B x) (u x) := by
  unfold misses
  apply Finset.measurable_fun_sum
  intro i _
  fun_prop

theorem misses_nonneg (S : Finset ℝ) (B u : ℝ) : 0 ≤ misses S B u :=
  Finset.sum_nonneg fun _ _ => flag_nonneg _

theorem abs_misses (S : Finset ℝ) (B u : ℝ) : |misses S B u| ≤ S.card := by
  rw [abs_of_nonneg (misses_nonneg ..)]
  exact (Finset.sum_le_sum (s := S) (fun φ _ => flag_le_one (¬ Hit S 0 B (u - φ)))).trans_eq
    (by simp)

theorem misses_anti (S : Finset ℝ) {B C : ℝ} (h : B ≤ C) (u : ℝ) :
    misses S C u ≤ misses S B u := by
  apply Finset.sum_le_sum
  intro _ _
  exact flag_mono (fun hn hb => hn (hb.sub le_rfl h))

theorem ii_misses (S : Finset ℝ) (B D a b : ℝ) :
    IntervalIntegrable (fun v => misses S B (v - D)) volume a b :=
  ii_of_bound (by fun_prop) (fun _ => abs_misses ..) _ _

/-- Discount for a first arc of length `a` with a second arc of length
`B` starting `D` radians later. -/
def cleared (S : Finset ℝ) (D B a : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..a, misses S B (v - D)

theorem cleared_mono (S : Finset ℝ) (D B : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cleared S D B a ≤ cleared S D B b :=
  intervalIntegral.integral_mono_interval le_rfl ha hab
    (Filter.Eventually.of_forall fun _ => misses_nonneg ..) (ii_misses ..)

private theorem clipped_sweep {q : ℝ → Prop} (hq : Measurable q) (pq : Periodic q turn)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ turn) (φ : ℝ) :
    sweep (fun θ => InArc 0 a (θ + φ) ∧ q θ) =
      ∫ v in (0 : ℝ)..a, flag (q (v - φ)) := by
  have hp : Periodic (fun θ => InArc 0 a (θ + φ) ∧ q θ) turn := by
    intro θ
    dsimp
    rw [add_right_comm, arc_periodic 0 a _, pq θ]
  rw [← sweep_shift hp (-φ)]
  simp only [sub_add_cancel, ← sub_eq_add_neg]
  have hi := ii_flag (p := fun θ => InArc 0 a θ ∧ q (θ - φ)) (by fun_prop)
  unfold sweep
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a turn)]
  have he : (∫ θ in a..turn, flag (InArc 0 a θ ∧ q (θ - φ))) = 0 := by
    refine (intervalIntegral.integral_congr_uIoo (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    rw [uIoo_of_le ha']
    rintro θ ⟨hl, hr⟩
    apply flag_of_false
    rintro ⟨⟨k, hk, hk'⟩, _⟩
    rcases le_or_gt 0 k with h | h
    · linarith [mul_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast h) turn_pos.le]
    · have h₁ : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_right h₁ turn_pos.le]
  rw [he, add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha]
  intro θ hθ
  have ht : InArc 0 a θ := ⟨0, by simpa using hθ⟩
  simp only [ht, true_and]

private theorem sweep_hit_and (S : Finset ℝ) (a : ℝ) {q : ℝ → Prop} (hq : Measurable q) :
    sweep (fun θ => Hit S 0 a θ ∧ q θ) ≤
      ∑ φ ∈ S, sweep (fun θ => InArc 0 a (θ + φ) ∧ q θ) := by
  induction S using Finset.induction_on with
  | empty => simp [sweep, Hit]
  | @insert φ S hφ ih =>
    simp only [Finset.sum_insert hφ]
    have he : (fun θ => Hit (insert φ S) 0 a θ ∧ q θ) =
        (fun θ => InArc 0 a (θ + φ) ∧ q θ ∨ Hit S 0 a θ ∧ q θ) := by
      ext θ
      simp only [Hit, Finset.exists_mem_insert, or_and_right]
    rw [he]
    exact (sweep_or (by fun_prop) ((hit_meas ..).and hq)).trans (add_le_add_right ih _)

theorem sweep_split {p q : ℝ → Prop} (hp : Measurable p) (hq : Measurable q) :
    sweep (fun θ => p θ ∧ q θ) + sweep (fun θ => p θ ∧ ¬ q θ) = sweep p := by
  unfold sweep
  rw [← intervalIntegral.integral_add (ii_flag (hp.and hq) _ _) (ii_flag (hp.and hq.not) _ _)]
  apply intervalIntegral.integral_congr
  intro θ _
  by_cases h : q θ <;> simp [h]

private theorem cleared_eq (S : Finset ℝ) (D B : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ turn) :
    cleared S D B a =
      ∑ φ ∈ S, sweep (fun θ => InArc 0 a (θ + φ) ∧ ¬ Hit S D (D + B) θ) := by
  unfold cleared misses
  rw [intervalIntegral.integral_finsetSum (fun _ _ => ii_flag (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro φ _
  rw [clipped_sweep (hit_meas ..).not (fun θ => congrArg Not (hit_periodic S D (D+B) θ)) ha ha']
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [sub_right_comm v D φ, sub_eq_add_neg _ D, hit_translate]
  simp [add_comm B D]


/-- Simultaneous hits pay the first arc's cost only for rays that are not cleared. -/
theorem sweep_both (S : Finset ℝ) {a b c d : ℝ} (hab : a ≤ b) (ht : b - a ≤ turn) :
    sweep (fun θ => Hit S a b θ ∧ Hit S c d θ) + cleared S (c-a) (d-c) (b-a) ≤
      S.card * (b-a) := by
  have hp : Periodic (fun θ => Hit S a b θ ∧ Hit S c d θ) turn :=
    fun θ => by simp only [hit_periodic S a b θ, hit_periodic S c d θ]
  rw [← sweep_shift hp a, cleared_eq S _ _ (sub_nonneg.mpr hab) ht,
    show c - a + (d - c) = d - a by ring]
  simp_rw [hit_translate, sub_self]
  refine (add_le_add_left (sweep_hit_and S (b-a) (hit_meas ..)) _).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _φ ∈ S, (b-a) := by
      apply Finset.sum_congr rfl
      intro φ _
      rw [sweep_split (by fun_prop) (hit_meas ..), sweep_shift (arc_periodic 0 (b-a)) φ,
        sweep_arc (sub_nonneg.mpr hab) (by rwa [sub_zero]), sub_zero]
    _ = _ := by simp [mul_sub]

/-- Ignore multiplicity in a window of first directions whose target is missed. -/
theorem avoiding_le (S : Finset ℝ) (r B : ℝ) {a b : ℝ}
    (hab : a ≤ b) (ht : b - a ≤ turn) :
    sweep (fun θ => Hit S a b θ ∧ ¬ Hit S r (r+B) θ) ≤
      ∫ u in (a-r)..(b-r), misses S B u := by
  have hp : Periodic (fun θ => Hit S a b θ ∧ ¬ Hit S r (r+B) θ) turn :=
    fun θ => by simp only [hit_periodic S a b θ, hit_periodic S r (r+B) θ]
  have he : cleared S (r-a) B (b-a) = ∫ u in (a-r)..(b-r), misses S B u := by
    unfold cleared
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, neg_sub,
      show b-a-(r-a) = b-r by ring]
  rw [← sweep_shift hp a, ← he, cleared_eq S _ _ (sub_nonneg.mpr hab) ht,
    show r-a+B = r+B-a by ring]
  simp_rw [hit_translate, sub_self]
  exact sweep_hit_and S (b-a) (hit_meas ..).not

end TruthMines.Results.HadwigerNelson
