import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Coverage of arcs by the directions at a vertex

We use unnormalised angular measure throughout. An arc of length `L` can
be hit by one of `d` directions for at most `d * L` radians of rotations.
The difference is the overlap. We retain this quantity when comparing
the obstructions to two possible colours in two different placements.
-/

noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_of_true {p : Prop} (hp : p) : flag p = 1 := ite_eq_left hp
@[simp] theorem flag_of_false {p : Prop} (hp : ¬ p) : flag p = 0 := ite_eq_right hp

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
theorem flag_le_one (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_of_true hp, flag_of_true (h hp)]
  · rw [flag_of_false hp]; exact flag_nonneg _

theorem flag_or (p q : Prop) : flag (p ∨ q) ≤ flag p + flag q := by
  by_cases hp : p
  · exact (flag_le_one _).trans (by rw [flag_of_true hp]; exact le_add_of_nonneg_right (flag_nonneg _))
  · simp [hp]

@[fun_prop] theorem measurable_flag {X : Type*} [MeasurableSpace X] {p : X → Prop}
    (hp : Measurable p) : Measurable fun x => flag (p x) :=
  Measurable.ite hp.setOf measurable_const measurable_const

theorem measurable_any {X ι : Type*} [MeasurableSpace X] (s : Finset ι) {p : ι → X → Prop}
    (hp : ∀ i, Measurable (p i)) : Measurable fun x => ∃ i ∈ s, p i x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, false_and, exists_false]; exact measurable_const
  | @insert a s _ ih =>
    simp only [Finset.exists_mem_insert]
    exact (hp a).or ih

theorem ii_of_bound {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using (h x).trans (le_abs_self M))

theorem ii_flag {p : ℝ → Prop} (hp : Measurable p) (a b : ℝ) :
    IntervalIntegrable (fun x => flag (p x)) volume a b :=
  ii_of_bound (measurable_flag hp) (fun x => by
    rw [abs_of_nonneg (flag_nonneg _)]; exact flag_le_one _) a b

def turn : ℝ := 2 * π

theorem turn_pos : 0 < turn := by unfold turn; positivity

theorem integral_translate {T : ℝ} {f : ℝ → ℝ} (hp : Periodic f T) (c : ℝ) :
    (∫ x in (0 : ℝ)..T, f (x + c)) = ∫ x in (0 : ℝ)..T, f x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T c]
  simpa only [zero_add] using hp.intervalIntegral_add_eq c 0

/-- Radians of rotations for which an event occurs. -/
def sweep (p : ℝ → Prop) : ℝ := ∫ θ in (0 : ℝ)..turn, flag (p θ)

theorem sweep_mono {p q : ℝ → Prop} (hp : Measurable p) (hq : Measurable q)
    (h : ∀ θ, p θ → q θ) : sweep p ≤ sweep q :=
  intervalIntegral.integral_mono_on turn_pos.le (ii_flag hp _ _) (ii_flag hq _ _)
    (fun θ _ => flag_mono (h θ))

theorem sweep_shift {p : ℝ → Prop} (hp : Periodic p turn) (c : ℝ) :
    sweep (fun θ => p (θ + c)) = sweep p :=
  integral_translate (f := fun x => flag (p x)) (fun x => congrArg flag (hp x)) c

theorem sweep_or {p q : ℝ → Prop} (hp : Measurable p) (hq : Measurable q) :
    sweep (fun θ => p θ ∨ q θ) ≤ sweep p + sweep q := by
  unfold sweep
  rw [← intervalIntegral.integral_add (ii_flag hp _ _) (ii_flag hq _ _)]
  exact intervalIntegral.integral_mono_on turn_pos.le (ii_flag (hp.or hq) _ _)
    ((ii_flag hp _ _).add (ii_flag hq _ _)) (fun θ _ => flag_or _ _)

def InArc (a b θ : ℝ) : Prop := ∃ k : ℤ, a ≤ θ + k * turn ∧ θ + k * turn ≤ b

/-- Some edge direction enters the closed arc from `a` to `b`, modulo a full turn. -/
def Hit (S : Finset ℝ) (a b θ : ℝ) : Prop := ∃ φ ∈ S, InArc a b (θ + φ)

@[fun_prop] theorem measurable_inArc {X : Type*} [MeasurableSpace X] {a b θ : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hθ : Measurable θ) :
    Measurable fun x => InArc (a x) (b x) (θ x) := by
  unfold InArc
  apply Measurable.exists
  intro k
  fun_prop

@[fun_prop] theorem measurable_hit {X : Type*} [MeasurableSpace X] (S : Finset ℝ)
    {a b θ : X → ℝ} (ha : Measurable a) (hb : Measurable b) (hθ : Measurable θ) :
    Measurable fun x => Hit S (a x) (b x) (θ x) := by
  unfold Hit
  apply measurable_any
  intro i
  fun_prop

theorem hit_meas (S : Finset ℝ) (a b : ℝ) : Measurable (Hit S a b) :=
  measurable_hit S measurable_const measurable_const measurable_id

theorem arc_periodic (a b : ℝ) : Periodic (InArc a b) turn := by
  intro θ
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    push_cast
    rwa [show θ + ((k : ℝ) + 1) * turn = θ + turn + k * turn by ring]
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    push_cast
    rwa [show θ + turn + ((k : ℝ) - 1) * turn = θ + k * turn by ring]

theorem hit_periodic (S : Finset ℝ) (a b : ℝ) : Periodic (Hit S a b) turn := by
  intro θ
  unfold Hit
  simp_rw [add_right_comm θ turn, arc_periodic a b _]

theorem hit_translate (S : Finset ℝ) (a b c θ : ℝ) :
    Hit S a b (θ + c) ↔ Hit S (a - c) (b - c) θ := by
  unfold Hit InArc
  constructor <;> rintro ⟨φ, hφ, k, hk, hk'⟩ <;> refine ⟨φ, hφ, k, ?_, ?_⟩ <;> linarith

theorem Hit.sub {S : Finset ℝ} {a b c d θ : ℝ} (h : Hit S a b θ)
    (hca : c ≤ a) (hbd : b ≤ d) : Hit S c d θ := by
  obtain ⟨φ, hφ, k, hl, hr⟩ := h
  exact ⟨φ, hφ, k, hca.trans hl, hr.trans hbd⟩

theorem Hit.split {S : Finset ℝ} {a b θ : ℝ} (h : Hit S a b θ) (m : ℝ) :
    Hit S a m θ ∨ Hit S m b θ := by
  obtain ⟨φ, hφ, k, hl, hr⟩ := h
  rcases le_total (θ + φ + k * turn) m with h | h
  · exact Or.inl ⟨φ, hφ, k, hl, h⟩
  · exact Or.inr ⟨φ, hφ, k, h, hr⟩

theorem sweep_inArc_le (L : ℝ) : sweep (InArc 0 L) ≤ max L 0 := by
  have hm : Measurable (InArc 0 L) :=
    measurable_inArc measurable_const measurable_const measurable_id
  have hf : (fun θ => flag (θ ∈ Icc (0 : ℝ) L)) = (Icc 0 L).indicator (1 : ℝ → ℝ) := by
    ext x; simp [Set.indicator, flag]
  unfold sweep
  rw [intervalIntegral.integral_of_le turn_pos.le, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ θ in Ioo (0 : ℝ) turn, flag (θ ∈ Icc 0 L) := by
      apply setIntegral_mono_on ((ii_flag hm 0 turn).1.mono_set Ioo_subset_Ioc_self)
        (by rw [hf]; exact ((integrable_indicator_iff measurableSet_Icc).2
          (by exact integrableOn_const (measure_Icc_lt_top.ne))).integrableOn) measurableSet_Ioo
      intro θ hθ
      apply flag_mono
      rintro ⟨k, hk, hk'⟩
      refine ⟨hθ.1.le, le_trans ?_ hk'⟩
      have hk0 : 0 ≤ k := by
        by_contra! h
        have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [turn_pos, hθ.2]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) turn_pos.le)
    _ ≤ ∫ θ, flag (θ ∈ Icc (0 : ℝ) L) := by
      rw [hf]
      exact setIntegral_le_integral
        ((integrable_indicator_iff measurableSet_Icc).2 (by exact integrableOn_const (measure_Icc_lt_top.ne)))
        (Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = _ := by rw [hf, integral_indicator_one measurableSet_Icc, volume_real_Icc, sub_zero]


theorem sweep_hit_eq (S : Finset ℝ) (a b : ℝ) :
    sweep (Hit S a b) = sweep (Hit S 0 (b - a)) := by
  rw [← sweep_shift (hit_periodic S a b) a]
  simp_rw [hit_translate, sub_self]

theorem sweep_hit_le (S : Finset ℝ) (a b : ℝ) :
    sweep (Hit S a b) ≤ S.card * max (b - a) 0 := by
  rw [sweep_hit_eq]
  induction S using Finset.induction_on with
  | empty => simp [sweep, Hit]
  | @insert φ S hφ ih =>
    have hu : Hit (insert φ S) 0 (b - a) =
        (fun θ => InArc 0 (b - a) (θ + φ) ∨ Hit S 0 (b - a) θ) := by
      ext θ
      simp only [Hit, Finset.exists_mem_insert]
    rw [hu, Finset.card_insert_of_notMem hφ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine (sweep_or (by fun_prop) (hit_meas ..)).trans (add_le_add ?_ ih)
    rw [sweep_shift (arc_periodic 0 (b - a)) φ]
    exact sweep_inArc_le _

/-- Savings over counting every direction with multiplicity. -/
def overlap (S : Finset ℝ) (L : ℝ) : ℝ := S.card * L - sweep (Hit S 0 L)

theorem overlap_nonneg (S : Finset ℝ) {L : ℝ} (h : 0 ≤ L) : 0 ≤ overlap S L := by
  unfold overlap
  simpa only [sub_zero, max_eq_left h, sub_nonneg] using sweep_hit_le S 0 L

theorem sweep_hit_save (S : Finset ℝ) {a b L : ℝ} (h : L ≤ b - a) :
    sweep (Hit S a b) ≤ S.card * (b - a) - overlap S L := by
  rw [sweep_hit_eq]
  have hsplit := sweep_mono (hit_meas S 0 (b - a))
    ((hit_meas S 0 L).or (hit_meas S L (b - a))) (fun _ hx => hx.split L)
  have he := sweep_hit_le S L (b - a)
  rw [max_eq_left (sub_nonneg.mpr h)] at he
  unfold overlap
  linarith [hsplit.trans (sweep_or (hit_meas ..) (hit_meas ..))]

theorem overlap_mono (S : Finset ℝ) : Monotone (overlap S) := by
  intro L L' h
  have he := sweep_hit_save S (a := 0) (b := L') (L := L) (by rwa [sub_zero])
  rw [sub_zero] at he
  exact le_sub_comm.mp he

private theorem flag_pair {p q i u v j : Prop} (hp : p → i ∧ u)
    (hq : q → i ∧ v) (hj : j → u ∨ v) :
    flag p + flag q + flag j ≤ flag i + flag u + flag v := by
  by_cases hi : i
  · rw [flag_of_true hi]
    linarith [flag_mono (fun h => (hp h).2), flag_mono (fun h => (hq h).2), flag_le_one j]
  · have h₁ : ¬ p := fun h => hi (hp h).1
    have h₂ : ¬ q := fun h => hi (hq h).1
    simpa [hi, h₁, h₂] using (flag_mono hj).trans (flag_or u v)

private theorem sweep_pair {p q i u v j : ℝ → Prop}
    (mp : Measurable p) (mq : Measurable q) (mi : Measurable i)
    (mu : Measurable u) (mv : Measurable v) (mj : Measurable j)
    (hp : ∀ θ, p θ → i θ ∧ u θ) (hq : ∀ θ, q θ → i θ ∧ v θ)
    (hj : ∀ θ, j θ → u θ ∨ v θ) :
    sweep p + sweep q + sweep j ≤ sweep i + sweep u + sweep v := by
  unfold sweep
  rw [← intervalIntegral.integral_add (ii_flag mp _ _) (ii_flag mq _ _),
      ← intervalIntegral.integral_add ((ii_flag mp _ _).add (ii_flag mq _ _)) (ii_flag mj _ _),
      ← intervalIntegral.integral_add (ii_flag mi _ _) (ii_flag mu _ _),
      ← intervalIntegral.integral_add ((ii_flag mi _ _).add (ii_flag mu _ _)) (ii_flag mv _ _)]
  exact intervalIntegral.integral_mono_on turn_pos.le
    (((ii_flag mp _ _).add (ii_flag mq _ _)).add (ii_flag mj _ _))
    (((ii_flag mi _ _).add (ii_flag mu _ _)).add (ii_flag mv _ _))
    (fun θ _ => flag_pair (hp θ) (hq θ) (hj θ))

/-- Align the first pair of arcs by their left endpoints. The other two arcs,
enlarged to length `U`, then cover an arc of length `L`. Counting its
coverage once pays for an upper bound on the intersection. -/
theorem paired_sweep (S : Finset ℝ) {p q : ℝ → Prop}
    (mp : Measurable p) (mq : Measurable q) (pp : Periodic p turn) (pq : Periodic q turn)
    {a b c d A B C D U L : ℝ}
    (hp : ∀ θ, p θ → Hit S a A θ ∧ Hit S c C θ)
    (hq : ∀ θ, q θ → Hit S b B θ ∧ Hit S d D θ)
    (hA : a ≤ A) (hC : C - c ≤ U) (hD : D - d ≤ U)
    (hU : 0 ≤ U) (hgap : d - b - (c - a) ≤ U) (hL : L ≤ d - b - (c - a) + U) :
    sweep p + sweep q ≤ S.card * (max (A - a) (B - b) + 2 * U - L) + overlap S L := by
  let M := max (A - a) (B - b)
  have ha : A - a ≤ M := le_max_left _ _
  have hb : B - b ≤ M := le_max_right _ _
  have hm : 0 ≤ M := (sub_nonneg.mpr hA).trans ha
  have h := sweep_pair (p := fun θ => p (θ + a)) (q := fun θ => q (θ + b))
    (by fun_prop) (by fun_prop) (hit_meas S 0 M) (hit_meas S (c - a) (c - a + U))
    (hit_meas S (d - b) (d - b + U)) (hit_meas S (c - a) (c - a + L))
    (fun θ ht => by
      obtain ⟨hl, hr⟩ := hp _ ht
      rw [hit_translate] at hl hr
      exact ⟨hl.sub (by linarith) ha, hr.sub le_rfl (by linarith)⟩)
    (fun θ ht => by
      obtain ⟨hl, hr⟩ := hq _ ht
      rw [hit_translate] at hl hr
      exact ⟨hl.sub (by linarith) hb, hr.sub le_rfl (by linarith)⟩)
    (fun θ hj => (hj.split (d - b)).imp (fun hu => hu.sub le_rfl (by linarith))
      (fun hv => hv.sub le_rfl (by linarith)))
  rw [sweep_shift pp, sweep_shift pq, sweep_hit_eq S (c - a) (c - a + L),
    add_sub_cancel_left] at h
  have h₁ := sweep_hit_le S 0 M
  have h₂ := sweep_hit_le S (c - a) (c - a + U)
  have h₃ := sweep_hit_le S (d - b) (d - b + U)
  rw [sub_zero, max_eq_left hm] at h₁
  rw [add_sub_cancel_left, max_eq_left hU] at h₂ h₃
  change _ ≤ S.card * (M + 2 * U - L) + _
  unfold overlap
  linarith

end TruthMines.HadwigerNelson
