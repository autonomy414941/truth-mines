import TruthMines.HadwigerNelson.WaveArcs
import Mathlib.MeasureTheory.Function.Floor

/-!
# Random rotations and translations

Integration first removes the fixed displacement of an individual vertex.
Folding the row then reduces the angular integral to two copies of the
sector from height one quarter to three eighths, for each orientation of
the star. All intervals carry Lebesgue measure without normalisation.
-/

noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

theorem measurable_interval {X : Type*} [MeasurableSpace X] {f : X → ℝ → ℝ}
    (a b : ℝ) (hf : Measurable fun p : X × ℝ => f p.1 p.2) :
    Measurable fun z => ∫ x in a..b, f z x := by
  have hm (s : Set ℝ) : Measurable fun z => ∫ x in s, f z x :=
    (StronglyMeasurable.integral_prod_right (f := f) hf.stronglyMeasurable).measurable
  exact (hm (Ioc a b)).sub (hm (Ioc b a))

theorem abs_interval {a b M : ℝ} {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ M) :
    |∫ x in a..b, f x| ≤ M * |b - a| := by
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := f) (C := M) (fun x _ => by rw [Real.norm_eq_abs]; exact hf x)

theorem swap_intervals {a b c d M : ℝ} {f : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hm : Measurable fun p : ℝ × ℝ => f p.1 p.2)
    (hf : ∀ x y, |f x y| ≤ M) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply Integrable.mono' (g := fun _ => M) _ hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hf _ _)
  exact integrableOn_const (by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)

theorem abs_flag (p : Prop) : |flag p| ≤ 1 := by
  rw [abs_of_nonneg (flag_nonneg _)]
  exact flag_le_one _

theorem abs_cost (S : Finset ℝ) (w t x : ℝ) : |cost S w t x| ≤ turn := by
  simpa only [one_mul, sub_zero, abs_of_pos turn_pos, cost, sweep] using
    (abs_interval (a := 0) (b := turn) (f := fun θ => flag (locked S w t x θ))
      (fun θ => abs_flag _))

@[fun_prop] theorem measurable_cost {X : Type*} [MeasurableSpace X] (S : Finset ℝ)
    {w t x : X → ℝ} (hw : Measurable w) (ht : Measurable t) (hx : Measurable x) :
    Measurable fun i => cost S (w i) (t i) (x i) := by
  unfold cost sweep
  apply measurable_interval
  fun_prop

theorem ii_cost (S : Finset ℝ) (w t a b : ℝ) :
    IntervalIntegrable (cost S w t) volume a b :=
  ii_of_bound (measurable_cost S measurable_const measurable_const measurable_id)
    (abs_cost S w t) _ _

def row (S : Finset ℝ) (w t : ℝ) : ℝ := ∫ x in w - 1..1, cost S w t x

def sector (S : Finset ℝ) (w : ℝ) : ℝ := ∫ t in (1 / 4 : ℝ)..3 / 8, row S w t

theorem ii_row (S : Finset ℝ) (w a b : ℝ) :
    IntervalIntegrable (row S w) volume a b := by
  refine ii_of_bound ?_ (fun t => abs_interval (abs_cost S w t)) a b
  apply measurable_interval
  fun_prop

theorem row_symm (S : Finset ℝ) (w t : ℝ) : row S w (3 / 4 - t) = row S w t := by
  unfold row
  have he := intervalIntegral.integral_comp_sub_left (a := w - 1) (b := 1)
    (cost S w (3 / 4 - t)) w
  rw [sub_sub_cancel] at he
  rw [← he]
  simp_rw [cost_symm]

theorem row_fold (S : Finset ℝ) (w : ℝ) :
    (∫ t in (1 / 4 : ℝ)..1 / 2, row S w t) = 2 * sector S w := by
  have he := intervalIntegral.integral_comp_sub_left (a := 1 / 4) (b := 3 / 8)
    (row S w) (3 / 4)
  simp_rw [row_symm, show (3 / 4 : ℝ) - 3 / 8 = 3 / 8 by norm_num,
    show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_row S w _ (3 / 8))
    (ii_row S w _ _), ← he, two_mul]
  rfl

/-- Remainder in a half-open interval of length `a`. -/
def localCoord (a x : ℝ) : ℝ := x - ⌊x / a⌋ * a

theorem localCoord_mem {a : ℝ} (ha : 0 < a) (x : ℝ) : localCoord a x ∈ Ico 0 a := by
  unfold localCoord
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ ha).mp (Int.floor_le _))
  · linarith [(div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x / a))]

theorem localCoord_periodic {a : ℝ} (ha : 0 < a) : Periodic (localCoord a) a := by
  intro x
  unfold localCoord
  rw [add_div, div_self ha.ne', Int.floor_add_one]
  push_cast
  ring

@[fun_prop] theorem measurable_localCoord {X : Type*} [MeasurableSpace X] (a : ℝ)
    {x : X → ℝ} (hx : Measurable x) : Measurable fun i => localCoord a (x i) := by
  unfold localCoord
  fun_prop

theorem integral_localCoord {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (c : ℝ) :
    (∫ x in (0 : ℝ)..a, f (localCoord a (x + c))) = ∫ x in (0 : ℝ)..a, f x := by
  rw [integral_translate (f := fun y => f (localCoord a y))
    (fun y => congrArg f (localCoord_periodic ha y))]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt ha]
  intro x hx
  have h : ⌊x / a⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hx.1.le ha.le, (div_lt_one ha).mpr hx.2⟩
  simp [localCoord, h]

def reflected (S : Finset ℝ) : Finset ℝ := S.image Neg.neg

theorem card_reflected (S : Finset ℝ) : (reflected S).card = S.card :=
  Finset.card_image_of_injective S neg_injective

/-- A vertex is only at risk inside the central strip. Reflect the lower
half-row so that the two obstructions use the same test. -/
def hazard (S : Finset ℝ) (w t x θ : ℝ) : Prop :=
  (w - 1 ≤ x ∧ x ≤ 1) ∧
  if 1 / 4 ≤ t then locked S w t x θ else locked (reflected S) w (1 / 2 - t) x (-θ)

@[fun_prop] theorem measurable_hazard {X : Type*} [MeasurableSpace X] (S : Finset ℝ)
    {w t x θ : X → ℝ} (hw : Measurable w) (ht : Measurable t)
    (hx : Measurable x) (hθ : Measurable θ) :
    Measurable fun i => hazard S (w i) (t i) (x i) (θ i) := by
  unfold hazard
  exact Measurable.and (by fun_prop)
    (Measurable.ite (measurableSet_le measurable_const ht) (by fun_prop) (by fun_prop))

theorem sweep_neg {p : ℝ → Prop} (hp : Periodic p turn) :
    sweep (fun θ => p (-θ)) = sweep p := by
  have he := sweep_shift hp (-turn)
  unfold sweep at *
  rw [intervalIntegral.integral_comp_neg (fun x => flag (p x))]
  rw [intervalIntegral.integral_comp_add_right (fun x => flag (p x)), zero_add, add_neg_cancel] at he
  rwa [neg_zero]

def starRow (S : Finset ℝ) (w t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..w, sweep (hazard S w t x)

private theorem abs_sweep (p : ℝ → Prop) : |sweep p| ≤ turn := by
  simpa only [sweep, one_mul, sub_zero, abs_of_pos turn_pos] using
    (abs_interval (a := 0) (b := turn) (f := fun θ => flag (p θ)) (fun _ => abs_flag _))

private theorem ii_hazard (S : Finset ℝ) (w t a b : ℝ) :
    IntervalIntegrable (fun x => sweep (hazard S w t x)) volume a b := by
  refine ii_of_bound ?_ (fun _ => abs_sweep _) a b
  unfold sweep
  apply measurable_interval
  fun_prop

theorem ii_starRow (S : Finset ℝ) (w a b : ℝ) : IntervalIntegrable (starRow S w) volume a b := by
  unfold starRow
  refine ii_of_bound ?_ (fun t => abs_interval (fun x => abs_sweep (hazard S w t x))) a b
  apply measurable_interval
  unfold sweep
  apply measurable_interval
  fun_prop

theorem starRow_eq (S : Finset ℝ) {w : ℝ} (hw : 1 ≤ w) (hw' : w ≤ 2) (t : ℝ) :
    starRow S w t = if 1 / 4 ≤ t then row S w t else row (reflected S) w (1 / 2 - t) := by
  have hz : (∫ x in (0 : ℝ)..w - 1, sweep (hazard S w t x)) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := w - 1) (E := ℝ)
      (μ := volume))
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le (by linarith : 0 ≤ w - 1)]
    intro x hx
    simp [sweep, hazard, not_le.mpr hx.2]
  have hz' : (∫ x in (1 : ℝ)..w, sweep (hazard S w t x)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1) (b := w) (E := ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hw]
    intro x hx
    simp [sweep, hazard, not_le.mpr hx.1]
  unfold starRow
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_hazard S w t _ (w - 1))
    (ii_hazard S w t _ _), ← intervalIntegral.integral_add_adjacent_intervals
    (ii_hazard S w t (w - 1) 1) (ii_hazard S w t _ _), hz, hz', zero_add, add_zero]
  split
  next ht =>
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : w - 1 ≤ 1)]
    intro x hx
    apply congrArg sweep
    funext θ
    simp only [hazard, hx.1, hx.2, true_and, ite_eq_left ht]
  next ht =>
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : w - 1 ≤ 1)]
    intro x hx
    refine Eq.trans ?_ (sweep_neg (locked_periodic (reflected S) w (1 / 2 - t) x))
    apply congrArg sweep
    funext θ
    simp only [hazard, hx.1, hx.2, true_and, ite_eq_right ht]

theorem star_fold (S : Finset ℝ) {w : ℝ} (hw : 1 ≤ w) (hw' : w ≤ 2) :
    (∫ t in (0 : ℝ)..1 / 2, starRow S w t) =
      2 * sector (reflected S) w + 2 * sector S w := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_starRow S w _ (1 / 4))
    (ii_starRow S w _ _), ← row_fold, ← row_fold]
  congr 1
  · have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 4)
      (row (reflected S) w) (1 / 2)
    rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, sub_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt (by norm_num : (0 : ℝ) < 1 / 4)]
    intro t ht
    rw [starRow_eq S hw hw', ite_eq_right (not_le.mpr ht.2)]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    intro t ht
    rw [starRow_eq S hw hw', ite_eq_left ht.1]

/-- Height in a column before taking the half-unit remainder. -/
def phase (w X Y : ℝ) : ℝ := Y - 3 / 4 * ⌊X / w⌋

def localHeight (w X Y : ℝ) : ℝ := localCoord (1 / 2) (phase w X Y)

/-- Event at the translated position of one vertex. -/
def fault (S : Finset ℝ) (w X Y θ : ℝ) : Prop :=
  hazard S w (localHeight w X Y) (localCoord w X) θ

@[fun_prop] theorem measurable_fault {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ) (w : ℝ)
    {X Y θ : ι → ℝ} (hX : Measurable X) (hY : Measurable Y) (hθ : Measurable θ) :
    Measurable fun i => fault S w (X i) (Y i) (θ i) := by
  unfold fault localHeight phase
  fun_prop

theorem integral_fault (S : Finset ℝ) {w : ℝ} (hw : 0 < w) (a b θ : ℝ) :
    (∫ u in (0 : ℝ)..w, ∫ y in (0 : ℝ)..1 / 2, flag (fault S w (u + a) (y + b) θ)) =
    ∫ t in (0 : ℝ)..1 / 2, ∫ x in (0 : ℝ)..w, flag (hazard S w t x θ) := by
  have he (u : ℝ) :
      (∫ y in (0 : ℝ)..1 / 2, flag (fault S w (u + a) (y + b) θ)) =
      ∫ t in (0 : ℝ)..1 / 2, flag (hazard S w t (localCoord w (u + a)) θ) := by
    unfold fault localHeight phase
    simp_rw [add_sub_assoc]
    exact integral_localCoord (by norm_num : (0 : ℝ) < 1 / 2)
      (fun t => flag (hazard S w t (localCoord w (u + a)) θ)) _
  simp_rw [he]
  rw [integral_localCoord hw
    (fun x => ∫ t in (0 : ℝ)..1 / 2, flag (hazard S w t x θ))]
  exact swap_intervals hw.le (by norm_num) (by fun_prop) (fun _ _ => abs_flag _)

def mass (w : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..turn, ∫ u in (0 : ℝ)..w, ∫ y in (0 : ℝ)..1 / 2, f θ u y

theorem placement_mass (S : Finset ℝ) {w : ℝ} (hw : 1 ≤ w) (hw' : w ≤ 2) (a b : ℝ → ℝ) :
    mass w (fun θ u y => flag (fault S w (u + a θ) (y + b θ) θ)) =
      2 * sector (reflected S) w + 2 * sector S w := by
  have hw₀ : 0 < w := by linarith
  unfold mass
  simp_rw [integral_fault S hw₀]
  rw [swap_intervals (f := fun θ t => ∫ x in (0 : ℝ)..w, flag (hazard S w t x θ))
    turn_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by apply measurable_interval; fun_prop)
    (fun _ _ => abs_interval (fun _ => abs_flag _)), ← star_fold S hw hw']
  apply intervalIntegral.integral_congr
  intro t _
  exact swap_intervals turn_pos.le hw₀.le (by fun_prop) (fun _ _ => abs_flag _)

private theorem integral_cover {ι : Type*} (V : Finset ι) {a b k : ℝ} (hab : a ≤ b)
    (f : ι → ℝ → ℝ) (hi : ∀ i, IntervalIntegrable (f i) volume a b)
    (h : ∀ x, k ≤ ∑ i ∈ V, f i x) : (b - a) * k ≤ ∑ i ∈ V, ∫ x in a..b, f i x := by
  have hs : IntervalIntegrable (fun x => ∑ i ∈ V, f i x) volume a b := by
    rw [show (fun x => ∑ i ∈ V, f i x) = ∑ i ∈ V, f i by ext; simp]
    exact IntervalIntegrable.sum V (fun i _ => hi i)
  rw [← intervalIntegral.integral_finsetSum (f := f) (fun i _ => hi i)]
  have he := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := k))
    hs (fun x _ => h x)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at he

/-- If every placement has a marked vertex, the sum of the marked masses
is at least the volume of the placement space. -/
theorem mass_cover {ι : Type*} (V : Finset ι) {w : ℝ} (hw : 0 < w)
    (p : ι → ℝ → ℝ → ℝ → Prop)
    (hm : ∀ i, Measurable fun z : ℝ × ℝ × ℝ => p i z.1 z.2.1 z.2.2)
    (h : ∀ θ u y, ∃ i ∈ V, p i θ u y) :
    π * w ≤ ∑ i ∈ V, mass w (fun θ u y => flag (p i θ u y)) := by
  let f (i : ι) (θ u y : ℝ) := flag (p i θ u y)
  let g (i : ι) (θ u : ℝ) := ∫ y in (0 : ℝ)..1 / 2, f i θ u y
  let j (i : ι) (θ : ℝ) := ∫ u in (0 : ℝ)..w, g i θ u
  have mf (i : ι) {X : Type} [MeasurableSpace X] {θ u y : X → ℝ}
      (hθ : Measurable θ) (hu : Measurable u) (hy : Measurable y) :
      Measurable fun x => f i (θ x) (u x) (y x) :=
    measurable_flag ((hm i).comp (hθ.prodMk (hu.prodMk hy)))
  have mg (i : ι) {X : Type} [MeasurableSpace X] {θ u : X → ℝ}
      (hθ : Measurable θ) (hu : Measurable u) :
      Measurable fun x => g i (θ x) (u x) := by
    unfold g
    apply measurable_interval
    exact mf i (hθ.comp measurable_fst) (hu.comp measurable_fst) measurable_snd
  have bg (i : ι) (θ u : ℝ) : |g i θ u| ≤ 1 * |(1 / 2 : ℝ) - 0| :=
    abs_interval (f := f i θ u) (fun _ => abs_flag _)
  have ij (i : ι) : IntervalIntegrable (j i) volume 0 turn := by
    refine ii_of_bound ?_ (fun θ => abs_interval (a := 0) (b := w) (bg i θ)) _ _
    apply measurable_interval
    exact mg i measurable_fst measurable_snd
  rw [show π * w = (turn - 0) * ((w - 0) * ((1 / 2 - 0) * 1)) by unfold turn; ring]
  refine integral_cover V turn_pos.le j ij (fun θ => ?_)
  refine integral_cover V hw.le (fun i => g i θ)
    (fun i => ii_of_bound (mg i measurable_const measurable_id) (bg i θ) _ _) (fun u => ?_)
  refine integral_cover V (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun i => f i θ u)
    (fun i => ii_of_bound (mf i measurable_const measurable_const measurable_id)
      (fun _ => abs_flag _) _ _) (fun y => ?_)
  obtain ⟨i, hi, hiy⟩ := h θ u y
  have hh : f i θ u y = 1 := flag_of_true hiy
  exact hh.symm.trans_le (Finset.single_le_sum (f := fun i => f i θ u y)
    (fun _ _ => flag_nonneg _) hi)

end TruthMines.HadwigerNelson
