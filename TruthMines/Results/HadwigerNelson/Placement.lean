module

public import TruthMines.Results.HadwigerNelson.WaveArcs
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Random rotations and translations

Integration first removes the fixed displacement of an individual vertex.
Folding the row then reduces the angular integral to two copies of the
sector from height one quarter to three eighths, for each orientation of
the star. All intervals carry Lebesgue measure without normalisation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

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

theorem sweep_neg {p : ℝ → Prop} (hp : Periodic p turn) :
    sweep (fun θ => p (-θ)) = sweep p := by
  have he := sweep_shift hp (-turn)
  unfold sweep at *
  rw [intervalIntegral.integral_comp_neg (fun x => flag (p x))]
  rw [intervalIntegral.integral_comp_add_right (fun x => flag (p x)), zero_add, add_neg_cancel] at he
  rwa [neg_zero]

theorem abs_sweep (p : ℝ → Prop) : |sweep p| ≤ turn := by
  simpa only [sweep, one_mul, sub_zero, abs_of_pos turn_pos] using
    (abs_interval (a := 0) (b := turn) (f := fun θ => flag (p θ)) (fun _ => abs_flag _))

/-- Height in a column before taking the half-unit remainder. -/
def phase (w X Y : ℝ) : ℝ := Y - 3 / 4 * ⌊X / w⌋

def localHeight (w X Y : ℝ) : ℝ := localCoord (1 / 2) (phase w X Y)

def mass (w : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..turn, ∫ u in (0 : ℝ)..w, ∫ y in (0 : ℝ)..1 / 2, f θ u y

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

end TruthMines.Results.HadwigerNelson
