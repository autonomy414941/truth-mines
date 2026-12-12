import TruthMines.HadwigerNelson.AnchorWindows

/-!
# Integrating angular overlap at the second endpoint

An arc of length `L` is guaranteed on a triangle in the placement box.
For increasing lengths, count only the *increment* in overlap on each
triangle. The triangles need not be nested. Pointwise their combined
credit cannot exceed the excess multiplicity of the actual event.
-/

noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson.Window

structure Good (p : Window) (W : Wave) (Z : Zone) : Prop extends p.Valid W Z where
  start_margin : 0 ≤ p.margin
  x_limit : p.margin ≤ 1 / 40
  v_limit : p.margin ≤ p.slope / 40

def Chain (W : Wave) (Z : Zone) : ℝ → List Window → Prop
  | _, [] => True
  | L, p :: ps => p.Good W Z ∧ L ≤ p.length ∧ Chain W Z p.length ps

def triangle (p : Window) (x v : ℝ) : ℝ :=
  if x + p.slope * v ≤ p.margin then 1 else 0

def height (p : Window) (x : ℝ) : ℝ := max (p.margin - x) 0 / p.slope

def area (p : Window) : ℝ := p.margin ^ 2 / (2 * p.slope)

def reward (S : Finset ℝ) : ℝ → List Window → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | L, p :: ps, x, v => p.triangle x v * (overlap S p.length - overlap S L) +
      reward S p.length ps x v

def line (S : Finset ℝ) : ℝ → List Window → ℝ → ℝ
  | _, [], _ => 0
  | L, p :: ps, x => p.height x * (overlap S p.length - overlap S L) + line S p.length ps x

def revenue (S : Finset ℝ) : ℝ → List Window → ℝ
  | _, [] => 0
  | L, p :: ps => p.area * (overlap S p.length - overlap S L) + revenue S p.length ps

variable {W : Wave} {Z : Zone} {p : Window} {ps : List Window} {x v L : ℝ}

theorem Good.limits (hp : p.Good W Z) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (ht : x + p.slope * v ≤ p.margin) : x ≤ 1 / 40 ∧ v ≤ 1 / 40 := by
  constructor
  · linarith [hp.x_limit, mul_nonneg hp.positive.le hv]
  · apply le_of_mul_le_mul_left _ hp.positive
    linarith [hp.v_limit]

theorem Chain.le (S : Finset ℝ) (rev : Bool) (hc : Chain W Z L ps) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    reward S L ps x v ≤ max (excess S (zoneEvent W Z rev x v) - overlap S L) 0 := by
  induction ps generalizing L with
  | nil => exact le_max_right _ _
  | cons p ps ih =>
    rw [Chain] at hc
    obtain ⟨hp, hl, hr⟩ := hc
    have hm := overlap_mono S hl
    have hi := ih hr
    rw [reward, triangle]
    split
    next ht =>
      obtain ⟨hu, hw⟩ := hp.limits hx hv ht
      have he := earns S rev hp.toValid ⟨hx, hu⟩ ⟨hv, hw⟩ ht
      rw [max_eq_left (sub_nonneg.mpr he)] at hi
      rw [one_mul]
      exact le_trans (by linarith) (le_max_left _ _)
    next =>
      rw [zero_mul, zero_add]
      exact hi.trans (max_le_max (sub_le_sub_left hm _) le_rfl)

theorem Chain.start (S : Finset ℝ) (rev : Bool) (hc : Chain W Z 0 ps) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    reward S 0 ps x v ≤ excess S (zoneEvent W Z rev x v) :=
  (hc.le S rev hx hv).trans (max_le (sub_le_self _ (overlap_nonneg S le_rfl))
    (excess_nonneg S (zone_meas ..) (zone_periodic _ _ _ _ _)))

theorem ii_triangle (p : Window) (x a b : ℝ) : IntervalIntegrable (p.triangle x) volume a b := by
  unfold triangle
  refine ii_of_bound (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    measurable_const measurable_const) (M := 1) ?_ _ _
  intro v
  split <;> norm_num

theorem triangle_integral (hp : p.Good W Z) (hx : 0 ≤ x) :
    (∫ v in (0 : ℝ)..1 / 4, p.triangle x v) = p.height x := by
  have hh : 0 ≤ p.height x := div_nonneg (le_max_right _ _) hp.positive.le
  have hm : p.height x ≤ 1 / 4 := by
    unfold height
    apply (div_le_iff₀ hp.positive).mpr
    exact max_le (by linarith [hp.v_limit, hp.positive]) (by linarith [hp.positive])
  have he : (∫ v in (0 : ℝ)..p.height x, p.triangle x v) = ∫ _ in (0 : ℝ)..p.height x, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hh]
    intro v hv
    have hh' := (lt_div_iff₀ hp.positive).mp hv.2
    rw [triangle, ite_eq_left]
    rcases lt_max_iff.mp hh' with h | h
    · linarith
    · exact (not_lt.mpr (mul_nonneg hv.1.le hp.positive.le) h).elim
  have hz : (∫ v in p.height x..1 / 4, p.triangle x v) = 0 := by
    rw [← intervalIntegral.integral_zero (a := p.height x) (b := 1/4) (E := ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hm]
    intro v hv
    have ht := (div_lt_iff₀ hp.positive).mp hv.1
    rw [triangle, ite_eq_right (by linarith [le_max_left (p.margin - x) 0])]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_triangle p x 0 (p.height x))
    (ii_triangle p x _ _), he, hz, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem continuous_height (p : Window) : Continuous p.height := by unfold height; fun_prop

theorem area_eq (hp : p.Good W Z) : (∫ x in (0 : ℝ)..W.w, p.height x) = p.area := by
  have hi := hp.start_margin
  have hh : p.margin ≤ W.w := by linarith [hp.x_limit, W.width]
  have hc := (continuous_height p).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 p.margin) (hc _ _),
    integral_eq_zero_on hh (f := p.height)
      (fun x hx => by rw [height, max_eq_right (sub_nonpos.mpr hx.1), zero_div]), add_zero]
  have he : EqOn p.height (fun x => (p.margin - x) / p.slope) (uIcc 0 p.margin) := by
    rw [uIcc_of_le hi]
    exact fun _ hx => by rw [height, max_eq_left (sub_nonneg.mpr hx.2)]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
    intervalIntegral.integral_const, smul_eq_mul, area]
  ring

theorem ii_reward (S : Finset ℝ) (L : ℝ) (ps : List Window) (x a b : ℝ) :
    IntervalIntegrable (reward S L ps x) volume a b := by
  induction ps generalizing L with
  | nil => exact intervalIntegrable_const
  | cons p ps ih => exact ((ii_triangle p x a b).mul_const _).add (ih _)

theorem continuous_line (S : Finset ℝ) (L : ℝ) (ps : List Window) :
    Continuous (line S L ps) := by
  induction ps generalizing L with
  | nil => exact continuous_const
  | cons p ps ih => exact ((continuous_height p).mul continuous_const).add (ih _)

theorem Chain.vertical (S : Finset ℝ) (hc : Chain W Z L ps) (hx : 0 ≤ x) :
    (∫ v in (0 : ℝ)..1/4, reward S L ps x v) = line S L ps x := by
  induction ps generalizing L with
  | nil => simp [reward, line]
  | cons p ps ih =>
    rw [Chain] at hc
    simp only [reward, line]
    rw [intervalIntegral.integral_add ((ii_triangle _ _ _ _).mul_const _)
      (ii_reward _ _ _ _ _ _), intervalIntegral.integral_mul_const, triangle_integral hc.1 hx,
      ih hc.2.2]

theorem Chain.horizontal (S : Finset ℝ) (hc : Chain W Z L ps) :
    (∫ x in (0 : ℝ)..W.w, line S L ps x) = revenue S L ps := by
  induction ps generalizing L with
  | nil => simp [line, revenue]
  | cons p ps ih =>
    rw [Chain] at hc
    simp only [line, revenue]
    rw [intervalIntegral.integral_add (((continuous_height p).intervalIntegrable _ _).mul_const _)
      ((continuous_line _ _ _).intervalIntegrable _ _), intervalIntegral.integral_mul_const,
      area_eq hc.1, ih hc.2.2]

end TruthMines.HadwigerNelson.Window

namespace TruthMines.HadwigerNelson.Wave

open Window

variable (W : Wave)

@[fun_prop] theorem measurable_discount {ι : Type*} [MeasurableSpace ι] (S : Finset ℝ)
    {x v : ι → ℝ} (hx : Measurable x) (hv : Measurable v) :
    Measurable fun i => W.discount S (x i) (v i) := by
  unfold discount sweep
  apply Measurable.sub
  · apply Measurable.const_mul
    apply measurable_interval
    fun_prop
  · apply measurable_interval
    fun_prop

theorem abs_discount (S : Finset ℝ) (x v : ℝ) :
    |W.discount S x v| ≤ S.card * turn + turn := by
  unfold discount
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_sweep _))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_sweep _) (Nat.cast_nonneg _)

theorem ii_discount (S : Finset ℝ) (x a b : ℝ) :
    IntervalIntegrable (W.discount S x) volume a b :=
  ii_of_bound (by fun_prop) (W.abs_discount S x) _ _

theorem ii_lines (S : Finset ℝ) :
    IntervalIntegrable (fun x => ∫ t in (0 : ℝ)..1/2, W.discount S x t) volume 0 W.w := by
  refine ii_of_bound ?_ (fun x => abs_interval (W.abs_discount S x)) _ _
  apply measurable_interval
  fun_prop

variable {A B C : List Window}

/-- At fixed horizontal coordinate, use all three disjoint angular regions. -/
theorem vertical_le (S : Finset ℝ) (ha : Chain W .low 0 A) (hb : Chain W .high 0 B)
    (hc : Chain W .across 0 C) {x : ℝ} (hx : 0 ≤ x) :
    2 * (line S 0 A x + line S 0 B x + line S 0 C x) ≤
      ∫ v in (0 : ℝ)..1 / 2, W.discount S x v := by
  have he (rev : Bool) :
      line S 0 A x + line S 0 B x + line S 0 C x ≤
        ∫ v in (0 : ℝ)..1 / 4, W.discount S x (if rev then 1 / 2 - v else v) := by
    have hi : IntervalIntegrable (fun v => W.discount S x (if rev then 1/2 - v else v))
        volume 0 (1/4) := by
      cases rev
      · exact W.ii_discount _ _ _ _
      · exact ii_of_bound (f := fun v => W.discount S x (1/2 - v)) (by fun_prop)
          (fun _ => W.abs_discount _ _ _) _ _
    have hj := (ii_reward S 0 A x 0 (1/4)).add (ii_reward S 0 B x 0 (1/4))
    rw [← ha.vertical S hx, ← hb.vertical S hx, ← hc.vertical S hx,
      ← intervalIntegral.integral_add (ii_reward _ _ _ _ _ _) (ii_reward _ _ _ _ _ _),
      ← intervalIntegral.integral_add hj (ii_reward _ _ _ _ _ _)]
    refine intervalIntegral.integral_mono_on (by norm_num) (hj.add (ii_reward _ _ _ _ _ _)) hi ?_
    intro v hv
    exact (add_le_add (add_le_add (ha.start S rev hx hv.1) (hb.start S rev hx hv.1))
      (hc.start S rev hx hv.1)).trans (zone_total W S rev x v)
  have hr := he true
  simp only [ite_true] at hr
  rw [intervalIntegral.integral_comp_sub_left, sub_zero, show (1/2 : ℝ) - 1/4 = 1/4 by norm_num] at hr
  rw [two_mul, ← intervalIntegral.integral_add_adjacent_intervals (W.ii_discount S x 0 (1/4))
    (W.ii_discount _ _ _ _)]
  exact add_le_add (he false) hr

/-- Count a registration only once at an anchor, however many incident
segments would have registered there. -/
theorem anchor_le (S : Finset ℝ) (ha : Chain W .low 0 A) (hb : Chain W .high 0 B)
    (hc : Chain W .across 0 C) :
    W.anchor S ≤ 2 * (S.card * W.principal -
      (revenue S 0 A + revenue S 0 B + revenue S 0 C)) := by
  have hi (ps : List Window) := (continuous_line S 0 ps).intervalIntegrable (μ := volume) 0 W.w
  have hm := intervalIntegral.integral_mono_on W.pos.le
    ((((hi A).add (hi B)).add (hi C)).const_mul 2) (W.ii_lines S)
    (fun x hx => W.vertical_le S ha hb hc hx.1)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hi A).add (hi B)) (hi C),
    intervalIntegral.integral_add (hi A) (hi B), ha.horizontal, hb.horizontal, hc.horizontal] at hm
  change _ ≤ box W.w (W.discount S) at hm
  rw [W.discount_eq] at hm
  linarith

end TruthMines.HadwigerNelson.Wave
