module

public import TruthMines.Core.NumberTheory.ABC.HeightBounds
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
public import TruthMines.Core.NumberTheory.Arith.Gauge.SinglePlace
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Height

/-!
# Logarithmic vectors and the price of removing places

A summand is a small-height factor times a product of powers of the bases.
At unmarked places all the bases have absolute value one. Both the defect
in the product formula on the marked places and the part of the projective
height lost there can be charged to the small-height factors.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]

/-- The archimedean place used for evaluation. -/
abbrev evaluation (S : Marks K) (σ : K →+* ℂ) : S := S.inf (.mk σ)

theorem abv_evaluation (S : Marks K) (σ : K →+* ℂ) (x : K) :
    (evaluation S σ).val.abv x = ‖σ x‖ := rfl

/-- All places where the absolute value differs from one are marked. -/
structure Supported (S : Marks K) (u : K) : Prop where
  ne : u ≠ 0
  out : ∀ v : Place K, v ∉ S → v.abv u = 1

theorem Supported.one (S : Marks K) : Supported S 1 :=
  ⟨one_ne_zero, fun _ _ => map_one _⟩

theorem Supported.mul {u w : K} (hu : Supported S u) (hw : Supported S w) :
    Supported S (u * w) :=
  ⟨mul_ne_zero hu.ne hw.ne, fun v hv => by rw [map_mul, hu.out v hv, hw.out v hv, one_mul]⟩

theorem Supported.pow {u : K} (hu : Supported S u) (n : ℕ) : Supported S (u ^ n) :=
  ⟨pow_ne_zero _ hu.ne, fun v hv => by rw [map_pow, hu.out v hv, one_pow]⟩

theorem Supported.div {u w : K} (hu : Supported S u) (hw : Supported S w) :
    Supported S (u / w) :=
  ⟨div_ne_zero hu.ne hw.ne, fun v hv => by rw [map_div₀, hu.out v hv, hw.out v hv, div_one]⟩

/-- Coordinates in the product formula include the normalized local degrees. -/
def vector (S : Marks K) (u : K) (v : S) : ℝ := v.val.weight * log (v.val.abv u)

@[simp] theorem vector_one (S : Marks K) : vector S 1 = 0 := by
  ext
  simp [vector]

theorem vector_mul (S : Marks K) {u w : K} (hu : u ≠ 0) (hw : w ≠ 0) :
    vector S (u * w) = vector S u + vector S w := by
  ext v
  simp only [vector, Pi.add_apply, map_mul, log_mul (v.val.abv.pos hu).ne'
    (v.val.abv.pos hw).ne', mul_add]

theorem vector_pow (S : Marks K) (u : K) (n : ℕ) :
    vector S (u ^ n) = (n : ℝ) • vector S u := by
  ext v
  simp only [vector, Pi.smul_apply, smul_eq_mul, map_pow, log_pow, mul_left_comm]

theorem Supported.sum {u : K} (hu : Supported S u) : ∑ v, vector S u v = 0 := by
  have hm : Gauge.HasMean (fun v : Place K => log (v.abv u)) 0 := Gauge.hasMean_log u
  rw [← hm.eq, S.mean_eq_sum]
  · rfl
  · intro v hv
    rw [hu.out v hv, log_one]

theorem height_mean (c : K) :
    Gauge.HasMean (fun v : Place K => log (max (v.abv c) 1)) (height c) := by
  simpa only [map_one, div_one] using ABC.hasMean_height_div c 1

theorem vector_le_height (c : K) (v : S) : vector S c v ≤ height c := by
  by_cases hc : c = 0
  · simp [hc, vector]
  exact (mul_le_mul_of_nonneg_left (log_le_log (v.val.abv.pos hc) (le_max_left _ 1))
    v.val.weight_pos.le).trans <| (height_mean c).single_le
      (fun _ => log_nonneg (le_max_right _ _)) v.val

theorem neg_height_le_vector (c : K) (v : S) : -height c ≤ vector S c v := by
  have h := vector_le_height c⁻¹ v
  rw [height_inv, vector, map_inv₀, log_inv, mul_neg] at h
  exact neg_le.mp h

private theorem mean_marked (S : Marks K) (f : Place K → ℝ) :
    Gauge.HasMean (S.fill fun v => f v.val) (∑ v : S, v.val.weight * f v.val) :=
  ⟨S.light_fill _, S.mean_fill _⟩

theorem sum_vector_le_height (S : Marks K) (c : K) :
    ∑ v, vector S c v ≤ height c := by
  refine (mean_marked S (fun v => log (v.abv c))).le (height_mean c) fun v => ?_
  by_cases hv : v ∈ S
  · rw [show v = (⟨v,hv⟩ : S).val from rfl, S.fill_val]
    by_cases hc : c = 0
    · simp [hc]
    exact log_le_log (v.abv.pos hc) (le_max_left _ _)
  · rw [S.fill_zero _ hv]
    exact log_nonneg (le_max_right _ _)

private theorem log_sup_le {x : d → K} (hx : x ≠ 0) (v : Place K) :
    log (supNormAt v x) ≤ ∑ j, log (max (v.abv (x j)) 1) := by
  have : Nonempty d := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hx
    exact ⟨i⟩
  obtain ⟨i, hi⟩ := v.exists_eq_abvMax (Set.finite_range x)
  change v.abv (x i) = supNormAt v x at hi
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => log (max (v.abv (x j)) 1))
    (fun _ _ => log_nonneg (le_max_right _ _)) (Finset.mem_univ i))
  rw [hi]
  exact log_le_log (supNormAt_pos v hx) (le_max_left _ _)

theorem projHt_le_heights {x : d → K} (hx : x ≠ 0) : projHt x ≤ ∑ j, height (x j) :=
  (hasMean_projHt x).le (Gauge.hasMean_sum (fun j _ => height_mean (x j))) (log_sup_le hx)

/-- At unmarked places a common divisor of the coordinates gives a
saving in the projective height. Only its local bounds matter. -/
theorem projHt_outside_divisor {x : d → K} (hx : x ≠ 0) {g : K}
    (h : ∀ v : Place K, v ∉ S → ∀ j, v.abv (x j) ≤ v.abv g) :
    projHt x - ∑ v : S, v.val.weight * log (supNormAt v.val x) ≤
      -(∑ v, vector S g v) := by
  have hm : Gauge.HasMean (fun v : Place K => log (v.abv g)) 0 := Gauge.hasMean_log g
  rw [← zero_sub]
  refine ((hasMean_projHt x).sub (mean_marked S (fun v => log (supNormAt v x)))).le
    (hm.sub (mean_marked S (fun v => log (v.abv g)))) fun v => ?_
  by_cases hv : v ∈ S
  · rw [show v = (⟨v,hv⟩ : S).val from rfl, S.fill_val, S.fill_val, sub_self, sub_self]
  · rw [S.fill_zero _ hv, S.fill_zero _ hv, sub_zero, sub_zero]
    have : Nonempty d := by
      obtain ⟨i, _⟩ := Function.ne_iff.mp hx
      exact ⟨i⟩
    obtain ⟨i, hi⟩ := v.exists_eq_abvMax (Set.finite_range x)
    exact log_le_log (supNormAt_pos v hx) (hi.ge.trans (h v hv i))

/-- Removing the marked places from the height costs at most the sum of
the heights of the factors left after the units are stripped off.
Count each factor only once, regardless of its multiplicity. -/
theorem projHt_outside_factors {A : Type} [Fintype A] {x u : d → K} {c : A → K}
    (hx : x ≠ 0) (a : d → A) (hcu : ∀ j, x j = c (a j) * u j)
    (hu : ∀ j, Supported S (u j)) :
    projHt x - ∑ v : S, v.val.weight * log (supNormAt v.val x) ≤ ∑ j, height (c j) := by
  refine ((hasMean_projHt x).sub (mean_marked S (fun v => log (supNormAt v x)))).le
    (Gauge.hasMean_sum (fun j _ => height_mean (c j))) fun v => ?_
  by_cases hv : v ∈ S
  · rw [show v = (⟨v,hv⟩ : S).val from rfl, S.fill_val, sub_self]
    exact Finset.sum_nonneg fun _ _ => log_nonneg (le_max_right _ _)
  · rw [S.fill_zero _ hv, sub_zero]
    have : Nonempty d := by
      obtain ⟨i, _⟩ := Function.ne_iff.mp hx
      exact ⟨i⟩
    obtain ⟨i, hi⟩ := v.exists_eq_abvMax (Set.finite_range x)
    change v.abv (x i) = supNormAt v x at hi
    rw [hcu, map_mul, (hu i).out v hv, mul_one] at hi
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => log (max (v.abv (c j)) 1))
      (fun _ _ => log_nonneg (le_max_right _ _)) (Finset.mem_univ (a i)))
    rw [hi]
    exact log_le_log (supNormAt_pos v hx) (le_max_left _ _)

/-- Removing the marked places from the height costs at most the sum of
the heights of the factors left after the units are stripped off. -/
theorem projHt_outside {x c u : d → K} (hx : x ≠ 0) (hcu : ∀ j, x j = c j * u j)
    (hu : ∀ j, Supported S (u j)) :
    projHt x - ∑ v : S, v.val.weight * log (supNormAt v.val x) ≤ ∑ j, height (c j) :=
  projHt_outside_factors hx id hcu hu

theorem exists_marks {ι : Type} [Finite ι] {u : ι → K} (hu : ∀ i, u i ≠ 0) :
    ∃ S : Marks K, ∀ i, Supported S (u i) := by
  have h : ∀ᶠ v : FinPlace K in cofinite, ∀ i, (Place.fin v).abv (u i) = 1 :=
    eventually_all.mpr fun i => Place.eventually_iff_fin.mp (Place.eventually_one (hu i))
  have hf := eventually_cofinite.mp h
  refine ⟨⟨hf.toFinset⟩, fun i => ⟨hu i, fun v hv => ?_⟩⟩
  cases v with
  | inf w => exact (hv trivial).elim
  | fin w =>
    have h' : w ∉ hf.toFinset := hv
    exact (not_not.mp (mt hf.mem_toFinset.mpr h')) i

end TruthMines.LacunarySeries
