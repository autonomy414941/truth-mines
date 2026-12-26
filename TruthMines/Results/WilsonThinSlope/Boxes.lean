module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Grid


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def cube : Set Y := univ.pi (fun _ => Ico (-(1:ℝ)/2) (1/2))

def pixel (n : ℕ) (y : Y) : L3 :=
  fun t => ⌊(y t + 1/2)*n⌋ - ((n/2 : ℕ):ℤ)

def edge (n : ℕ) (z : ℤ) : ℝ :=
  ((z:ℝ) + (n/2:ℕ))/n - 1/2

def tile (n : ℕ) (j : L3) : Set Y :=
  univ.pi fun t => Ico (edge n (j t)) (edge n (j t+1))

lemma tile_meas (n : ℕ) (j : L3) : MeasurableSet (tile n j) :=
  (measurableSet_pi (Set.to_countable _)).mpr (.inl (fun _ _ => measurableSet_Ico))

lemma pixel_iff {n : ℕ} (hn : 2 ≤ n) (j : L3) (y : Y) :
    y ∈ tile n j ↔ pixel n y = j := by
  have hn' := cast_pos hn
  simp only [tile, Set.mem_pi, Set.mem_univ, true_implies, mem_Ico, funext_iff,
    pixel, sub_eq_iff_eq_add, Int.floor_eq_iff]
  refine forall_congr' fun t => ?_
  simp only [edge, sub_le_iff_le_add, div_le_iff₀ hn', lt_sub_iff_add_lt,
    lt_div_iff₀ hn']
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
  constructor <;> intro h <;> constructor <;> linarith

lemma pixel_mem {n : ℕ} (hn : 2 ≤ n) (y : Y) : pixel n y ∈ slab n ↔ y ∈ cube := by
  have hn' := cast_pos hn
  simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, mem_Ico, mem_slab, band,
    Finset.mem_Icc, pixel]
  refine forall_congr' fun t => ?_
  have h₁ : 0 ≤ ⌊(y t + 1/2)*n⌋ ↔ -(1:ℝ)/2 ≤ y t := by
    rw [Int.le_floor, Int.cast_zero, mul_nonneg_iff_of_pos_right hn']
    constructor <;> intro <;> linarith
  have h₂ : ⌊(y t + 1/2)*n⌋ < (n:ℤ) ↔ y t < 1/2 := by
    rw [Int.floor_lt, Int.cast_natCast, show (n:ℝ) = 1*n by simp]
    simp only [one_mul]
    constructor
    · intro h
      have := (mul_lt_mul_iff_left₀ hn').mp (show (y t + 1/2)*n < 1*n by simpa only [one_mul] using h)
      linarith
    · intro h
      simpa using (mul_lt_mul_of_pos_right (show y t + 1/2 < 1 by linarith) hn')
  rw [← h₁, ← h₂]
  omega

lemma tile_volume (n : ℕ) (j : L3) :
    volume (tile n j) = (ENNReal.ofReal (n:ℝ)⁻¹)^3 := by
  have h (z : ℤ) : edge n (z+1) - edge n z = (n:ℝ)⁻¹ := by
    unfold edge
    push_cast
    ring
  simp only [tile, volume_pi_pi, Real.volume_Ico, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def gridMean (n : ℕ) (f : L3 → E) := ((n:ℝ)^3)⁻¹ • ∑ j ∈ slab n, f j

def stepped (n : ℕ) (f : L3 → E) := cube.indicator (fun y => f (pixel n y))

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma step_sum {n : ℕ} (hn : 2 ≤ n) (f : L3 → E) (y : Y) :
    stepped n f y = ∑ j ∈ slab n, (tile n j).indicator (fun _ => f j) y := by
  simp only [stepped, indicator, pixel_iff hn, Finset.sum_ite_eq]
  split_ifs <;> first | rfl | simp_all [pixel_mem hn y]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma tile_integrable (n : ℕ) (j : L3) (e : E) :
    Integrable ((tile n j).indicator (fun _ => e)) := by
  apply (integrable_indicator_iff (tile_meas n j)).mpr
  exact integrableOn_const (by rw [tile_volume]; finiteness)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma step_integrable {n : ℕ} (hn : 2 ≤ n) (f : L3 → E) : Integrable (stepped n f) := by
  rw [show stepped n f = _ from funext (step_sum hn f)]
  exact integrable_finsetSum _ fun j _ => tile_integrable n j (f j)

lemma integral_step {n : ℕ} (hn : 2 ≤ n) (f : L3 → E) :
    (∫ y, stepped n f y) = gridMean n f := by
  rw [show stepped n f = _ from funext (step_sum hn f),
    integral_finsetSum _ (fun j _ => tile_integrable n j (f j)), gridMean, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (tile_meas n j), Measure.real, tile_volume,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), inv_pow]
end

end TruthMines.Results.WilsonThinSlope
