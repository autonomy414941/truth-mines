import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false

/-!
# Torus Distance, Good-Times Sets, Signed Relations, and Fastest-Runner Spectral Gap

Foundational definitions and arithmetic exclusions for the Lonely Runner problem on ordered
positive integer speed tuples `0 < v₀ < v₁ < ⋯ < v_{k-1}`:

* `distInt x`: distance from `x : ℝ` to the nearest integer `ℤ`, characterized both as
  `min (Int.fract x) (1 - Int.fract x)` and as `inf_{z ∈ ℤ} |x - z|`, shown to be `1`-Lipschitz
  and linked directly to `sin²(π x)`, `cos²(π x)`, and `cos(2π x)`.
* `goodTimesOpen v δ` and `goodTimesClosed v δ`: Lebesgue-measurable subsets of `[0, 1)` where all
  `k` runners achieve simultaneous torus separation exceeding (or at least) `δ i`.
* `IsSignedRelation`, `IsOddSignedRelation`, and `NoOddSignedRelation`: integer relations with
  coefficients in `{-1, 0, 1}`.
* `fastest_runner_spectral_gap`: for `0 < v₀ < ⋯ < v_m` (`m ≥ 1`), every linear combination
  `∑_{j < m} ε_j v_j + r v_m` with `|ε_j| ≤ 1` and `|r| ≥ m` is strictly nonzero, creating a
  universal frequency gap on the fastest coordinate without extra hypotheses on `v`.
* `signed_relation_even_card_ge_four`: for distinct positive speeds without odd signed relations,
  every nonzero `{-1, 0, 1}`-relation has even support of size at least `4`.
-/

namespace TruthMines.LonelyRunnerSpectralGap

open scoped BigOperators
open MeasureTheory Set

/-! ### Distance to the nearest integer and trigonometric characterizations -/

/-- Distance from a real number `x` to the nearest integer `ℤ`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := by
  unfold distInt
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  unfold distInt
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma distInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distInt x ≤ |x - (z : ℝ)| := by
  unfold distInt
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases hz : z ≤ ⌊x⌋
  · have hzf : (z : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hz
    have hdiff : Int.fract x ≤ x - (z : ℝ) := by linarith
    exact le_trans (min_le_left _ _) (le_trans hdiff (le_abs_self _))
  · have hz' : ⌊x⌋ < z := not_le.mp hz
    have hz1 : ⌊x⌋ + 1 ≤ z := by omega
    have hzf : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz1
    have hdiff : 1 - Int.fract x ≤ (z : ℝ) - x := by linarith
    have habs : (z : ℝ) - x ≤ |x - (z : ℝ)| := by
      rw [← abs_neg, neg_sub]
      exact le_abs_self _
    exact le_trans (min_le_right _ _) (le_trans hdiff habs)

lemma exists_abs_sub_int_eq_distInt (x : ℝ) : ∃ z : ℤ, |x - (z : ℝ)| = distInt x := by
  unfold distInt
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases h : Int.fract x ≤ 1 - Int.fract x
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h]
    have hsub : x - (⌊x⌋ : ℝ) = Int.fract x := by linarith
    rw [hsub, abs_of_nonneg hf0]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right (le_of_lt (not_le.mp h)), Int.cast_add, Int.cast_one]
    have hsub : x - ((⌊x⌋ : ℝ) + 1) = -(1 - Int.fract x) := by linarith
    rw [hsub, abs_neg, abs_of_nonneg (by linarith)]

lemma le_distInt_iff_forall_int {δ x : ℝ} :
    δ ≤ distInt x ↔ ∀ z : ℤ, δ ≤ |x - (z : ℝ)| := by
  constructor
  · intro h z
    exact le_trans h (distInt_le_abs_sub_int x z)
  · intro h
    rcases exists_abs_sub_int_eq_distInt x with ⟨z, hz⟩
    rw [← hz]
    exact h z

lemma abs_distInt_sub_distInt_le (x y : ℝ) : |distInt x - distInt y| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases exists_abs_sub_int_eq_distInt y with ⟨z, hz⟩
    have h1 : distInt x ≤ |x - (z : ℝ)| := distInt_le_abs_sub_int x z
    have h2 : |x - (z : ℝ)| ≤ |x - y| + |y - (z : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - (z : ℝ))
    linarith
  · rcases exists_abs_sub_int_eq_distInt x with ⟨z, hz⟩
    have h1 : distInt y ≤ |y - (z : ℝ)| := distInt_le_abs_sub_int y z
    have h2 : |y - (z : ℝ)| ≤ |y - x| + |x - (z : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - (z : ℝ))
    rw [abs_sub_comm x y]
    linarith

lemma continuous_distInt : Continuous distInt := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (abs_distInt_sub_distInt_le y x) hy

lemma sin_sq_pi_eq_sin_sq_pi_distInt (x : ℝ) :
    Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * distInt x) ^ 2 := by
  rcases exists_abs_sub_int_eq_distInt x with ⟨z, hz⟩
  have h1 : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * (x - (z : ℝ))) ^ 2 := by
    have harg : Real.pi * x = Real.pi * (x - (z : ℝ)) + (z : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_add_int_mul_pi]
    have hneg : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
      rw [← zpow_natCast ((-1 : ℝ) ^ z) 2, ← zpow_mul, mul_comm z ((2 : ℕ) : ℤ), zpow_mul]
      norm_num
    linear_combination Real.sin (Real.pi * (x - (z : ℝ))) ^ 2 * hneg
  rw [h1, ← hz]
  rcases le_total 0 (x - (z : ℝ)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg, mul_neg, Real.sin_neg, neg_sq]

lemma cos_sq_pi_eq_cos_sq_pi_distInt (x : ℝ) :
    Real.cos (Real.pi * x) ^ 2 = Real.cos (Real.pi * distInt x) ^ 2 := by
  have h1 : Real.cos (Real.pi * x) ^ 2 = 1 - Real.sin (Real.pi * x) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (Real.pi * x)
  have h2 : Real.cos (Real.pi * distInt x) ^ 2 = 1 - Real.sin (Real.pi * distInt x) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (Real.pi * distInt x)
  rw [h1, h2, sin_sq_pi_eq_sin_sq_pi_distInt]

lemma cos_two_pi_eq_cos_two_pi_distInt (x : ℝ) :
    Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * distInt x) := by
  have h1 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [harg, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (Real.pi * x)
  have h2 : Real.cos (2 * Real.pi * distInt x) = 1 - 2 * Real.sin (Real.pi * distInt x) ^ 2 := by
    have harg : 2 * Real.pi * distInt x = 2 * (Real.pi * distInt x) := by ring
    rw [harg, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (Real.pi * distInt x)
  rw [h1, h2, sin_sq_pi_eq_sin_sq_pi_distInt]

lemma sin_pi_distInt_le_of_distInt_le {x δ : ℝ} (hδ : δ ≤ 1 / 2) (hx : distInt x ≤ δ) :
    Real.sin (Real.pi * distInt x) ≤ Real.sin (Real.pi * δ) := by
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · linarith [Real.pi_pos, mul_nonneg (le_of_lt Real.pi_pos) (distInt_nonneg x)]
  · nlinarith [Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left hx (le_of_lt Real.pi_pos)

lemma cos_pi_le_cos_pi_distInt_of_distInt_le {x δ : ℝ} (hδ : δ ≤ 1 / 2) (hx : distInt x ≤ δ) :
    Real.cos (Real.pi * δ) ≤ Real.cos (Real.pi * distInt x) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg (le_of_lt Real.pi_pos) (distInt_nonneg x)
  · nlinarith [Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left hx (le_of_lt Real.pi_pos)

lemma sin_sq_le_tan_sq_mul_cos_sq_of_distInt_le {x δ : ℝ}
    (hδ : δ < 1 / 2) (hx : distInt x ≤ δ) :
    Real.sin (Real.pi * x) ^ 2 ≤ Real.tan (Real.pi * δ) ^ 2 * Real.cos (Real.pi * x) ^ 2 := by
  have hδ0 : 0 ≤ δ := le_trans (distInt_nonneg x) hx
  rw [sin_sq_pi_eq_sin_sq_pi_distInt, cos_sq_pi_eq_cos_sq_pi_distInt, Real.tan_eq_sin_div_cos,
    div_pow]
  have hcos_pos : 0 < Real.cos (Real.pi * δ) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * distInt x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (le_of_lt Real.pi_pos) (distInt_nonneg x))
      (by nlinarith [Real.pi_pos, distInt_le_half x])
  have hsin_le : Real.sin (Real.pi * distInt x) ≤ Real.sin (Real.pi * δ) :=
    sin_pi_distInt_le_of_distInt_le (le_of_lt hδ) hx
  have hcos_le : Real.cos (Real.pi * δ) ≤ Real.cos (Real.pi * distInt x) :=
    cos_pi_le_cos_pi_distInt_of_distInt_le (le_of_lt hδ) hx
  have hsin_sq : Real.sin (Real.pi * distInt x) ^ 2 ≤ Real.sin (Real.pi * δ) ^ 2 :=
    pow_le_pow_left₀ hsin_nn hsin_le 2
  have hcos_sq : Real.cos (Real.pi * δ) ^ 2 ≤ Real.cos (Real.pi * distInt x) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hcos_pos) hcos_le 2
  have hratio : (1 : ℝ) ≤ Real.cos (Real.pi * distInt x) ^ 2 / Real.cos (Real.pi * δ) ^ 2 :=
    (one_le_div (sq_pos_of_pos hcos_pos)).2 hcos_sq
  calc
    Real.sin (Real.pi * distInt x) ^ 2
      ≤ Real.sin (Real.pi * δ) ^ 2 := hsin_sq
    _ ≤ Real.sin (Real.pi * δ) ^ 2 *
        (Real.cos (Real.pi * distInt x) ^ 2 / Real.cos (Real.pi * δ) ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) hratio
    _ = Real.sin (Real.pi * δ) ^ 2 / Real.cos (Real.pi * δ) ^ 2 *
        Real.cos (Real.pi * distInt x) ^ 2 := by ring

lemma cos_two_pi_le_of_distInt_le {x δ : ℝ} (hδ : δ ≤ 1 / 2) (hx : distInt x ≤ δ) :
    Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * x) := by
  rw [cos_two_pi_eq_cos_two_pi_distInt x]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · nlinarith [Real.pi_pos, distInt_nonneg x]
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-! ### Good-times sets and loneliness predicates -/

/-- Open good-times set on `[0, 1)`: times `t ∈ [0, 1)` where every runner `i` has torus distance
strictly greater than `δ i`. -/
def goodTimesOpen {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin k, δ i < distInt (t * (v i : ℝ))}

/-- Closed good-times set on `[0, 1)`: times `t ∈ [0, 1)` where every runner `i` has torus distance
at least `δ i`. -/
def goodTimesClosed {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) : Set ℝ :=
  {t ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin k, δ i ≤ distInt (t * (v i : ℝ))}

lemma goodTimesOpen_subset_goodTimesClosed {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) :
    goodTimesOpen v δ ⊆ goodTimesClosed v δ :=
  fun _ ht ↦ ⟨ht.1, fun i ↦ le_of_lt (ht.2 i)⟩

lemma goodTimesOpen_subset_Ico {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) :
    goodTimesOpen v δ ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ ht ↦ ht.1

lemma measurableSet_goodTimesOpen {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) :
    MeasurableSet (goodTimesOpen v δ) := by
  have h_eq : goodTimesOpen v δ =
      Set.Ico (0 : ℝ) 1 ∩ ⋂ i : Fin k, {t : ℝ | δ i < distInt (t * (v i : ℝ))} := by
    ext t
    simp [goodTimesOpen]
  rw [h_eq]
  refine MeasurableSet.inter measurableSet_Ico (MeasurableSet.iInter fun i ↦ ?_)
  exact (isOpen_lt continuous_const (continuous_distInt.comp (continuous_id.mul continuous_const))).measurableSet

lemma measurableSet_goodTimesClosed {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) :
    MeasurableSet (goodTimesClosed v δ) := by
  have h_eq : goodTimesClosed v δ =
      Set.Ico (0 : ℝ) 1 ∩ ⋂ i : Fin k, {t : ℝ | δ i ≤ distInt (t * (v i : ℝ))} := by
    ext t
    simp [goodTimesClosed]
  rw [h_eq]
  refine MeasurableSet.inter measurableSet_Ico (MeasurableSet.iInter fun i ↦ ?_)
  exact (isClosed_le continuous_const (continuous_distInt.comp (continuous_id.mul continuous_const))).measurableSet

/-- Upper bound `ML(v) ≤ δ` on the maximum simultaneous loneliness of `v`: at every time `t : ℝ`,
at least one runner lies within torus distance `δ` of the origin. -/
def MaxLonelinessAtMost {k : ℕ} (v : Fin k → ℤ) (δ : ℝ) : Prop :=
  ∀ t : ℝ, ∃ i : Fin k, distInt (t * (v i : ℝ)) ≤ δ

/-- Existence of a strict simultaneous lonely time `t ∈ [0, 1)` with `‖t v_i‖ > δ_i` for all `i`. -/
def HasStrictLonelyTime {k : ℕ} (v : Fin k → ℤ) (δ : Fin k → ℝ) : Prop :=
  ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin k, δ i < distInt (t * (v i : ℝ))

lemma not_maxLonelinessAtMost_of_hasStrictLonelyTime {k : ℕ} {v : Fin k → ℤ} {δ : ℝ}
    (h : HasStrictLonelyTime v (fun _ ↦ δ)) : ¬ MaxLonelinessAtMost v δ := by
  rcases h with ⟨t, _, ht⟩
  intro hml
  rcases hml t with ⟨i, hi⟩
  exact not_lt_of_ge hi (ht i)

lemma hasStrictLonelyTime_of_volume_pos {k : ℕ} {v : Fin k → ℤ} {δ : Fin k → ℝ}
    (hpos : 0 < (volume (goodTimesOpen v δ)).toReal) : HasStrictLonelyTime v δ := by
  have hne : (goodTimesOpen v δ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  rcases hne with ⟨t, ht⟩
  exact ⟨t, ht.1, ht.2⟩

/-! ### Signed relations and the fastest-runner spectral gap -/

/-- A vector `m : Fin k → ℤ` has entries in `{-1, 0, 1}`. -/
def IsSignedVec {k : ℕ} (m : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, m i = -1 ∨ m i = 0 ∨ m i = 1

lemma abs_le_one_of_isSignedVec {k : ℕ} {m : Fin k → ℤ} (hm : IsSignedVec m) (i : Fin k) :
    |m i| ≤ 1 := by
  rcases hm i with h | h | h <;> simp [h]

/-- Support `{i : m i ≠ 0}` of an integer vector `m : Fin k → ℤ`. -/
def signedSupport {k : ℕ} (m : Fin k → ℤ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ m i ≠ 0

/-- A nonzero `{-1, 0, 1}`-linear relation `∑ i, m i * v i = 0`. -/
def IsSignedRelation {k : ℕ} (v m : Fin k → ℤ) : Prop :=
  IsSignedVec m ∧ m ≠ 0 ∧ ∑ i : Fin k, m i * v i = 0

/-- An odd signed relation: a `{-1, 0, 1}`-linear relation of odd support cardinality. -/
def IsOddSignedRelation {k : ℕ} (v m : Fin k → ℤ) : Prop :=
  IsSignedRelation v m ∧ Odd (signedSupport m).card

/-- Absence of odd signed relations among the speeds `v`. -/
def NoOddSignedRelation {k : ℕ} (v : Fin k → ℤ) : Prop :=
  ∀ m : Fin k → ℤ, ¬ IsOddSignedRelation v m

/-- Dissociated (quasi-independent) speeds: absence of all nonzero `{-1, 0, 1}`-linear relations
among the speeds `v`. -/
def IsDissociated {k : ℕ} (v : Fin k → ℤ) : Prop :=
  ∀ m : Fin k → ℤ, ¬ IsSignedRelation v m

lemma noOddSignedRelation_of_isDissociated {k : ℕ} {v : Fin k → ℤ} (h : IsDissociated v) :
    NoOddSignedRelation v :=
  fun m hm ↦ h m hm.1

/-- Strictly increasing positive integer speeds `0 < v₀ < v₁ < ⋯ < v_{k-1}`. -/
def IsPositiveStrictMono {k : ℕ} (v : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, 0 < v i) ∧ StrictMono v

/-- **Fastest-Runner Spectral Gap Lemma**: for `m ≥ 1` and ordered positive integer speeds
`0 < v₀ < ⋯ < v_m`, no integer relation `∑_{j < m} ε_j v_j + r v_m = 0` can occur when
`|ε_j| ≤ 1` for all `j < m` and `|r| ≥ m`. -/
theorem fastest_runner_spectral_gap {m : ℕ} (hm : 1 ≤ m) {v : Fin (m + 1) → ℤ}
    (hv : IsPositiveStrictMono v) {ε : Fin m → ℤ} (hε : ∀ j : Fin m, |ε j| ≤ 1)
    {r : ℤ} (hr : (m : ℤ) ≤ |r|) :
    (∑ j : Fin m, ε j * v (Fin.castSucc j)) + r * v (Fin.last m) ≠ 0 := by
  have hv_last_pos : 0 < v (Fin.last m) := hv.1 (Fin.last m)
  have hterm : ∀ j : Fin m, |ε j * v (Fin.castSucc j)| ≤ v (Fin.last m) - 1 := by
    intro j
    have hvj_pos : 0 < v (Fin.castSucc j) := hv.1 (Fin.castSucc j)
    have hvj_lt : v (Fin.castSucc j) < v (Fin.last m) :=
      hv.2 (Fin.castSucc_lt_last j)
    rw [abs_mul, abs_of_pos hvj_pos]
    calc
      |ε j| * v (Fin.castSucc j) ≤ 1 * v (Fin.castSucc j) :=
        Int.mul_le_mul_of_nonneg_right (hε j) (le_of_lt hvj_pos)
      _ = v (Fin.castSucc j) := one_mul _
      _ ≤ v (Fin.last m) - 1 := by omega
  have hsum_abs :
      |∑ j : Fin m, ε j * v (Fin.castSucc j)| ≤ (m : ℤ) * (v (Fin.last m) - 1) := by
    calc
      |∑ j : Fin m, ε j * v (Fin.castSucc j)|
        ≤ ∑ j : Fin m, |ε j * v (Fin.castSucc j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (v (Fin.last m) - 1) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m : ℤ) * (v (Fin.last m) - 1) := by simp; ring
  have hstrict :
      |∑ j : Fin m, ε j * v (Fin.castSucc j)| < |r * v (Fin.last m)| := by
    rw [abs_mul, abs_of_pos hv_last_pos]
    have hm_pos : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hlt1 : (m : ℤ) * (v (Fin.last m) - 1) < (m : ℤ) * v (Fin.last m) := by nlinarith
    have hle2 : (m : ℤ) * v (Fin.last m) ≤ |r| * v (Fin.last m) :=
      Int.mul_le_mul_of_nonneg_right hr (le_of_lt hv_last_pos)
    exact lt_of_le_of_lt hsum_abs (lt_of_lt_of_le hlt1 hle2)
  intro heq
  have habs_eq : |∑ j : Fin m, ε j * v (Fin.castSucc j)| = |r * v (Fin.last m)| := by
    have hneg : ∑ j : Fin m, ε j * v (Fin.castSucc j) = -(r * v (Fin.last m)) := by omega
    rw [hneg, abs_neg]
  exact ne_of_lt hstrict habs_eq

/-- For distinct positive speeds without odd signed relations, every nonzero signed relation has
even support of cardinality at least `4` (excluding `|S| = 2`). -/
theorem signed_relation_even_card_ge_four {k : ℕ} {v m : Fin k → ℤ}
    (hv : IsPositiveStrictMono v) (hno : NoOddSignedRelation v) (hrel : IsSignedRelation v m) :
    Even (signedSupport m).card ∧ 4 ≤ (signedSupport m).card := by
  have heven : Even (signedSupport m).card := by
    rcases Nat.even_or_odd (signedSupport m).card with hev | hod
    · exact hev
    · exact (hno m ⟨hrel, hod⟩).elim
  refine ⟨heven, ?_⟩
  by_contra hnot4
  have hlt4 : (signedSupport m).card < 4 := not_le.mp hnot4
  rcases heven with ⟨c, hc⟩
  have hc_le : c ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le with rfl | rfl
  · have hempty : signedSupport m = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hrel.2.1
    ext i
    by_contra hmi
    have hmem : i ∈ signedSupport m := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  · have hcard2 : (signedSupport m).card = 2 := by omega
    rcases Finset.card_eq_two.mp hcard2 with ⟨i, j, hij, hsupp⟩
    have hsum_eq : ∑ l : Fin k, m l * v l = m i * v i + m j * v j := by
      have hsub : ∑ l : Fin k, m l * v l = ∑ l ∈ signedSupport m, m l * v l := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl
        have hzero : m l = 0 := by
          by_contra hnz
          exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hnz⟩)
        simp [hzero]
      rw [hsub, hsupp, Finset.sum_pair hij]
    have hpair_zero : m i * v i + m j * v j = 0 := by linarith [hrel.2.2]
    have hi_mem : i ∈ signedSupport m := by rw [hsupp]; exact Finset.mem_insert_self i {j}
    have hj_mem : j ∈ signedSupport m := by
      rw [hsupp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hmi_nz : m i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hmj_nz : m j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have hvi_pos : 0 < v i := hv.1 i
    have hvj_pos : 0 < v j := hv.1 j
    have hvi_ne_hvj : v i ≠ v j := hv.2.injective.ne hij
    rcases hrel.1 i with hi1 | hi0 | hi1 <;> rcases hrel.1 j with hj1 | hj0 | hj1
    · rw [hi1, hj1] at hpair_zero; omega
    · exact hmj_nz hj0
    · rw [hi1, hj1] at hpair_zero; apply hvi_ne_hvj; omega
    · exact hmi_nz hi0
    · exact hmi_nz hi0
    · exact hmi_nz hi0
    · rw [hi1, hj1] at hpair_zero; apply hvi_ne_hvj; omega
    · exact hmj_nz hj0
    · rw [hi1, hj1] at hpair_zero; omega

end TruthMines.LonelyRunnerSpectralGap
