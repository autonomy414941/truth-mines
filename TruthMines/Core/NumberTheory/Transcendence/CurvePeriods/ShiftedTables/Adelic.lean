module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Sequences
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.SinglePlaceForms

/-!
# The cost of testing a basis of shifted blocks

For a fixed change of basis over the curve-period field, the total
improvement in the archimedean logarithms is bounded in terms of just
the heights of the underlying blocks. For pure shifts even an individual
form cannot improve on any coordinate it uses by a positive linear margin.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.SinglePlaceForms

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory Arith Transcendence.CurvePeriods
open Filter Real
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]

/-- Local weight of the chosen embedding, independent of the marked set. -/
def mass : ℝ := (Place.inf (.mk (algebraMap K ℂ))).weight

theorem mass_pos : 0 < mass K := Place.weight_pos _

def logSize (z : ℂ) : ℝ := mass K * log ‖z‖

theorem logSize_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    logSize K (z * w) = logSize K z + logSize K w := by
  rw [logSize, logSize, logSize, norm_mul, log_mul (norm_ne_zero_iff.mpr hz)
    (norm_ne_zero_iff.mpr hw), mul_add]

variable {K} {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [Sampling]

def lin (b : J → ℂ) (v : J → K) : ℂ := ∑ j, b j * algebraMap K ℂ (v j)

omit [Algebra K ℂ] in
private theorem proj_bound [Nonempty J] {v : J → ℕ → K}
    (hi : LinearIndependent K (atScale ∘ v)) (hv : ∀ j, Moderate (v j)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, projHt (fun j => v j n) ≤ B * n := by
  obtain ⟨B,hB,h⟩ := height_sum hv
  refine ⟨B,hB,?_⟩
  filter_upwards [h, (escapes hi).eventually_ne] with n hn hn'
  exact (projHt_le_heights hn').trans hn

omit [Algebra K ℂ] in
theorem common_marks_at (v : Place K) {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K) :
    ∃ S : Marks K, v ∈ S ∧ ∀ i n, Supported S (u i n) := by
  obtain ⟨S,hS⟩ := common_marks hu
  cases v with
  | inf w => exact ⟨S,trivial,hS⟩
  | fin w =>
    refine ⟨⟨insert w S.finite⟩, Finset.mem_insert_self .., fun i n =>
      ⟨(hS i n).ne, fun v hv => (hS i n).out v (fun h => hv ?_)⟩⟩
    cases v with
    | inf z => trivial
    | fin z => exact Finset.mem_insert_of_mem h

omit [Algebra K ℂ] in
theorem shift_lower_eps (v : Place K) {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : LinearIndependent K (atScale ∘ u)) (b : I → K) (i : I) (hb : b i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in along, (∑ k, b k * u k n) ≠ 0 ∧
      localSize v (u i n) ≤ localSize v (∑ k, b k * u k n) + δ * n := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨B,hB,hHt⟩ := proj_bound hi (fun j => (hu j).1)
  obtain ⟨S,hv,hS⟩ := common_marks_at v hu
  obtain ⟨σ,hσ⟩ := realize v
  let w : S := ⟨v,hv⟩
  have ht := one_form (escapes hi) scale_tendsto hB hHt w σ hσ
    (σ ∘ b) (fun j => mem_coeffField (b := v.base) σ (b j)) i
    ((map_ne_zero_iff σ σ.injective).mpr hb) hδ
  filter_upwards [ht] with n hn
  have he : (∑ j, (σ ∘ b) j * σ (u j n)) = σ (∑ j, b j * u j n) := by simp
  have hn' := hn.2 (fun _ => 1) (fun j => u j n) (fun _ => (one_mul _).symm)
    (fun j => hS j n)
  have hp : 0 < ‖(∑ j, (σ ∘ b) j * σ (u j n))‖ := hn.1
  rw [he, norm_pos_iff] at hp
  refine ⟨fun h => hp (by rw [h, map_zero]), ?_⟩
  erw [he, hσ] at hn'
  simp only [height_one, Finset.sum_const_zero, mul_zero, add_zero] at hn'
  exact hn'

omit [Algebra K ℂ] in
theorem shift_lower_at (v : Place K) {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : LinearIndependent K (atScale ∘ u)) (b : I → K) (i : I) (hb : b i ≠ 0) :
    ∀ᶠ n in along, (∑ k, b k * u k n) ≠ 0 ∧
      localSize v (u i n) ≤ localSize v (∑ k, b k * u k n) + n := by
  simpa only [one_mul] using shift_lower_eps v hu hi b i hb zero_lt_one

omit [Algebra K ℂ] in
theorem basis_upper_at (w : Place K) [Nonempty J] {v : J → ℕ → K}
    (hi : LinearIndependent K (atScale ∘ v))
    {x : A → ℕ → K} (hx : ∀ i, Moderate (x i)) (a : J → A)
    {t : J → ℕ → K} (ht : ∀ j, t j ∈ shifts K) (hv : ∀ j, v j = x (a j) * t j)
    (M : J → J → K) (h : LinearIndependent K M) :
    ∀ᶠ n in along, (∀ j, (∑ k, M j k * v k n) ≠ 0) ∧
      (∑ j, localSize w (v j n)) - (∑ j, localSize w (∑ k, M j k * v k n)) ≤
        2 * Fintype.card J * (∑ i, height (x i n)) + n := by
  obtain ⟨B,hB,hHt⟩ := proj_bound hi (fun j => hv j ▸ (hx (a j)).mul (ht j).1)
  obtain ⟨S,hw,hS⟩ := common_marks_at w ht
  obtain ⟨σ,hσ⟩ := realize w
  have hσM : LinearIndependent (closureAt w.base) (σ.mapMatrix (Matrix.of M)).row := by
    rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, ← σ.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of M)).mp h)).map σ
  have hm := matrix_forms (escapes hi) scale_tendsto hB hHt (S := S) ⟨w,hw⟩ σ hσ
    (fun j k => σ (M j k)) (fun j k => mem_coeffField (b := w.base) σ (M j k))
    hσM zero_lt_one A a
  filter_upwards [hm] with n hn
  have hb := hn.2 (fun i => x i n) (fun j => t j n) (fun j => congrFun (hv j) n)
    (fun j => hS j n)
  have he (j) : (∑ k, σ (M j k) * σ (v k n)) = σ (∑ k, M j k * v k n) := by simp
  refine ⟨fun j hz => ?_, ?_⟩
  · have hh := hn.1 j
    rw [he, hz, map_zero, norm_zero] at hh
    exact lt_irrefl _ hh
  simp_rw [he, hσ] at hb
  refine hb.trans ?_
  have hle : (∑ j, height (x (a j) n)) ≤ (Fintype.card J : ℝ) * ∑ i, height (x i n) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun i => height (x i n))
      (fun _ _ => height_nonneg _) (Finset.mem_univ _)
  linarith only [hle]

theorem basis_upper [Nonempty J] {v : J → ℕ → K} (hi : LinearIndependent K (atScale ∘ v))
    {x : A → ℕ → K} (hx : ∀ i, Moderate (x i)) (a : J → A)
    {t : J → ℕ → K} (ht : ∀ j, t j ∈ shifts K) (hv : ∀ j, v j = x (a j) * t j)
    (M : J → J → ℂ) (hM : ∀ j k, M j k ∈ PeriodComplex) (h : LinearIndependent ℂ M) :
    ∀ᶠ n in along, (∀ j, lin (M j) (fun k => v k n) ≠ 0) ∧
      (∑ j, logSize K (algebraMap K ℂ (v j n))) -
        (∑ j, logSize K (lin (M j) (fun k => v k n))) ≤
        2 * Fintype.card J * (∑ i, height (x i n)) + n := by
  obtain ⟨B,hB,hHt⟩ := proj_bound hi (fun j => hv j ▸ (hx (a j)).mul (ht j).1)
  obtain ⟨S,hS⟩ := common_marks ht
  let σ := algebraMap K ℂ
  let w := evaluation S σ
  have hm := matrix_forms (escapes hi) scale_tendsto hB hHt w σ (fun _ => rfl)
    M hM h zero_lt_one A a
  filter_upwards [hm] with n hn
  refine ⟨fun j => norm_pos_iff.mp (hn.1 j), ?_⟩
  have hb := hn.2 (fun i => x i n) (fun j => t j n) (fun j => congrFun (hv j) n)
    (fun j => hS j n)
  refine hb.trans ?_
  have hle : (∑ j, height (x (a j) n)) ≤ (Fintype.card J : ℝ) * ∑ i, height (x i n) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun i => height (x i n))
      (fun _ _ => height_nonneg _) (Finset.mem_univ _)
  linarith only [hle]

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
