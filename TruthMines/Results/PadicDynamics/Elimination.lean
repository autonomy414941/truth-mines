module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.LocalRates
public import TruthMines.Core.Analysis.ExponentialGap

/-!
# Eliminating a dependent block

Pick a largest term of a nontrivial relation at the testing place and
clear the pivot coefficient throughout. The resulting block family is
shorter. All strict gaps persist, even if the pivot varies in size or
the scale of approximation changes.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open Core Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.Analysis
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Sampling] [Fintype A]
  {x p : A → ℕ → K} {y : ℕ → K} {v w : Place K}

def Approaches (v w : Place K) (x : A → ℕ → K) (y : ℕ → K) : Prop :=
  ∀ W : ℝ, 0 ≤ W → ∃ c : A → ℕ → K, (∀ a, c a ∈ coeff K) ∧
    Tiny v W (y - ∑ a, x a * c a) ∧ ∀ a, ExpGap w.abv along (x a * c a) y

/-- Choose among nonzero coefficients. If the blocks vanish in every
active term, any such coefficient will do. -/
theorem pivot (w : Place K) (x : A → ℕ → K) (hp : ∃ a, atScale (p a) ≠ 0) :
    ∃ j, atScale (p j) ≠ 0 ∧
      ∀ᶠ n in along, ∀ i, w.abv (x i n * p i n) ≤ w.abv (x j n * p j n) := by
  let S := Finset.univ.filter fun i => atScale (p i) ≠ 0
  obtain ⟨a,ha⟩ := hp
  have hs : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have hz : ∀ᶠ n in along, ∀ i, i ∉ S → p i n = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : atScale (p i) = 0
    · have he := atScale_eq.mp (h.trans (map_zero _).symm)
      exact he.mono fun _ hn _ => hn
    · exact .of_forall fun _ h' => (h' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).elim
  have h : ∀ᶠ n in along, ∃ j : S, ∀ i, w.abv (x i n * p i n) ≤ w.abv (x j n * p j n) := by
    filter_upwards [hz] with n hn
    obtain ⟨j,hj,h⟩ := S.exists_max_image (fun i => w.abv (x i n * p i n)) hs
    refine ⟨⟨j,hj⟩, fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact h i hi
    rw [hn i hi, mul_zero, map_zero]
    exact w.abv.nonneg _
  obtain ⟨j,hj⟩ := frequently_exists.mp h.frequently
  exact ⟨j,(Finset.mem_filter.mp j.property).2,Ultrafilter.frequently_iff_eventually.mp hj⟩

def reduce (p : A → ℕ → K) (j : A) (c : A → ℕ → K) (i : {i // i ≠ j}) : ℕ → K :=
  c i * p j - p i * c j

omit [Fintype A] in
theorem reduced_mem (hp : ∀ i, p i ∈ coeff K) (j : A) {c : A → ℕ → K}
    (hc : ∀ i, c i ∈ coeff K) (i : {i // i ≠ j}) : reduce p j c i ∈ coeff K :=
  (coeff K).sub_mem (coeff_mul (hc _) (hp _)) (coeff_mul (hp _) (hc _))

omit [NumberField K] in
theorem reduced_sum (he : atScale (∑ i, x i * p i) = 0) (j : A) (c : A → ℕ → K) :
    atScale (∑ i : {i // i ≠ j}, x i * reduce p j c i) =
      atScale ((∑ i, x i * c i) * p j) := by
  have h : (∑ i, x i * (c i * p j - p i * c j)) =
      (∑ i, x i * c i) * p j - (∑ i, x i * p i) * c j := by
    simp only [Finset.sum_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, mul_comm (c j), sub_self, mul_zero, zero_add] at h
  unfold reduce
  rw [h, map_sub, map_mul atScale _ (c j), he, zero_mul, sub_zero]

theorem Approaches.reduce (h : Approaches v w x y) (hp : ∀ i, p i ∈ coeff K)
    (he : atScale (∑ i, x i * p i) = 0) (j : A)
    (hj : ∀ᶠ n in along, ∀ i, w.abv (x i n * p i n) ≤ w.abv (x j n * p j n)) :
    Approaches v w (fun i : {i // i ≠ j} => x i) (y * p j) := by
  intro W hW
  obtain ⟨B,hB,hb⟩ := moderate_bound v (coeff_moderate (hp j))
  obtain ⟨c,hc,ht,hg⟩ := h (W+B) (by positivity)
  refine ⟨PadicDynamics.reduce p j c, reduced_mem hp j hc, ?_, fun i => ?_⟩
  · apply (ht.mul hb).congr
    apply atScale_eq.mp
    rw [sub_mul, map_sub, map_sub, reduced_sum he j c]
  · unfold PadicDynamics.reduce
    rw [mul_sub, ← mul_assoc, ← mul_assoc]
    refine ((hg i).mul (p j)).sub (((hg j).mul (p j)).of_le ?_) along_le
    filter_upwards [hj] with n hn
    simp only [Pi.mul_apply]
    rw [mul_right_comm (x j n), map_mul, map_mul w.abv _ (c j n)]
    exact mul_le_mul_of_nonneg_right (hn i) (w.abv.nonneg _)

end TruthMines.PadicDynamics
