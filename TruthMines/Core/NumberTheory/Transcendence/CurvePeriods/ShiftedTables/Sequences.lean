module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.GermCoordinates
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
public import Mathlib.Order.Filter.Germ.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Shared.SamplingScale
public import TruthMines.Core.NumberTheory.Transcendence.Shared.HeightScale

/-!
# Sequences over a number field

A shift is a sequence of S-units with logarithmic height at most linear
in the scale. The finite set of places may depend on the sequence.
Linear independence of germs makes all fixed exceptional subspaces
irrelevant along the chosen ultrafilter.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory Arith Transcendence.CurvePeriods
open Filter
open TruthMines.Core.NumberTheory.Transcendence.ExpScale (samplingScale)
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {K I : Type} [Field K] [Sampling]

abbrev atScale : (ℕ → K) →+* Germ along K := Germ.coeRingHom along

@[simp] theorem atScale_smul (c : K) (x : ℕ → K) :
    atScale (c • x) = c • atScale x := rfl

theorem atScale_eq {x y : ℕ → K} : atScale x = atScale y ↔ x =ᶠ[along] y :=
  Germ.coe_eq

theorem escapes [Fintype I] {x : I → ℕ → K} (hx : LinearIndependent K (atScale ∘ x)) :
    Escapes K (fun n i => x i n) along :=
  TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GermCoordinates.escape_germs (fun n i => x i n) hx

theorem scale_tendsto : Tendsto (fun n : ℕ => (n : ℝ)) along atTop :=
  samplingScale.tendsto

variable [NumberField K] {x y : ℕ → K}

/-- The shared linear-height predicate at the selected sampling scale. -/
abbrev Moderate (x : ℕ → K) : Prop := samplingScale.HeightO x

/-- The original explicit positive height bound, in the canonical scale. -/
theorem moderate_iff : Moderate x ↔
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, height (x n) ≤ B * n :=
  samplingScale.heightO_iff

theorem Moderate.mul (hx : Moderate x) (hy : Moderate y) : Moderate (x * y) :=
  TruthMines.Core.NumberTheory.Transcendence.ExpScale.HeightO.mul hx hy

theorem Moderate.add (hx : Moderate x) (hy : Moderate y) : Moderate (x + y) :=
  TruthMines.Core.NumberTheory.Transcendence.ExpScale.HeightO.add hx hy

theorem Moderate.sub (hx : Moderate x) (hy : Moderate y) : Moderate (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add (TruthMines.Core.NumberTheory.Transcendence.ExpScale.HeightO.neg hy)

theorem Moderate.const (x : K) : Moderate (fun _ => x) :=
  samplingScale.heightO_const x

theorem Moderate.inv (hx : Moderate x) : Moderate x⁻¹ :=
  TruthMines.Core.NumberTheory.Transcendence.ExpScale.HeightO.inv hx

theorem Moderate.sum [Fintype I] {a : I → ℕ → K} (ha : ∀ i, Moderate (a i)) :
    Moderate (∑ i, a i) := by
  suffices ∀ s : Finset I, Moderate (∑ i ∈ s, a i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Moderate.const 0
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (ha i).add ih

theorem height_sum [Fintype I] {x : I → ℕ → K} (h : ∀ i, Moderate (x i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, (∑ i, height (x i n)) ≤ B * n := by
  choose B hB hb using fun i => moderate_iff.mp (h i)
  have hp := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hB i).le
  refine ⟨(∑ i, B i) + 1,add_pos_of_nonneg_of_pos hp zero_lt_one, ?_⟩
  filter_upwards [eventually_all.mpr hb] with n hn
  rw [add_mul, Finset.sum_mul, one_mul]
  exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => hn i) (Nat.cast_nonneg _)

/-- Sequences of S-units of moderate height, closed under multiplication. -/
def shifts (K : Type) [Field K] [NumberField K] : Submonoid (ℕ → K) where
  carrier := {u | Moderate u ∧ (∀ n, u n ≠ 0) ∧
    ∀ᶠ v : Place K in cofinite, ∀ n, v.abv (u n) = 1}
  one_mem' := ⟨Moderate.const 1,fun _ => one_ne_zero, by simp⟩
  mul_mem' := by
    rintro u v ⟨hu,hu',hu''⟩ ⟨hv,hv',hv''⟩
    refine ⟨hu.mul hv, fun n => mul_ne_zero (hu' n) (hv' n), ?_⟩
    filter_upwards [hu'',hv''] with w hw hw' n
    rw [Pi.mul_apply, map_mul, hw, hw', one_mul]

theorem common_marks [Finite I] {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K) :
    ∃ S : Marks K, ∀ i n, Supported S (u i n) := by
  have h : ∀ᶠ v : FinPlace K in cofinite, ∀ i n, (Place.fin v).abv (u i n) = 1 :=
    eventually_all.mpr fun i => Place.eventually_iff_fin.mp (hu i).2.2
  have hf := eventually_cofinite.mp h
  refine ⟨⟨hf.toFinset⟩,fun i n => ⟨(hu i).2.1 n,fun v hv => ?_⟩⟩
  cases v with
  | inf w => exact (hv trivial).elim
  | fin w =>
    have h' : w ∉ hf.toFinset := hv
    exact (not_not.mp (mt hf.mem_toFinset.mpr h')) i n

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
