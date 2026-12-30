module

public import TruthMines.Results.LowComplexityNumbers.Width
public import TruthMines.Results.DigitIndependence.Blocks
public import TruthMines.Results.DigitIndependence.Written

/-!
# Eliminating a block with control at two places

Pivot on a coefficient of largest real rate in a relation of
bounded width at the second place. At infinity this never moves
a subordinate term up relative to the pivot. At the second place
the possible translations range over a short interval.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {A : Type} [Fintype A] {x : A → ℕ → ℚ} {w : Place ℚ}
  {H U r d R : ℝ} {P Q : ℝ → ℝ → Prop} {y : Limit}

/-- One fixed table of rational blocks and finitely many shifts per entry. -/
def Printed (x : A → ℕ → ℚ) (w : Place ℚ) (P : ℝ → ℝ → Prop) (y : Limit) :=
  Written w P (value ∘ x) y

theorem Printed.block (hy : Printed x w P y) (hx : ∀ i, Moderate (x i)) : y ∈ blocks := by
  obtain ⟨c,hc,rfl⟩ := hy
  exact IntermediateField.sum_mem _ fun a _ =>
    blocks.mul_mem (mem_blocks.mpr ⟨_,hx a,rfl⟩) (hc a).block

theorem shift_small {q : ℕ → ℚ} (hq : Moderate q) (hn : atScale q ≠ 0)
    (hy : y ∈ blocks) :
    Small (R + rate realPlace q) (y * value q) ↔ Small R y := by
  obtain ⟨a,ha,rfl⟩ := mem_blocks.mp hy
  by_cases h : atScale a = 0
  · rw [(value_eq_zero ha).mpr h,zero_mul]
    exact iff_of_true (Small.zero _) (Small.zero _)
  have he : atScale (a*q) ≠ 0 := by
    apply mt (value_eq_zero (ha.mul hq)).mpr
    rw [value_mul ha hq]
    exact mul_ne_zero (mt (value_eq_zero ha).mp h) (mt (value_eq_zero hq).mp hn)
  rw [← value_mul ha hq,value_small (ha.mul hq),value_small ha]
  constructor
  · intro hs
    have hu := hs.2 he
    rw [rate_mul _ ha hq he,add_lt_add_iff_right] at hu
    exact ⟨ha,fun _ => hu⟩
  · intro hs
    exact ⟨ha.mul hq,fun _ => by rw [rate_mul _ ha hq he]; exact add_lt_add_left (hs.2 h) _⟩

/-- All rates that can still contribute after a pivot. -/
def widened (P : ℝ → ℝ → Prop) (U r d u v : ℝ) :=
  ∃ a b, P a b ∧ u ≤ a+U ∧ r < v-b ∧ v-b ≤ r+d

theorem Budget.omit (hh : Budget x H) (i : A) :
    Budget (fun j : {j // j ≠ i} => x j) H := by
  filter_upwards [hh] with n hn
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j = i)] at hn
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => height_nonneg _)) hn

private theorem next_table {c : A → Limit} (i : A)
    (hc : ∀ a, InBand w (fun u v => u ≤ U ∧ r < v ∧ v ≤ r+d) (c a))
    (he : ∑ a, value (x a) * c a = 0) (hy : Printed x w P y) :
    Printed (fun j : {j // j ≠ i} => x j) w (widened P U r d) (y * c i) := by
  obtain ⟨b,hb,rfl⟩ := hy
  let f (a : A) := b a * c i - b i * c a
  refine ⟨fun j => f j,fun j => ?_,?_⟩
  · have hm (j k) : InBand w (widened P U r d) (b j * c k) := by
      refine (hb j).mul (hc k) ?_
      rintro u v u' v' h ⟨h₁,h₂,h₃⟩
      exact ⟨u,v,h,by linarith,by linarith,by linarith⟩
    exact (hm _ _).sub (hm _ _)
  have hs : (∑ j : {j // j ≠ i}, value (x j) * f j) = ∑ j, value (x j) * f j := by
    rw [← Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp)
      (fun j => value (x j) * f j)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [f]
  refine hs.trans ?_
  calc
    _ = (∑ a, value (x a) * b a) * c i - (∑ a, value (x a) * c a) * b i := by
      erw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by dsimp [f]; ring
    _ = _ := by rw [he,zero_mul,sub_zero]; rfl

theorem pivot (w : Place ℚ) (hH : 0 < H) (hh : Budget x H)
    (hd : 0 ≤ d) (hd' : 8 * Fintype.card A * H + 2 < w.weight * d)
    (h : ¬ Free x) :
    ∃ (i : A) (q : ℕ → ℚ) (r : ℝ), Moderate q ∧ atScale q ≠ 0 ∧
      ∀ P y, Printed x w P y → Printed (fun j : {j // j ≠ i} => x j) w
        (widened P (rate realPlace q) r d) (y * value q) := by
  obtain ⟨r,c,hc,hz,a,ha⟩ := short_relation w realPlace hH hh hd hd' h
  let s := Finset.univ.filter fun i => atScale (c i) ≠ 0
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => rate realPlace (c i))
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have hm (j) := coeff_moderate (band_coeff (hc j))
  refine ⟨i,c i,r,hm i,(Finset.mem_filter.mp hi).2,fun P y hy =>
    next_table (c := value ∘ c) i ?_ ?_ hy⟩
  · intro j
    by_cases hj : atScale (c j) = 0
    · rw [Function.comp_apply,(value_eq_zero (hm j)).mpr hj]
      exact InBand.zero
    obtain ⟨u,hu,he⟩ := tighten (hc j)
    have hji := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact ⟨u,band_le (fun _ _ h' => ⟨h'.2.1.trans hji,h'.1⟩) hu,
      (value_eq (coeff_moderate (band_coeff hu)) (hm j)).mpr he⟩
  · have hm' (j) := (hh.moderate hH j).mul (hm j)
    rw [← value_eq_zero (Moderate.sum hm'),value_sum hm'] at hz
    simpa only [Function.comp_apply,value_mul (hh.moderate hH _) (hm _)] using hz

end TruthMines.LowComplexityNumbers
