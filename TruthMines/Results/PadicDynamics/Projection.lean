module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.LocalRates
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Tables
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Projecting a multiplication table

When the blocks are free over the ring of shifts, the row identities
split up by block. A dependence after deleting columns would survive
projection to any one block. The price for assessing the columns
before projection is bounded by the heights of the blocks alone.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Fintype A] [Sampling]
  {x c : A → ℕ → K}

abbrev ProductTable (x c : A → ℕ → K) :=
  Table x (fun _ : Unit => ∑ a, x a * c a)

private def extract (T : ProductTable x c) (a : A) (j : T.J) : K →ₗ[K] K :=
  if T.a j = a then LinearMap.id else 0

variable {S : Submonoid (ℕ → K)}

private theorem project (hx : FreeOn S x) (hc : ∀ a, c a ∈ coeffOn S)
    (T : ProductTable x c) (hu : ∀ i, T.u i ∈ S) (ht : ∀ j, T.t j ∈ S) (a : A) :
    ∀ᶠ n in along, ∀ i, (∑ j, extract T a j (T.C () i j) * T.t j n) = c a n * T.u i n := by
  refine eventually_all.mpr fun i => ?_
  let d (b : A) : ℕ → K := ∑ j, extract T b j (T.C () i j) • T.t j
  have hd (b : A) : d b ∈ coeffOn S :=
    Submodule.sum_mem _ fun j _ => (coeffOn S).smul_mem _ (Submodule.subset_span (ht j))
  have he : atScale (∑ b, x b * (d b - c b * T.u i)) = atScale 0 := by
    apply atScale_eq.mpr
    filter_upwards [T.eval] with n hn
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, Pi.sub_apply,
      Pi.zero_apply, sub_eq_zero, Pi.mul_apply, ← hn () i]
    simp only [d, Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsel (b : A) (z : K) : extract T b j z = if T.a j = b then z else 0 := by
      unfold extract; split <;> rfl
    simp only [hsel,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      T.decomp, Pi.mul_apply]
    ring
  rw [map_zero] at he
  have h := hx _ (fun b => (coeffOn S).sub_mem (hd b)
    (coeffOn_mul (hc b) (Submodule.subset_span (hu i)))) he a
  rw [map_sub,sub_eq_zero] at h
  filter_upwards [atScale_eq.mp h] with n hn
  simpa only [d, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] using hn

theorem projected_restrictions_on (v : Place K) (hx : FreeOn S x) (hc : ∀ a, c a ∈ coeffOn S)
    (T : ProductTable x c) (hu : ∀ i, T.u i ∈ S) (ht : ∀ j, T.t j ∈ S) (a : A) {R H : ℝ} (hl : ¬ Tiny v R (c a))
    (hh : ∀ᶠ n in along, (∑ i, height (x i n)) ≤ H * n) :
    ∀ᶠ n in along, ∀ (X : Set T.I) (Y : Set T.J) (r : ℝ),
      (∀ i ∈ X, r < localSize v (T.u i n) - (v.weight * R + 2 + H) * n) →
      (∀ j ∉ Y, localSize v (T.v j n) ≤ r) →
      LinearIndependent K (fun i : X => fun j : Y => T.C () i j) := by
  have hr := independent_at_image v T.shift T.left (T.C ()) (extract T a) T.t (c a)
    (large_of_not_tiny hl) (project hx hc T hu ht a)
  have hz : ∀ᶠ n in along, ∀ j, T.v j n ≠ 0 :=
    eventually_all.mpr fun j => ne_along (T.right.ne_zero j)
  filter_upwards [hr,hh,hz] with n hn hh' hz' X Y r hX hY
  apply hn X Y (r + H * n)
  · intro i hi
    linarith only [hX i hi]
  · intro j hj
    have hl := hY j hj
    have hne := hz' j
    rw [T.decomp, Pi.mul_apply] at hne hl
    have hj' : height (x (T.a j) n) ≤ H * n := le_trans
      (Finset.single_le_sum (f := fun i => height (x i n)) (fun _ _ => height_nonneg _)
        (Finset.mem_univ _)) hh'
    rw [localSize_mul v (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hl
    linarith only [hl,hj',(TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights.localSize_height v (x (T.a j) n)).1]

theorem projected_restrictions (v : Place K) (hx : Free x) (hc : ∀ a, c a ∈ coeff K)
    (T : ProductTable x c) (a : A) {R H : ℝ} (hl : ¬ Tiny v R (c a))
    (hh : ∀ᶠ n in along, (∑ i, height (x i n)) ≤ H * n) :
    ∀ᶠ n in along, ∀ (X : Set T.I) (Y : Set T.J) (r : ℝ),
      (∀ i ∈ X, r < localSize v (T.u i n) - (v.weight * R + 2 + H) * n) →
      (∀ j ∉ Y, localSize v (T.v j n) ≤ r) →
      LinearIndependent K (fun i : X => fun j : Y => T.C () i j) :=
  projected_restrictions_on (S := shifts K) v hx hc T T.shift T.factor a hl hh

end TruthMines.PadicDynamics
