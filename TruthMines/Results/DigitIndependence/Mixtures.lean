module

public import TruthMines.Results.DigitIndependence.Separation
public import TruthMines.Results.DigitIndependence.Continuity

/-!
# Adjoining all rational blocks to the half-plane ring

Every finite family in the resulting ring admits a single independent
table after multiplication by a common denominator. The new coefficients
are still limits in a translated half-plane.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open scoped Classical

variable [Sampling] {w : Place ℚ} {c d : ℝ} {a : Limit}

def Mixture (w : Place ℚ) (d : ℝ) (a : Limit) :=
  ∃ (I : Type) (_ : Fintype I) (z b : I → Limit),
    (∀ i, z i ∈ blocks) ∧ (∀ i, b i ∈ halfPlane w d) ∧ (∑ i, z i * b i) = a

theorem single_mixture {u v : Limit} (hu : u ∈ blocks) (hv : v ∈ halfPlane w d) :
    Mixture w d (u*v) :=
  ⟨Unit,inferInstance,fun _ => u,fun _ => v,fun _ => hu,fun _ => hv,by simp⟩

theorem block_mixture (w : Place ℚ) (d : ℝ) (ha : a ∈ blocks) : Mixture w d a := by
  simpa using single_mixture ha (halfPlane w d).one_mem

def mixed (w : Place ℚ) (d : ℝ) : Subalgebra ℚ Limit where
  carrier := {a | Mixture w d a}
  zero_mem' := block_mixture _ _ blocks.zero_mem
  one_mem' := block_mixture _ _ blocks.one_mem
  algebraMap_mem' a := block_mixture _ _ (blocks.algebraMap_mem a)
  add_mem' := by
    rintro a b ⟨I,hI,u,x,hu,hx,rfl⟩ ⟨J,hJ,v,y,hv,hy,rfl⟩
    refine ⟨I ⊕ J,inferInstance,Sum.elim u v,Sum.elim x y,?_,?_,?_⟩
    · exact fun i => Sum.rec hu hv i
    · exact fun i => Sum.rec hx hy i
    · rw [Fintype.sum_sum_type]
      rfl
  mul_mem' := by
    rintro a b ⟨I,hI,u,x,hu,hx,rfl⟩ ⟨J,hJ,v,y,hv,hy,rfl⟩
    refine ⟨I × J,inferInstance,fun i => u i.1 * v i.2,fun i => x i.1 * y i.2,
      fun i => blocks.mul_mem (hu i.1) (hv i.2),
      fun i => (halfPlane w d).mul_mem (hx i.1) (hy i.2),?_⟩
    erw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mem_mixed : a ∈ mixed w d ↔ Mixture w d a := Iff.rfl

theorem blocks_le_mixed (w : Place ℚ) (d : ℝ) : blocks.toSubalgebra ≤ mixed w d :=
  fun _ h => block_mixture w d h

theorem halfPlane_le_mixed (w : Place ℚ) (d : ℝ) : halfPlane w d ≤ mixed w d := by
  intro x hx
  exact mem_mixed.mpr (by simpa using single_mixture blocks.one_mem hx)

abbrev MixedField (w : Place ℚ) (d : ℝ) := fractions (mixed w d)

theorem blocks_le_field (w : Place ℚ) (d : ℝ) : blocks ≤ MixedField w d :=
  fun _ h => in_fractions (blocks_le_mixed w d h)

theorem rational_le_mixed (w : Place ℚ) (c d : ℝ) : RationalField w c ≤ MixedField w d :=
  IntermediateField.adjoin_le_iff.mpr fun _ h =>
    blocks_le_field w d (all_le_blocks (sums_le_all w c h))

variable {I : Type} [Fintype I] {x : I → Limit}

theorem mixed_table (hx : ∀ i, x i ∈ mixed w d) :
    ∃ (J : Type) (_ : Fintype J) (z : J → Limit) (u : Limit) (b : I → J → Limit),
      (∀ j, z j ∈ blocks) ∧ IndependentOver (limits allSums) z ∧ u ≠ 0 ∧
        (∀ i j, b i j ∈ halfPlane w d) ∧ ∀ i, u * x i = ∑ j, z j * b i j := by
  choose A hA y p hy hp he using fun i => mem_mixed.mp (hx i)
  let := hA
  let f (s : (i : I) × A i) := y s.1 s.2
  obtain ⟨J,hJ,z,u,m,hz,hi,-,hu,hm,hf⟩ := independent_table allSums f
  have hz' (j : J) : z j ∈ blocks := by
    obtain ⟨⟨i,k⟩,h⟩ := hz j
    rw [← h]
    exact hy i k
  let b (i : I) (j : J) := ∑ k, m ⟨i,k⟩ j * p i k
  refine ⟨J,hJ,z,u,b,hz',hi.limits generated_all hz',hu,fun i j => ?_,fun i => ?_⟩
  · exact (halfPlane w d).sum_mem fun k _ =>
      (halfPlane w d).mul_mem (all_le_halfPlane _ _ (hm ⟨i,k⟩ j)) (hp i k)
  rw [← he i]
  unfold b
  erw [Finset.mul_sum]
  conv_rhs =>
    enter [2,j]
    erw [Finset.mul_sum]
  conv_rhs => erw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← mul_assoc,show u * y i k = _ from hf ⟨i,k⟩]
    erw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem separate_mixed (h : c < d) (hx : ∀ i, x i ∈ limits (sums w c))
    (hi : IndependentOver (sums w c) x) : IndependentOver (mixed w d) x := by
  intro a ha he i
  obtain ⟨J,hJ,z,u,b,hz,hz',hu,hb,hm⟩ := mixed_table ha
  have ht (j : J) : ∑ k, x k * b k j = 0 := by
    refine hz' (fun j => ∑ k, x k * b k j) (fun l => ?_) ?_ j
    · exact (limits allSums).sum_mem fun k _ => (limits allSums).mul_mem
        (limits_mono (sums_le_all w c) (hx k)) (halfPlane_le _ _ (hb k l))
    conv_lhs =>
      enter [2,k]
      erw [Finset.mul_sum]
    erw [Finset.sum_comm]
    calc
      _ = ∑ k, x k * (u * a k) := Finset.sum_congr rfl fun k _ => by
        rw [hm k]
        erw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
      _ = 0 := by
        simp_rw [mul_left_comm (x _) u]
        erw [← Finset.mul_sum,he,mul_zero]
  have hb' (j : J) : b i j = 0 := separate_halfPlane h hx hi _ (fun k => hb k j) (ht j) i
  apply (mul_eq_zero.mp _).resolve_left hu
  rw [hm]
  simp [hb']

end TruthMines.DigitIndependence
