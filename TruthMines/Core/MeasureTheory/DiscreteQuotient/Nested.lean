/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.DiscreteQuotient
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Nested discrete quotient counting-fiber integration -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function _root_.MeasureTheory Topology
open scoped ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.DiscreteQuotient
namespace TruthMines.Core.MeasureTheory.DiscreteQuotient

variable {A : Type*} [Group A] (K : Subgroup A)

/-- Inverse-coset version of the native coset/subgroup factorization,
with the explicit multiplication formula needed for integration. -/
private def inverseFiber (q : A ⧸ K) : K ≃ {a : A // inverseCoset K a = q} :=
  Equiv.ofBijective (fun k => ⟨k.val*q.out⁻¹,by rw [inverseCoset_subgroup_mul K k,inverseCoset_out_inv]⟩) <| by
    constructor
    · intro a b h
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    · intro a
      obtain ⟨k,hk⟩ := (inverseCoset_eq_iff K q.out⁻¹ a.val).mp (by rw [inverseCoset_out_inv,a.property])
      exact ⟨k,Subtype.ext hk.symm⟩

private def inverseCosetEquiv : (Σ _q : A ⧸ K,K) ≃ A :=
  (Equiv.sigmaCongrRight (inverseFiber K)).trans (Equiv.sigmaFiberEquiv (inverseCoset K))

@[simp] private theorem inverseCosetEquiv_apply (q : A ⧸ K) (k : K) :
    inverseCosetEquiv K ⟨q,k⟩ = k.val*q.out⁻¹ := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
variable {B : Type*} [Group B] [Countable B] (i : B →* G) (hinj : Function.Injective i)
variable [DiscreteTopology (i.range)] [Countable (i.range)]
variable (J : Subgroup B)
variable [DiscreteTopology (J.map i)] [Countable (J.map i)]

private def mapSubgroupEquiv : J ≃* (J.map i) := J.equivMapOfInjective i hinj

include hinj
omit [Countable B] [DiscreteTopology (i.range)] [Countable (i.range)] [Countable (J.map i)] in
/-- The exact domain cutoff selects one and only one representative in
each relative coset. The function is invariant along the inner subgroup. -/
private theorem nested_indicator_tsum (f : G → ℝ≥0∞)
    (hi : ∀ (u : (J.map i)) g, f ((u : G)*g) = f g) (g : G) :
    (∑' γ : (i.range), (exactDomain (J.map i)).indicator f ((γ : G)*g)) =
      ∑' q : B ⧸ J, f (i q.out⁻¹*g) := by
  classical
  let R := inverseCosetEquiv J
  let e := mapSubgroupEquiv i hinj J
  calc
    _ = ∑' a : B, (exactDomain (J.map i)).indicator f (i a*g) :=
      ((Equiv.ofInjective i hinj).tsum_eq _).symm
    _ = ∑' z : Σ q : B ⧸ J,J, (exactDomain (J.map i)).indicator f (i (R z)*g) :=
      (R.tsum_eq _).symm
    _ = ∑' q : B ⧸ J, ∑' j : J, (exactDomain (J.map i)).indicator f (i j.val*(i q.out⁻¹*g)) := by
      rw [ENNReal.tsum_sigma']
      simp_rw [R,inverseCosetEquiv_apply,map_mul,mul_assoc]
    _ = _ := by
      apply tsum_congr
      intro q
      let x := i q.out⁻¹*g
      obtain ⟨u,hu,huniq⟩ := exactDomain_unique (J.map i) x
      let j := e.symm u
      have hj : (e j : G)*x ∈ exactDomain (J.map i) := by rwa [e.apply_symm_apply]
      rw [tsum_eq_single j]
      · change (exactDomain (J.map i)).indicator f ((e j : G)*x) = f x
        rw [Set.indicator_of_mem hj,hi]
      · intro j' hj'
        change (exactDomain (J.map i)).indicator f ((e j' : G)*x) = 0
        apply Set.indicator_of_notMem
        intro hmem
        exact hj' (e.injective ((huniq _ hmem).trans (e.apply_symm_apply u).symm))

omit [Countable B] [DiscreteTopology (i.range)] [Countable (i.range)] [Countable (J.map i)] in
/-- Relative-coset form of the fiber average. No compatible choice of
fundamental domains of the two groups is required. -/
theorem nested_leftAverage_projection (f : G → ℝ≥0∞) (hf : Measurable f)
    (hi : ∀ (u : (J.map i)) g, f ((u : G)*g) = f g) (g : G) :
    leftAverage (i.range) Measure.count ((exactDomain (J.map i)).indicator f) (inverseCoset (i.range) g) =
      ∑' q : B ⧸ J, f (i q.out⁻¹*g) := by
  rw [leftAverage_projection Measure.count (hf.indicator (measurableSet_exactDomain (J.map i))),lintegral_count]
  exact nested_indicator_tsum i hinj J f hi g

omit hinj
omit [Countable B] [Countable (J.map i)] in
/-- Fubini's formula for nested discrete subgroups with counting
normalization, using the exact domain of the inner subgroup. -/
theorem lintegral_nested_quotient (μ : Measure G) [μ.IsHaarMeasure]
    (f : G → ℝ≥0∞) (hf : Measurable f)
    (hi : ∀ (u : (J.map i)) g, f ((u : G)*g) = f g) :
    (∫⁻ q,descend (J.map i) f hi q ∂leftQuotientMeasure (J.map i) μ) =
      ∫⁻ q,leftAverage (i.range) Measure.count ((exactDomain (J.map i)).indicator f) q ∂leftQuotientMeasure (i.range) μ := by
  rw [show leftQuotientMeasure (J.map i) μ = (μ.restrict (exactDomain (J.map i))).map (inverseCoset (J.map i)) from rfl,lintegral_map (measurable_descend (J.map i) hf hi) (measurable_inverseCoset (J.map i))]
  simp_rw [descend_inverseCoset]
  rw [← lintegral_indicator (measurableSet_exactDomain (J.map i))]
  exact (lintegral_count_leftAverage (i.range) μ (hf.indicator (measurableSet_exactDomain (J.map i)))).symm

end TruthMines.Core.MeasureTheory.DiscreteQuotient
