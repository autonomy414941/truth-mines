module

public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Finite products of zeros of an entire function

Remove any finite collection of zeros with their exact multiplicities.
The quotient is entire, and is nonzero throughout any disk whose zeros
were all included. Extra points with zero multiplicity do no harm.
-/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped Classical Topology

namespace TruthMines.ZetaMultiplicity

/-- Order as an integer, with the identically zero germ assigned order zero. -/
def vanish (f : ℂ → ℂ) (z : ℂ) : ℤ := (meromorphicOrderAt f z).untop₀

theorem cast_vanish {f : ℂ → ℂ} {z : ℂ} (h : meromorphicOrderAt f z ≠ ⊤) :
    (vanish f z : WithTop ℤ) = meromorphicOrderAt f z := by
  unfold vanish
  lift meromorphicOrderAt f z to ℤ using h with n
  simp

theorem vanish_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    vanish f z = 0 := by
  rw [vanish, hf.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz]
  rfl

theorem vanish_nonneg {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) : 0 ≤ vanish f z := by
  by_cases h : meromorphicOrderAt f z = ⊤
  · rw [vanish, h]; exact le_rfl
  · rw [← WithTop.coe_nonneg, cast_vanish h]
    exact hf.meromorphicOrderAt_nonneg

theorem finite_vanish {f : ℂ → ℂ} {S : Set ℂ} (hf : MeromorphicOn f S) (hS : IsCompact S) :
    {z ∈ S | vanish f z ≠ 0}.Finite := by
  refine ((MeromorphicOn.divisor f S).finiteSupport hS).subset ?_
  rintro z ⟨hz, h⟩
  change MeromorphicOn.divisor f S z ≠ 0
  rwa [hf.divisor_apply hz]

/-- An entire function with a nonzero value at the base point of the zero product. -/
structure Regular (f : ℂ → ℂ) : Prop where
  analytic : ∀ z, AnalyticAt ℂ f z
  base : f (-1) ≠ 0

namespace Regular

variable {f : ℂ → ℂ} (hf : Regular f)

include hf

theorem finite_order (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := by
  have hm : MeromorphicOn f univ := fun w _ => (hf.analytic w).meromorphicAt
  refine hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ (-1)) (mem_univ z) ?_
  rw [(hf.analytic _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf.base]
  exact WithTop.zero_ne_top

theorem vanish_iff (z : ℂ) : vanish f z = 0 ↔ f z ≠ 0 := by
  rw [← (hf.analytic _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff,
    ← cast_vanish (hf.finite_order z), WithTop.coe_eq_zero]

/-- The factor left after dividing by the indicated powers of linear factors. -/
theorem remove (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ (∀ z ∈ S, g z ≠ 0) ∧
      (∀ z, z ∉ S ∨ f z ≠ 0 → f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w) := by
  let d : ℂ → ℤ := fun z => if z ∈ S then vanish f z else 0
  have ds : support d ⊆ S := support_subset_iff'.mpr (fun z hz => ite_eq_right hz)
  have dd : d.HasFiniteSupport := S.finite_toSet.subset ds
  have d0 (z : ℂ) : 0 ≤ d z := by
    dsimp [d]
    split
    · exact vanish_nonneg (hf.analytic z)
    · exact le_rfl
  let P : ℂ → ℂ := ∏ᶠ w, (· - w) ^ d w
  have hP (z : ℂ) : AnalyticAt ℂ P z := FactorizedRational.analyticAt (d0 z)
  have hdiv : MeromorphicOn (f / P) univ :=
    fun z _ => (hf.analytic z).meromorphicAt.div (hP z).meromorphicAt
  let g := toMeromorphicNFOn (f / P) univ
  have hNF (z : ℂ) : MeromorphicNFAt g z :=
    meromorphicNFOn_toMeromorphicNFOn _ _ (mem_univ z)
  have hord (z : ℂ) : meromorphicOrderAt g z = ((vanish f z - d z : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr (hdiv.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)),
      meromorphicOrderAt_div (hf.analytic z).meromorphicAt (hP z).meromorphicAt,
      ← cast_vanish (hf.finite_order z)]
    rw [show meromorphicOrderAt P z = (d z : WithTop ℤ) from
      FactorizedRational.meromorphicOrderAt_eq d dd]
    rfl
  have hg (z : ℂ) : AnalyticAt ℂ g z := by
    rw [← (hNF z).meromorphicOrderAt_nonneg_iff_analyticAt, hord, WithTop.coe_nonneg]
    apply sub_nonneg.mpr
    dsimp [d]
    split
    · exact le_rfl
    · exact vanish_nonneg (hf.analytic z)
  refine ⟨g, hg, ?_, ?_⟩
  · intro z hz
    rw [← (hNF z).meromorphicOrderAt_eq_zero_iff, hord]
    simp [d, hz]
  · intro z hz
    have dz : d z = 0 := by
      rcases hz with h | h
      · exact ite_eq_right h
      · simp [d, (hf.vanish_iff _).mpr h]
    have pn : P z ≠ 0 := FactorizedRational.ne_zero dz
    have he : g z = (f / P) z := EventuallyEq.eq_of_nhds <|
      ((hg z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ((hf.analytic z).div (hP z) pn).continuousAt).mp
        (hdiv.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z))
    have pe : P z = ∏ w ∈ S, (z - w) ^ vanish f w := by
      unfold P
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by rwa [FactorizedRational.mulSupport]),
        Finset.prod_apply]
      apply Finset.prod_congr rfl
      intro w hw
      simp [d, hw]
    rw [← pe, he, Pi.div_apply, div_mul_cancel₀ _ pn]

end Regular
end TruthMines.ZetaMultiplicity
