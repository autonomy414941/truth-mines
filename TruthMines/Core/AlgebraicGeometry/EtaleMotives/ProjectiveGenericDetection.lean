/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleCharts

/-! # Detection in the top rows of dimension-graded Chow groups

An open chart containing the generic point detects classes at or above
the dimension of an integral scheme. This does not assert open descent
in lower degrees, which would be false for Chow groups. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X] [IsIntegral X]

/-- Generic-open detection in the top and higher dimensions. The
complementary closed subscheme has no cycles at all in these rows. -/
theorem top_restriction_injective (O : X.Opens) (hg : genericPoint X ∈ O)
    (p : ℤ) (hp : (CycleDimensionFunction.ofField s).dim (genericPoint X) ≤ p) :
    letI := noetherian_of_immersion O.ι
    Function.Injective (fieldOpenChowRestrict s O.ι p) := by
  let δ := CycleDimensionFunction.ofField s
  change δ.dim (genericPoint X) ≤ p at hp
  let I := Scheme.IdealSheafData.vanishingIdeal O.compl
  let i := I.subschemeι
  have hcomp : Set.range i = (Set.range O.ι)ᶜ := by
    rw [Scheme.Opens.range_ι,I.range_subschemeι]; rfl
  have := noetherian_of_immersion i
  have := noetherian_of_immersion O.ι
  let R := fieldOpenChowRestrict s O.ι p
  have H : ∀ a : ChowGroup (.ofField (i ≫ s)) p, a = 0 := by
    intro a
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    rw [← map_zero (QuotientAddGroup.mk' _)]
    apply congrArg _
    apply Subtype.ext
    ext z
    by_contra hn
    have hd := (mem_degreeCycles _ _ _).mp c.prop z hn
    rw [← ofField_onClosed i s] at hd
    have hne : i z ≠ genericPoint X := by
      intro eq
      have hin : i z ∈ Set.range i := ⟨z,rfl⟩
      rw [hcomp,Scheme.Opens.range_ι] at hin
      exact hin (eq ▸ hg)
    have hlt := δ.dim_lt_generic (i z) hne
    change δ.dim (i z) = p at hd
    omega
  intro a b e
  have he : R (a-b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr e
  obtain ⟨z,hz⟩ := ((chow_localization_over_field s i O.ι hcomp p).1 (a-b)).mp he
  have hzero : a-b = 0 := hz.symm.trans (by rw [H z,map_zero])
  exact sub_eq_zero.mp hzero

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
