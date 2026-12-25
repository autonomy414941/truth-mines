/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveIntegrationNaturality

/-! # Integral normalization from the explicit generic chart -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
universe u
variable (n : ℕ) (k : Type u) [Field k] {T X Y : Scheme.{u}} (π : T ⟶ X) (s : X ⟶ Spec (.of k)) (M : T.Modules)

/-- The restriction of a locally polarized bundle to an arbitrary base
again has actual polarized charts around all points, including nilpotents. -/
theorem polarizedCharts_baseChange (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasPolarizedChart n k π s M U.ι)
    (i : Y ⟶ X) (y : Y) : ∃ V : Y.Opens, y ∈ V ∧ HasPolarizedChart n k (pullback.snd π i) (i ≫ s)
      ((Scheme.Modules.pullback (pullback.fst π i)).obj M) V.ι := by
  obtain ⟨U,hy,HU⟩ := h (i y)
  exact ⟨i ⁻¹ᵁ U,hy,HU.baseChange n k π s M U.ι i _ (i ∣_ U) (morphismRestrict_ι i U)⟩

variable [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType s]
  [IsSeparated s] [IsProper π] [Flat π] (hr : FibersOfPureDimension π n) (hM : IsRankOneSchemeModule M)

/-- On integral bases and in the generic degree or above, the actual
moments are determined by any one chart containing the generic point. -/
theorem integrate_over_integral_top [IsIntegral X] (O : X.Opens) (hg : genericPoint X ∈ O)
    (HO : HasPolarizedChart n k π s M O.ι) (j : ℕ) (hj : j ≤ n) (a : Graded.Family s)
    (p : ℤ) (hp : (CycleDimensionFunction.ofField s).dim (genericPoint X) ≤ p) :
    Graded.integrate π s (π ≫ s) rfl hr hM j a p = (if j=n then a else 0) p := by
  have := noetherian_of_immersion O.ι
  let i := O.ι
  let l := pullback.fst π i
  let q := pullback.snd π i
  have := noetherian_of_immersion l
  let sq := IsPullback.of_hasPullback π i
  let hq := ChowPush.pureDimension_of_cartesian sq hr
  let t := π ≫ s
  let y := i ≫ s
  let v := q ≫ y
  have el : l ≫ t = v := by dsimp only [t,v,y]; rw [← Category.assoc,pullback.condition,Category.assoc]
  have H := Graded.integrate_restrict sq s y rfl t rfl v el rfl hr hq hM j a
  have J := HO.integration n k π s M i hM hq j hj (Graded.restrict i s y rfl a)
  have eq := H.trans J
  apply top_restriction_injective s O hg p hp
  rw [← Graded.restrict_apply i s p,← Graded.restrict_apply i s p]
  rw [eq]
  by_cases h : j=n <;> simp [h,y]

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
