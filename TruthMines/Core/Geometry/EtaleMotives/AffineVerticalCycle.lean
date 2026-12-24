/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.AffineBundleChow

/-! # Vertical divisors on the affine-line bundle

Every vertical codimension-one point of a relative affine line over an
integral scheme is the generic point of the entire line over its image.
No smoothness or normality is needed on the base; its vertical coefficient
therefore comes from a point cycle downstairs with no multiplicity factor.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem cycleExtend_pointBasisOne [CompactSpace X] [CompactSpace Y] (e : X ↪ Y) (x : X) :
    cycleExtend e (pointBasisOne X x) = pointBasisOne Y (e x) := by
  apply (cycleFiniteEquiv Y).injective
  simp [pointBasisOne,cycleExtend,Finsupp.mapDomain_single]

theorem fiberPullCycle_pointBasisOne (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j]
    [CompactSpace X] [CompactSpace Y] (y : Y) :
    fiberPullCycle j (pointBasisOne Y y) = fiberPointCycle j y := by
  simp [fiberPullCycle,pointBasisOne,extendPointCycles]

/-- An integral point fibre as a cycle is a single copy of its generic
point; this is deduced from the genuine fundamental multiplicity. -/
theorem fiberPullCycle_point_of_integral (j : X ⟶ Y) [LocallyOfFiniteType j] [QuasiCompact j]
    [CompactSpace X] [CompactSpace Y] (y : Y) [IsIntegral (j.fiber y)] :
    fiberPullCycle j (pointBasisOne Y y) = pointBasisOne X (j.fiberι y (genericPoint (j.fiber y))) := by
  have := fiber_noetherian j y
  rw [fiberPullCycle_pointBasisOne]
  change cycleExtend (X := j.fiber y) (Y := X) ⟨j.fiberι y,(j.fiberι y).isEmbedding.injective⟩
    (fundamentalCycle _) = _
  rw [fundamentalCycle_eq_pointBasisOne]
  exact cycleExtend_pointBasisOne _ _

private theorem dim_lt_generic [IsIntegral X] (δ : CycleDimensionFunction X) (x : X) (hx : x ≠ genericPoint X) :
    δ.dim x < δ.dim (genericPoint X) := by
  have h : x ≤ genericPoint X := Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ x))
  apply δ.strictMono (lt_of_le_not_ge h ?_)
  intro hh
  exact hx ((Scheme.le_iff_specializes.mp hh).antisymm (Scheme.le_iff_specializes.mp h)).eq

variable (n : Type u) [Unique n]

private theorem pureLine (S : Scheme.{u}) : FibersOfPureDimension (𝔸(n; S) ↘ S) 1 := by
  simpa only [Nat.card_unique] using affineBundle_pureDimension n S

set_option backward.isDefEq.respectTransparency.types false in
private theorem degree_zero_of_nongeneric_fiber (y : X) (w : (𝔸(n; X) ↘ X).fiber y)
    (hw : w ≠ genericPoint ((𝔸(n; X) ↘ X).fiber y)) :
    (@CycleDimensionFunction.ofField (X.residueField y) _ _ ((𝔸(n; X) ↘ X).fiberToSpecResidueField y)
      (fiber_locallyOfFiniteType _ _)).dim w = 0 := by
  let j := 𝔸(n; X) ↘ X
  let δ := @CycleDimensionFunction.ofField (X.residueField y) _ _ (j.fiberToSpecResidueField y)
    (fiber_locallyOfFiniteType j y)
  let e := genericPoint (j.fiber y)
  have he : e ∈ genericPoints (j.fiber y) := by simp [e,genericPoints_eq_singleton]
  have h1 : δ.dim e = 1 := pureLine n X y ⟨e,he⟩
  have hlt := dim_lt_generic δ w hw
  have hnn : 0 ≤ δ.dim w := Int.natCast_nonneg _
  change δ.dim w = 0
  change δ.dim (genericPoint _) = 1 at h1
  omega

/-- Classification of all vertical codimension-one components of the line
bundle over an integral finite-type scheme over a field. Their images are
not assumed normal, smooth, or closed. -/
theorem affineLine_vertical_full_fiber [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (t : 𝔸(n; X)) (hv : (𝔸(n; X) ↘ X) t ≠ genericPoint X) (hc : coheight t = 1) :
    t = (𝔸(n; X) ↘ X).fiberι ((𝔸(n; X) ↘ X) t) (genericPoint ((𝔸(n; X) ↘ X).fiber ((𝔸(n; X) ↘ X) t))) := by
  let j := 𝔸(n; X) ↘ X
  let y := j t
  let w := j.asFiber t
  let δ := CycleDimensionFunction.ofField f
  let Δ := CycleDimensionFunction.ofField (j ≫ f)
  let d := genericFieldDimension f
  have hp := pureFieldDimension_flat_integral j f (pureLine n X)
  have he := coheight_eq_complement_degree (j ≫ f) hp t
  rw [hc] at he
  have he' : (1 : ℕ) = ((d+1 : ℕ) - Δ.dim t : ℤ).toNat := by exact_mod_cast he
  have hdim : Δ.dim t = (d : ℤ) := by push_cast at he'; omega
  have hlt : δ.dim y < (d : ℤ) := dim_lt_generic δ y hv
  have hw : w = genericPoint (j.fiber y) := by
    by_contra hn
    have h0 := degree_zero_of_nongeneric_fiber n y w hn
    have h := fieldDimension_fiber j f y w
    have h' : Δ.dim t = δ.dim y + 0 := by
      rw [h0] at h
      exact (congrArg Δ.dim (j.fiberι_asFiber t)).symm.trans h
    omega
  exact (j.fiberι_asFiber t).symm.trans (congrArg (j.fiberι y) hw)

end TruthMines.Core.Geometry.EtaleMotives
