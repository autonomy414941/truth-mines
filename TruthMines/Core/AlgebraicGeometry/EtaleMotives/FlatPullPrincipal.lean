/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullCycles
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatComponentDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension

/-! # Flat inverse image of a principal divisor
The fibre cycle of a principal divisor on an integral scheme is the sum
of principal divisors on the potentially nonreduced inverse image, with
their full generic lengths. Equality is on cycles, before passing to Chow.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {T X : Scheme.{u}}
variable (j : T ⟶ X) [LocallyOfFiniteType j] [_root_.AlgebraicGeometry.Flat j]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- Every generic point on a flat finite-type family above an integral base
has the expected absolute dimension when the fibres are pure-dimensional. -/
theorem pureFieldDimension_flat_integral [IsIntegral X]
    {r : ℕ} (hr : FibersOfPureDimension j r) :
    PureFieldDimension (j ≫ f) (genericFieldDimension f + r) := by
  intro z
  let w := j.asFiber z.val
  have hz := coheight_eq_zero_of_component_generic z.prop
  have hfw : w ∈ genericPoints (j.fiber (j z.val)) := (mem_genericPoints_iff_coheight_zero w).mpr
    (coheight_zero_of_image (j.fiberι (j z.val)) w (by simpa only [w,Scheme.Hom.fiberι_asFiber] using hz))
  have hgen : j z.val = genericPoint X := by
    simpa only [Scheme.Hom.comp_apply,pointClosure_generic] using flat_component_generic j z
  have hd := fieldDimension_at_fiber_component j f hr (j z.val) ⟨w,hfw⟩
  rw [Nat.cast_add]
  change (CycleDimensionFunction.ofField (j ≫ f)).dim z.val =
    (CycleDimensionFunction.ofField f).dim (genericPoint X) + r
  simpa only [w,Scheme.Hom.fiberι_asFiber,hgen] using hd

/-- Codimension form used for comparing the general flat pullback theorem with existing exterior products. -/
theorem fiberPullCycle_principal_of_degree [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian T] [QuasiCompact j]
    {d : ℕ} (hp : PureFieldDimension (j ≫ f) d) (q : X.functionField) (hq : q ≠ 0)
    (he' : fiberPullCycle j (principalCycle q) ∈ degreeCycles (.ofField (j ≫ f)) ((d : ℤ)-1)) :
    fiberPullCycle j (principalCycle q) = flatComponentDivisor j q := by
  have hd (η : genericPoints T) :
      (CycleDimensionFunction.ofField (j ≫ f)).dim η.val = (d : ℤ) - 1 + 1 := by
    rw [sub_add_cancel]
    exact hp η
  obtain ⟨s,hs,_⟩ := flatComponentDivisor_is_relation j (.ofField (j ≫ f)) ((d:ℤ)-1) hd q hq
  have ha := (mem_degreeCycles_iff_codimension (j ≫ f) hp 1 _).mp he'
  have hb := (mem_degreeCycles_iff_codimension (j ≫ f) hp 1 _).mp s.property
  ext z
  by_cases hz : coheight z = 1
  · rw [fiberPullCycle_stalk]
    by_cases hx : coheight (j z) = 1
    · exact (flatComponentDivisor_at_vertical j q hq z hz hx).symm
    · have hi := image_coheight_le_of_flat j z
      rw [hz] at hi
      have h0 := Order.lt_one_iff.mp (lt_of_le_of_ne hi hx)
      have hm := (mem_genericPoints_iff_coheight_zero (j z)).mpr h0
      rw [genericPoints_eq_singleton] at hm
      have hj : j z = genericPoint X := hm
      rw [flatComponentDivisor_at_horizontal j q hq z hj,principalCycle_apply,
        X.ord_eq_zero_of_coheight_neq_one hx,zero_mul]
  · have h₁ : fiberPullCycle j (principalCycle q) z = 0 := Classical.byContradiction (fun hn ↦ hz (ha z hn))
    have h₂ : s.val z = 0 := Classical.byContradiction (fun hn ↦ hz (hb z hn))
    rw [h₁,← hs,h₂]

include f in
/-- Pullback of an arbitrary nonzero rational function's full divisor.
No smoothness, geometric reducedness or normality assumption is made. -/
theorem fiberPullCycle_principal [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian T] [QuasiCompact j]
    {r : ℕ} (hr : FibersOfPureDimension j r) (q : X.functionField) (hq : q ≠ 0) :
    fiberPullCycle j (principalCycle q) = flatComponentDivisor j q := by
  let d := genericFieldDimension f + r
  have hp : PureFieldDimension (j ≫ f) d := pureFieldDimension_flat_integral j f hr
  have he := fiberPullCycle_mem_degree j f hr ((genericFieldDimension f : ℤ) - 1)
    ⟨principalCycle q,principal_mem_top_sub_one f q⟩
  have he' : fiberPullCycle j (principalCycle q) ∈ degreeCycles (.ofField (j ≫ f)) ((d : ℤ) - 1) := by
    convert he using 2
    dsimp only [d]
    omega
  exact fiberPullCycle_principal_of_degree j f hp q hq he'

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
