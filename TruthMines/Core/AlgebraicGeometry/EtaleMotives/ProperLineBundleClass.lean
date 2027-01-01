/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCartierProjection

/-! # Proper direct images of the first class of an invertible sheaf
For integral schemes the first Chow class of the pulled-back sheaf pushes
to its generic degree multiple, or zero when the dimension drops. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

private theorem cartierChow_in_degree (δ : CycleDimensionFunction X) (D : cartierDivisors X)
    {p : ℤ} (e : δ.dim (genericPoint X)-1 = p) :
    (e ▸ cartierChow X δ (.ofMul D)) =
      QuotientAddGroup.mk' (rationalEquivalences δ p)
        ⟨cartierWeilCycle X D,e ▸ cartierWeilCycle_mem X δ D⟩ := by
  subst p
  rfl

/-- The integral-scheme projection formula for the actual scheme-module
pullback. In positive relative dimension the pushed class vanishes,
including relative dimension one. In dimension zero the coefficient is
the genuine degree of the generic residue-field extension. -/
theorem proper_lineBundleChowClass (f : X ⟶ Y) [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (p : ℤ) (hX : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X)-1 = p)
    {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    properChowPush f s p (hX ▸ lineBundleChowClass (.ofField (f ≫ s)) (isRankOneSchemeModule_pullback f hM)) =
      if hY : (CycleDimensionFunction.ofField s).dim (genericPoint Y)-1 = p then
        f.residueDegree (genericPoint X) • (hY ▸ lineBundleChowClass (.ofField s) hM) else 0 := by
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  let hN := isRankOneSchemeModule_pullback f hM
  let a := pointFrame hM (genericPoint Y)
  let b := pointFrame hN (genericPoint X)
  let D := frameSectionCartier hM a
  let E := pullCartierDivisor f (map_generic_of_dominant f) D
  have hx : lineBundleChowClass δ hN = cartierChow X δ (.ofMul E) := by
    rw [lineBundleChowClass_eq_frame δ hN b]
    dsimp only [E,D]
    rw [pullCartierDivisor_frame f _ hM a b,cartierChow_mul_principal]
  change properChowPush f s p (hX ▸ lineBundleChowClass δ hN) = _
  rw [hx,cartierChow_in_degree,properChowPush_mk]
  have H := proper_cartierWeil_pull f s D
  change δ.dim (genericPoint X)-1 = p at hX
  by_cases hy : ε.dim (genericPoint Y)-1 = p
  · rw [dite_eq_left hy,lineBundleChowClass_eq_frame ε hM a,cartierChow_in_degree,← map_nsmul]
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    change overPush f s (cartierWeilCycle X E) = f.residueDegree (genericPoint X) • cartierWeilCycle Y D
    have hd : δ.dim (genericPoint X) = ε.dim (genericPoint Y) := by omega
    dsimp only [δ,ε] at hd
    simpa only [AlgebraicCycle.mapCoeff,map_generic_of_dominant f,ite_eq_left hd] using H
  · rw [dite_eq_right hy]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    have hz := (rationalEquivalences ε p).zero_mem
    have hd : δ.dim (genericPoint X) ≠ ε.dim (genericPoint Y) := by omega
    dsimp only [δ,ε] at hd
    have he : overPush f s (cartierWeilCycle X E) = 0 := by
      simpa only [AlgebraicCycle.mapCoeff,map_generic_of_dominant f,ite_eq_right hd,zero_smul] using H
    have hz' : gradedPush f δ ε p
        ⟨cartierWeilCycle X E,hX ▸ cartierWeilCycle_mem X δ E⟩ = 0 := Subtype.ext he
    rw [hz']
    exact hz

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
