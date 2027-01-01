/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveQuotientDivisorClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.IntegralRelativeProjectivization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.QuotientProjectiveBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleExactLocalSplitting
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.UniversalQuotientBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneAction

/-! # Cartier action of a quotient hyperplane over integral cycle closures -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
open Relative
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Difference
variable {A T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian T]
  (l : A ⟶ T) [IsClosedImmersion l] (δ : CycleDimensionFunction T) (p : ℤ)
  {M N : T.Modules} (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N)
  {M' N' : A.Modules} (hM' : IsRankOneSchemeModule M') (hN' : IsRankOneSchemeModule N')
  (iM : (Scheme.Modules.pullback l).obj M ≅ M') (iN : (Scheme.Modules.pullback l).obj N ≅ N')

include iM iN in
theorem lift_closed_cap_difference (c c' : AlgebraicCycle A ℤ)
    (H : ∀ (a : degreeCycles (δ.onClosed l) (p+1)), a.val = c →
      ∀ (b : degreeCycles (δ.onClosed l) p), b.val = c' →
      lineBundleCapCycles (δ.onClosed l) p hM' a - lineBundleCapCycles (δ.onClosed l) p hN' a = QuotientAddGroup.mk' _ b)
    (a : degreeCycles δ (p+1)) (b : degreeCycles δ p)
    (ha : a.val = cycleExtend ⟨l,l.isClosedEmbedding.injective⟩ c)
    (hb : b.val = cycleExtend ⟨l,l.isClosedEmbedding.injective⟩ c') :
    lineBundleCapCycles δ p hM a - lineBundleCapCycles δ p hN a = QuotientAddGroup.mk' _ b := by
  let g : A ↪ T := ⟨l,l.isClosedEmbedding.injective⟩
  let ε := δ.onClosed l
  let a' := restrictGraded ε δ (p+1) g (fun _ ↦ rfl) a
  let b' := restrictGraded ε δ p g (fun _ ↦ rfl) b
  have hA : a'.val = c := by change cycleRestrict g a.val = _; rw [ha,cycleRestrict_extend]
  have hB : b'.val = c' := by change cycleRestrict g b.val = _; rw [hb,cycleRestrict_extend]
  have ea : a = closedGradedPush l δ (p+1) a' := Subtype.ext (ha.trans (congrArg (cycleExtend g) hA.symm))
  have eb : b = closedGradedPush l δ p b' := Subtype.ext (hb.trans (congrArg (cycleExtend g) hB.symm))
  rw [ea,eb,lineBundleCapCycles_closedGradedPush,lineBundleCapCycles_closedGradedPush,← map_sub,
    ChowPush.lineBundleCapCycles_iso ε p iM (isRankOneSchemeModule_pullback l hM) hM',
    ChowPush.lineBundleCapCycles_iso ε p iN (isRankOneSchemeModule_pullback l hN) hN',H a' hA b' hB]
  rfl
end Difference

section Integral
variable {X : Scheme.{u}} [IsIntegral X]
  (S : ShortComplex X.Modules) (hs : S.ShortExact) {n f : ℕ}
  (he : HasLocalFrames S.X₂ (n+1)) (hf : HasLocalFrames S.X₃ f)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [_root_.AlgebraicGeometry.IsNoetherian (projectivization S.X₂ (n+1) he)]

theorem quotient_cap_fundamental (hL : IsRankOneSchemeModule S.X₁)
    (s : projectivization S.X₂ (n+1) he ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (p : ℤ) (a : degreeCycles (.ofField s) (p+1)) (ha : a.val = fundamentalCycle _)
    (b : degreeCycles (.ofField s) p)
    (hb : letI := hs.epi_g; let i := map he hf S.g; letI := noetherian_of_immersion i
      b.val = cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle _)) :
    lineBundleCapCycles (.ofField s) p (twist_isLine S.X₂ (n+1) he 1) a -
      lineBundleCapCycles (.ofField s) p (isRankOneSchemeModule_pullback (projection S.X₂ (n+1) he) hL) a =
      QuotientAddGroup.mk' _ b := by
  let P := projectivization S.X₂ (n+1) he
  have : IsIntegral P := projectivization_integral S.X₂ n he
  let δ := CycleDimensionFunction.ofField s
  let x := genericPoint P
  have a_eq : a.val = pointBasisOne P x := ha.trans (fundamentalCycle_eq_pointBasisOne P)
  have hd : δ.dim x = p+1 := (mem_degreeCycles _ _ _).mp a.property x (by rw [a_eq,pointBasisOne_apply]; simp)
  have hp : p = δ.dim x-1 := by omega
  subst p
  have aa : a = ⟨pointBasisOne P x,pointBasisOne_mem_degree δ _ x hd⟩ := Subtype.ext a_eq
  rw [aa,ChowPush.lineBundleCapCycles_integral_fundamental s _ hd,
    ChowPush.lineBundleCapCycles_integral_fundamental s _ hd]
  exact hyperplane_first_class S hs he hf hL δ b hb
end Integral

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
