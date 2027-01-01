/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SectionZeroFlatComparison
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.WhitneyChowCoefficients

/-! # The embedded zero cycle and its top Chern operator

Proper push by a closed immersion preserves the full scheme multiplicities,
including those in lower-dimensional components. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Relative ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem proper_closed_dimensionPart (i : X ⟶ Y) [IsClosedImmersion i]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ) (a : AlgebraicCycle X ℤ) :
    Graded.push i s (i ≫ s) rfl
      (fun p ↦ QuotientAddGroup.mk (cycleDimensionPart (.ofField (i ≫ s)) p a)) k =
      QuotientAddGroup.mk (cycleDimensionPart (.ofField s) k
        (cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ a)) := by
  apply congrArg (QuotientAddGroup.mk' (rationalEquivalences _ _))
  apply Subtype.ext
  change AlgebraicCycle.map i (CycleDimensionFunction.ofField (i ≫ s)).dim
    (CycleDimensionFunction.ofField s).dim (cycleDimensionPart (.ofField (i ≫ s)) k a).val = _
  rw [←ofField_onClosed i s]
  change AlgebraicCycle.map i ((CycleDimensionFunction.ofField s).dim ∘ i)
    (CycleDimensionFunction.ofField s).dim _ = _
  rw [closedCyclePush_eq_extend]
  exact congrArg Subtype.val (closedGradedPush_dimensionPart i (.ofField s) k a)

theorem closedPush_fundamentalFamily (i : X ⟶ Y) [IsClosedImmersion i]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] :
    letI := noetherianOverField s
    letI := noetherianOverField (i ≫ s)
    Graded.push i s (i ≫ s) rfl (fieldFundamentalFamily (i ≫ s)) =
      fieldClosedFundamentalFamily s i.ker := by
  let := noetherianOverField s
  let := noetherianOverField (i ≫ s)
  funext p
  exact (proper_closed_dimensionPart i s p (fundamentalCycle X)).trans
    (congrArg (fun b ↦ QuotientAddGroup.mk (cycleDimensionPart (.ofField s) p b)) (closedSubschemeCycle_kernel i).symm)

theorem closedPush_closedFundamentalFamily (i : X ⟶ Y) [IsClosedImmersion i]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] (I : X.IdealSheafData) :
    letI := noetherianOverField s
    letI := noetherianOverField (i ≫ s)
    Graded.push i s (i ≫ s) rfl (fieldClosedFundamentalFamily (i ≫ s) I) =
      fieldClosedFundamentalFamily s (I.map i) := by
  let := noetherianOverField s
  let := noetherianOverField (i ≫ s)
  let := noetherian_of_immersion I.subschemeι
  have h : cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ (closedSubschemeCycle I) =
      closedSubschemeCycle (I.map i) := by
    change cycleExtend ⟨i,i.isClosedEmbedding.injective⟩
      (cycleExtend ⟨I.subschemeι,I.subschemeι.isClosedEmbedding.injective⟩ (fundamentalCycle I.subscheme)) =
        closedSubschemeCycle (I.subschemeι ≫ i).ker
    rw [cycleExtend_comp,closedSubschemeCycle_kernel]; rfl
  funext p
  exact (proper_closed_dimensionPart i s p (closedSubschemeCycle I)).trans
    (congrArg (fun b ↦ QuotientAddGroup.mk (cycleDimensionPart (.ofField s) p b)) h)

theorem topChern_shortExact (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (S : ShortComplex X.Modules) (hs : S.ShortExact) {n m : ℕ}
    (hK : HasLocalFrames S.X₁ n) (hE : HasLocalFrames S.X₂ (m+n)) (hF : HasLocalFrames S.X₃ m) :
    chowChernFamily S.X₂ s (m+n) hE (m+n) =
      (chowChernFamily S.X₁ s n hK n).comp (chowChernFamily S.X₃ s m hF m) := by
  have e := congrArg (PowerSeries.coeff (m+n)) (totalChern_shortExact s S hs n m hK hE hF)
  rw [PowerSeries.coeff_mul] at e
  simp only [totalChern_coeff] at e
  rw [e]
  rw [Finset.sum_eq_single (n,m)]
  · rfl
  · intro b hb hn
    have hsum := Finset.mem_antidiagonal.mp hb
    have H : n < b.1 ∨ m < b.2 := by
      by_contra! h
      exact hn (Prod.ext (by omega) (by omega))
    rcases H with h|h
    · rw [chowChernFamily_above_rank _ _ _ _ h]; rfl
    · rw [chowChernFamily_above_rank _ _ _ _ h]; exact AddMonoidHom.comp_zero _
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr (Nat.add_comm n m))).elim

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
