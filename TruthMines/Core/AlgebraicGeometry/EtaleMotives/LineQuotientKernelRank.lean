/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineQuotientKernelFrame
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorPullbackFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalEpimorphism
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundle

/-! # The geometric tautological subbundle

The kernel of the universal line quotient on P(E) is locally free of
rank one less than E. Local sections of the tautological line are
lifted only on the genuine standard charts. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} {E L : X.Modules} {d : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Unit-coordinate charts cover the base of a locally lifting line quotient. -/
theorem exists_lineQuotientPivot (q : E ⟶ L) (hE : HasLocalFrames E (d+1))
    (hL : IsRankOneSchemeModule L)
    (hq : ∀ x : X, ∃ O : X.Opens, x ∈ O ∧ ∀ V : X.Opens, V ≤ O → Function.Surjective (q.app V)) :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (e : OpenVectorFrame E U (d+1)) (l : OpenModuleFrame L U)
      (i : Fin (d+1)), ∀ (V : X.Opens) (hv : V ≤ U), IsUnit (quotientCoordinate q e l hv hv i) := by
  intro x
  obtain ⟨U,hU,⟨e⟩⟩ := hE x
  obtain ⟨V,hV,⟨l⟩⟩ := hL x
  obtain ⟨O,hO,hs⟩ := hq x
  let W := (U ⊓ V) ⊓ O
  have hu : W ≤ U := inf_le_left.trans inf_le_left
  have hv : W ≤ V := inf_le_left.trans inf_le_right
  obtain ⟨i,hi⟩ := exists_mem_quotientCoordinate q e l hu hv
    (hs W inf_le_right) x ⟨⟨hU,hV⟩,hO⟩
  let c := quotientCoordinate q e l hu hv i
  let P := X.basicOpen c
  have hp : P ≤ W := X.basicOpen_le c
  have hc : IsUnit (quotientCoordinate q e l (hp.trans hu) (hp.trans hv) i) := by
    rw [← quotientCoordinate_restrict]
    exact X.toRingedSpace.isUnit_res_basicOpen c
  refine ⟨P,hi,restrictVectorFrame e (hp.trans hu),restrictOpenModuleFrame l (hp.trans hv),i,?_⟩
  intro T ht
  have ht' := hc.map (X.presheaf.map (homOfLE ht).op).hom
  rw [quotientCoordinate_restrict] at ht'
  simpa only [quotientCoordinate, restrictVectorFrame_column, openFrameEquiv_restrictFrame] using ht'

/-- The scheme module kernel, not just a free module on sections, has the expected rank. -/
theorem hasLocalFrames_kernel_of_line_quotient (q : E ⟶ L) (hE : HasLocalFrames E (d+1))
    (hL : IsRankOneSchemeModule L)
    (hq : ∀ x : X, ∃ O : X.Opens, x ∈ O ∧ ∀ V : X.Opens, V ≤ O → Function.Surjective (q.app V)) :
    HasLocalFrames (kernel q : X.Modules) d := by
  intro x
  obtain ⟨U,hu,e,l,i,h⟩ := exists_lineQuotientPivot q hE hL hq x
  exact ⟨U,hu,⟨kernelFrameOfPivot q e l i h⟩⟩

namespace Relative
/-- At all points of the actual relative Proj, the universal quotient
has a genuine locally free kernel of the indicated rank. -/
theorem tautologicalKernelFrames (E : X.Modules) (n : ℕ) (he : HasLocalFrames E (n+1))
    [IsAffineHom (pullback.diagonal (terminal.from X))] :
    HasLocalFrames (kernel (tautologicalQuotient E (n+1) he)) n := by
  apply hasLocalFrames_kernel_of_line_quotient
  · exact HasLocalFrames.pullback _ he
  · exact twist_isLine E (n+1) he 1
  · intro x
    obtain ⟨U,v,h⟩ := standardGeneratorCovers E (n+1) he x
    exact ⟨_,h,standardGeneratorSurjective E (n+1) he U v⟩
end Relative
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
