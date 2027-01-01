/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineQuotientKernelRank
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocallySplitBundleExact

/-! # The locally split universal sequence on a projectivization -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} {E L : X.Modules} {d : ℕ}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The usual complex `ker(q) → E → L`. -/
abbrev kernelSequence (q : E ⟶ L) : ShortComplex X.Modules :=
  ShortComplex.mk (kernel.ι q) q (kernel.condition q)

theorem locallySplit_kernelSequence (q : E ⟶ L) (he : HasLocalFrames E (d+1))
    (hl : IsRankOneSchemeModule L)
    (hq : ∀ x : X, ∃ O : X.Opens, x ∈ O ∧ ∀ V : X.Opens, V ≤ O → Function.Surjective (q.app V)) :
    LocallySplit (kernelSequence q) := by
  rw [locallySplit_iff_over]
  intro x
  obtain ⟨U,hu,e,l,i,h⟩ := exists_lineQuotientPivot q he hl hq x
  let := schemeOverAdditive X U
  let F := SheafOfModules.overFunctor X.ringCatSheaf U
  let c := biproduct.ι _ i ≫ e.hom
  let a := c ≫ q.over U
  have hi : IsIso (a ≫ l.inv) := by
    simpa only [a,c,Category.assoc,framedRow] using framedRow_pivot q e l i h
  have : IsIso a := IsIso.of_isIso_comp_right a l.inv
  let T := (kernelSequence q).map F
  let σ : T.X₃ ⟶ T.X₂ := inv a ≫ c
  have hσ : σ ≫ T.g = 𝟙 _ := by
    change (inv a ≫ c) ≫ q.over U = 𝟙 _
    rw [Category.assoc]; exact IsIso.inv_hom_id a
  have : F.IsRightAdjoint := by dsimp [F,SheafOfModules.overFunctor]; infer_instance
  let V := KernelFork.ofι (kernel.ι q) (kernel.condition q)
  have hk : IsLimit (KernelFork.ofι T.f T.zero) :=
    KernelFork.mapIsLimit V (kernelIsKernel q) F
  exact ⟨U,hu,⟨ShortComplex.Splitting.ofExactOfSection T (T.exact_of_f_is_kernel hk)
    σ hσ (mono_of_isLimit_fork hk)⟩⟩

namespace Relative
/-- The universal quotient sequence of an actual vector sheaf stays
short exact after arbitrary scheme pullback. -/
theorem universalQuotientLocallySplit (E : X.Modules) (n : ℕ) (he : HasLocalFrames E (n+1))
    [IsAffineHom (pullback.diagonal (terminal.from X))] :
    LocallySplit (kernelSequence (tautologicalQuotient E (n+1) he)) := by
  apply locallySplit_kernelSequence _ (HasLocalFrames.pullback _ he) (twist_isLine E (n+1) he 1)
  intro x
  obtain ⟨U,v,h⟩ := standardGeneratorCovers E (n+1) he x
  exact ⟨_,h,standardGeneratorSurjective E (n+1) he U v⟩
end Relative
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
