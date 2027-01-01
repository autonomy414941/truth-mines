/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularMarkedLineDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames
/-! # Descent from ordinary covering opens of a locally free line
Uniqueness is certified by its regular section; no global frame or cover
by one chosen system of homogeneous coordinates is required. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace TopologicalSpace.Opens
open scoped nonZeroDivisors
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u v
variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type v}
  (W : ι → X.Opens) (cov : ∀ x : X, ∃ i, x ∈ W i) (hm : IsRankOneSchemeModule M)
  (s : Γ(M,⊤)) (a : Γ(N,⊤))
  (h : ∀ i, MarkedOpenComparison s a (W i))
  (regular : ∀ i (V : X.Opens), V ≤ W i → ∀ r : Γ(X,V),
    r • VectorSection.sectionValue s V = 0 → r = 0)

abbrev FrameIndex (M : X.Modules) (W : ι → X.Opens) :=
  {V : X.Opens // (∃ i, V ≤ W i) ∧ ∃ T : X.Opens, V ≤ T ∧ Nonempty (OpenModuleFrame M T)}

include cov hm in
theorem markedLineFrameIndex_basis : IsBasis (Set.range fun i : FrameIndex M W ↦ i.val) := by
  apply isBasis_iff_nbhd.mpr
  intro O x hx
  obtain ⟨i,hi⟩ := cov x
  obtain ⟨T,ht,fr⟩ := hm x
  let V := O ⊓ W i ⊓ T
  refine ⟨V,⟨⟨V,⟨i,inf_le_left.trans inf_le_right⟩,T,inf_le_right,fr⟩,rfl⟩,⟨⟨hx,hi⟩,ht⟩,?_⟩
  exact inf_le_left.trans inf_le_left

def isoOfMarkedLineCover : M ≅ N := by
  let B (i : FrameIndex M W) := i.val
  let ij (i : FrameIndex M W) := i.property.1.choose
  let hd (i : FrameIndex M W) : B i ≤ W (ij i) := i.property.1.choose_spec
  let fr (i : FrameIndex M W) : Γ(X,B i) ≃ₗ[Γ(X,B i)] Γ(M,B i) :=
    openFrameEquiv i.property.2.choose_spec.2.some i.property.2.choose_spec.1
  let chart (i : FrameIndex M W) : MarkedOpenComparison s a (B i) := {
    iso := fun V hv ↦ (h (ij i)).iso V (hv.trans (hd i))
    natural := fun hv z x ↦ (h (ij i)).natural (hv.trans (hd i)) z x
    mark := fun V hv ↦ (h (ij i)).mark V (hv.trans (hd i)) }
  apply isoOfRegularMark B (markedLineFrameIndex_basis W cov hm) s a chart fr
  intro i
  have ann (r : Γ(X,B i)) (zero : r * (fr i).symm (VectorSection.sectionValue s (B i)) = 0) : r = 0 := by
    apply regular (ij i) (B i) (hd i) r
    apply (fr i).symm.injective
    rw [map_smul,map_zero]
    exact zero
  exact mem_nonZeroDivisors_iff.mpr ⟨fun r eq ↦ ann r ((mul_comm _ _).trans eq),ann⟩
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
