/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorPullbackFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeAffinePairs

/-! # Simultaneous affine charts for base change of projectivization

An index remembers both a framed affine on the target and an affine in its
inverse image. Refinements shrink both opens, so different target frames
are compared on actual common neighborhoods rather than being equated.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace.Opens
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
namespace ChangeBase
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (d : ℕ)

abbrev framedBasis : Set Y.affineOpens :=
  {U | ∃ W : Y.Opens, U.val ≤ W ∧ Nonempty (OpenVectorFrame E W d)}

abbrev Pair := RelativeAffinePair.Pair f (framedBasis E d)

variable {f E d}
abbrev Pair.source (A : Pair f E d) := A.val.1
abbrev Pair.target (A : Pair f E d) := A.val.2

abbrev Pair.framed (A : Pair f E d) : FramedAffine ((Scheme.Modules.pullback f).obj E) d :=
  ⟨A.source, f ⁻¹ᵁ A.target.property.choose,
    A.property.trans ((TopologicalSpace.Opens.map f.base).monotone A.target.property.choose_spec.1),
    ⟨pullbackFrame f A.target.property.choose_spec.2.some⟩⟩

variable (f E d) (hE : HasLocalFrames E d)

include hE in
theorem exists_pair (x : X) {V : X.Opens} {U : Y.Opens} (hx : x ∈ V) (hy : f x ∈ U) :
    ∃ A : Pair f E d, x ∈ A.source.val ∧ A.source.val ≤ V ∧ A.target.val.val ≤ U :=
  RelativeAffinePair.exists_pair f (framedBasis E d) (isBasis_framedAffines E d hE) x hx hy

abbrev pairCover : X.OpenCover where
  I₀ := Pair f E d
  X A := A.source.val
  f A := A.source.val.ι
  mem₀ := (RelativeAffinePair.pairCover f (framedBasis E d) (isBasis_framedAffines E d hE)).mem₀

instance : Preorder (pairCover f E d hE).I₀ := inferInstanceAs (Preorder (Pair f E d))

instance : (pairCover f E d hE).LocallyDirected :=
  inferInstanceAs (RelativeAffinePair.pairCover f (framedBasis E d) (isBasis_framedAffines E d hE)).LocallyDirected

@[simp] theorem pairCover_trans {A B : Pair f E d} (h : A ≤ B) :
    Scheme.Cover.trans (pairCover f E d hE) (homOfLE h) = X.homOfLE (show A.source.val ≤ B.source.val from h.1) :=
  rfl

end ChangeBase
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
