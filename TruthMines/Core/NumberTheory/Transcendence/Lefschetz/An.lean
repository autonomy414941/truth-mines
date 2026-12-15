-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.Lefschetz.Space
public import TruthMines.Core.NumberTheory.Transcendence.Geo.An.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Point.SFT

/-! # Complex points as spaces

For schemes over a base, we get spaces over the base's space of
complex points, and in particular a functor to topological spaces
(`SFT.anFunctor`) at each complex base point.
-/
@[expose] public section
noncomputable section

open CategoryTheory TruthMines.Core.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}}

/-- Space over the base's space of complex points. -/
def anOver (S : Scheme.{0}) : SFT S ⥤ SpaceOver (S.pt ℂ) where
  obj A := ⟨A.X.pt ℂ, ⟨_, A.π.continuous_pt⟩⟩
  map f := ⟨⟨_, f.hom.continuous_pt⟩, f.pt_over⟩
  map_id _ := SpaceOver.Hom.ext (ContinuousMap.ext Scheme.pt.pt_id)
  map_comp f g := SpaceOver.Hom.ext (ContinuousMap.ext (Scheme.pt.pt_comp f.hom g.hom))

/-- Space of complex points over a point. -/
abbrev anFunctor (s : S.pt ℂ) : SFT S ⥤ TopCat :=
  anOver S ⋙ SpaceOver.fiber s

lemma anFunctor_obj (s : S.pt ℂ) (A : SFT S) :
    (anFunctor s).obj A = TopCat.of (A.pt s) := rfl

lemma anFunctor_map_apply (s : S.pt ℂ) {A B : SFT S} (f : A ⟶ B) (x : A.pt s) :
    (anFunctor s).map f x = f.pt x := rfl

end AlgebraicGeometry.SFT
