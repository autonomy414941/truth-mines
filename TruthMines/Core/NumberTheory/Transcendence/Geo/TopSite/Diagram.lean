-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.Geo.TopSite.Local
public import TruthMines.Core.NumberTheory.Transcendence.Geo.Topos.Diagram
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

namespace TopSite

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem map_id : map (ContinuousMap.id X) = Geom.id (TopSite X) :=
  geom_ext (fun _ => rfl)

theorem map_comp (f : C(Y, Z)) (g : C(X, Y)) : map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)

end TopSite

/-- The site of opens as a diagram indexed by spaces. -/
abbrev topSites : Sites TopCat.{0} where
  obj X := TopSite X
  map f := TopSite.map f.hom
  map_id _ := TopSite.map_id
  map_comp _ _ := TopSite.map_comp _ _

end TruthMines.Core.NumberTheory.Transcendence
