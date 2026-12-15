-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain closedness for images of algebraic group homomorphisms.
module

public import TruthMines.Core.NumberTheory.Transcendence.Groups.Group.Basic
import TruthMines.Core.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Images of homomorphisms of algebraic groups

* Closedness via Chevalley's theorem.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Groups

open Set

variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
variable {G H : Subgroup X} {f : X →* Y}

/-! ## Closedness -/

theorem ZClosed.map (hG : ZClosed (G : Set X)) (hf : Regular f) :
    ZClosed (G.map f : Set Y) :=
  ZConstructible.zClosed_subgroup (hG.zConstructible.image hf)

theorem Regular.zClosed_monoidHom_range (hf : Regular f) :
    ZClosed (f.range : Set Y) :=
  ZConstructible.zClosed_subgroup hf.zConstructible_range

end TruthMines.Core.NumberTheory.Transcendence.Groups
