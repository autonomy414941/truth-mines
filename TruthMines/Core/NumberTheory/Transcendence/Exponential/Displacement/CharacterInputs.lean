-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Adapt the module and namespace hierarchy to the shared arithmetic library.
module

public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.Character
import TruthMines.Core.NumberTheory.Transcendence.Groups.Group.Equations
import TruthMines.Core.NumberTheory.Transcendence.Groups.Motion.Power
import TruthMines.Core.NumberTheory.Transcendence.Groups.Group.Descent
import TruthMines.Core.NumberTheory.Transcendence.Groups.Affine.Descent
import TruthMines.Core.NumberTheory.Transcendence.Groups.Group.Image
import TruthMines.Core.NumberTheory.Arith.Scale.Light

/-! Algebraic groups and scale facts used for the character reduction. -/

namespace TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement

open Groups

private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := by fun_prop
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩

public theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable

end TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement
