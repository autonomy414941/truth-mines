module

public import TruthMines.Results.Fourfold.Statement
import TruthMines.Results.Fourfold.Costs

/-! # No exceptional zero for fourfold trace systems -/

namespace TruthMines.Results.Fourfold

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk

public theorem fourfold : Claim.fourfold := by
  intro ι L m x z f hL hs h hh hh' hz
  obtain ⟨hm,hx,hp,hf,h₁,ha,haa,hs⟩ := hs
  let u := 1 / (100000000 * L)
  have hl : 0 < L := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have huL : u * L = 1 / 100000000 := by unfold u; field_simp
  have hw (j) := mul_nonneg hu.le (hm u hu hu' j)
  have ht := target_bound hL hu hu' huL hh hh' hf hz
  rcases hs with sep | same
  · exact exclude_separate hw hx hp ht (companion_bound hL hu hu' huL) h₁ ha haa sep
  · exact exclude_coincident hw hx hp ht (companion_bound hL hu hu' huL) h₁ ha haa same

end TruthMines.Results.Fourfold
