module

public import TruthMines.Results.AdjointSupport.Statement
import TruthMines.Results.AdjointSupport.Recovery
import TruthMines.Results.AdjointSupport.Quotients
import TruthMines.Results.AdjointSupport.Descent

/-! Orthogonal comparison, trace, and support descent. -/

public section

namespace TruthMines.Results.AdjointSupport

open LinearMap Submodule

theorem recovery : Claim.recovery := by
  intro k T Z Y E _ _ _ _ _ _ _ _ _ _ D
  exact D.projected

theorem trace : Claim.trace := by
  intro k T Z Y E X _ _ _ _ _ _ _ _ _ _ _ _ D B hn hr l b ha
  exact D.trace_image B hn hr l b ha

theorem transfer : Claim.transfer := by
  intro k T Z Y E X _ _ _ _ _ _ _ _ _ _ _ _ D B hn hr l b ha N M h
  rw [← D.trace_image B hn hr l b ha, ← h]
  constructor
  · rintro hs _ ⟨z, rfl⟩
    exact hs (show D.test z ∈ D.test.range from ⟨z, rfl⟩)
  · rintro hs _ ⟨z, rfl⟩
    exact hs (show b (D.proj (D.test z)) ∈ (b.comp (D.proj.comp D.test)).range
      from ⟨z, rfl⟩)

theorem quotient : Claim.quotient := by
  intro k Y X _ _ _ _ _ U N A M b h hU
  exact ⟨quotient_image U N A M b h hU, quotient_injective N M b h⟩

theorem descent : Claim.descent := by
  intro k ι V _ _ _ _ S hf i
  obtain ⟨he, hd⟩ := S.strict_regular hf i
  exact ⟨he, (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (S.refl i)).mpr hd⟩

end TruthMines.Results.AdjointSupport
