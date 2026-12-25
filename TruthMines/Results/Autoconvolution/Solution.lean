module

public import TruthMines.Results.Autoconvolution.Statement
import TruthMines.Results.Autoconvolution.Truncation
import TruthMines.Results.Autoconvolution.Separation

/-!
# Symmetry breaking in the minimum autoconvolution problem
-/

open MeasureTheory

namespace TruthMines.Results.Autoconvolution

/-- For every real p > 2, a single probability density strictly beats
the entire symmetric class by a positive gap in p-th power energy.
The restriction to finite energy excludes only infinite competitors. -/
public theorem symmetry_breaking : Claim.symmetry_breaking := by
  intro p hp
  obtain ⟨d,hd,sep⟩ := separated hp
  have hp₀ : 0 < p := by linarith
  have hb : sInf (levels p) < base p + d/2 := lt_add_of_pos_right _ (half_pos hd)
  obtain ⟨e, ⟨f, hf, rfl⟩, he⟩ := exists_lt_of_csInf_lt (levels_ne p) hb
  refine ⟨f, d/2, hf.density, hf.powInt hp₀, half_pos hd, ?_⟩
  intro g hg hs hi
  by_contra! h
  obtain ⟨u,hu,eu,low⟩ := bounded_even hp₀ hg hs hi (b := base p+d) (by linarith)
  exact low.not_ge (sep u hu eu)

end TruthMines.Results.Autoconvolution
