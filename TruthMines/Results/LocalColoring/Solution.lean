module

public import TruthMines.Results.LocalColoring.Statement
import TruthMines.Results.LocalColoring.Bounds

/-!
# Solutions for Local and Global Colorability Bounds
-/

namespace TruthMines.Results.LocalColoring

public theorem local_growth.{u} : Claim.local_growth.{u} :=
  fun ha hd hl hχ => local_growth_proof ha hd hl hχ

public theorem diagonal.{u} : Claim.diagonal.{u} :=
  fun hm hl hχ => diagonal_proof hm hl hχ

public theorem odd_girth.{u} : Claim.odd_girth.{u} :=
  fun hd hg hχ => odd_girth_proof hd hg hχ

end TruthMines.Results.LocalColoring
