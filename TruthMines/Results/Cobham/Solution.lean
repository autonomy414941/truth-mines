module

public import TruthMines.Results.Cobham.Statement
import TruthMines.Results.Cobham.Main

/-!
# Solution: Cobham's dichotomy for exponentially growing morphisms in algebraic bases
-/

noncomputable section

namespace TruthMines.Results.Cobham

open TruthMines.Cobham

public theorem morphicField_disjoint : Claim.morphicField_disjoint :=
  fun K _ => TruthMines.Cobham.morphicField_disjoint K

public theorem morphic_dichotomy : Claim.morphic_dichotomy :=
  fun {_} _ {_} h => TruthMines.Cobham.morphic_dichotomy h

public theorem digits : Claim.digits :=
  fun hg he hK hβ => TruthMines.Cobham.digits hg he hK hβ

public theorem cobham_periods : Claim.cobham_periods :=
  fun hg he ha hβ => TruthMines.Cobham.cobham_periods hg he ha hβ

public theorem cobham : Claim.cobham :=
  fun hg he ha hβ => TruthMines.Cobham.cobham hg he ha hβ

public theorem spectral : Claim.spectral :=
  fun hp hr hs code ha hβ => TruthMines.Cobham.spectral hp hr hs code ha hβ

end TruthMines.Results.Cobham
