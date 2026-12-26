module

public import TruthMines.Results.SubWeyl.Statement
import TruthMines.Results.SubWeyl.Identify
import TruthMines.Results.SubWeyl.Critical

/-! # Sub-Weyl estimates for the real quadratic Hecke series -/

namespace TruthMines.Results.SubWeyl

public theorem quadraticSubWeyl : Claim.quadraticSubWeyl := by
  intro D hD a b h d u hu
  let A := quadratic D hD
  let e : UnitAction A.d u := quadraticAction D a b h hu
  refine ⟨continuation A hu,fun j hj =>
    ⟨continuation_entire A hu j,fun s hs => unit_series A hu e j s hj hs⟩,?_⟩
  exact fun w _ hε => critical_estimate A hu w hε

end TruthMines.Results.SubWeyl
