module

public import TruthMines.Results.SubWeyl.Statement
import TruthMines.Results.SubWeyl.Ray.Rows
import TruthMines.Results.SubWeyl.Seven

/-! # Sub-Weyl bounds for periodic twists over ℚ(√2) -/

namespace TruthMines.Results.SubWeyl

open DiscEight Ray

public theorem raySubWeyl : Claim.raySubWeyl := by
  refine ⟨psi,fun _ h => psi_span h,psi_norm,split_witness,?_,index_real,gen,gen_span,
    Ray.value,continuation_exact,?_⟩
  · intro I
    have h := Q_pos I
    unfold Q at h
    exact_mod_cast h
  intro w ε hε
  obtain ⟨D,hD,h⟩ := individual w hε
  refine ⟨D,hD,?_⟩
  intro q j hj t
  exact ⟨fun a _ => h q j hj t a,fun _ _ ha => orthogonal_bound ha hj (h q j hj t)⟩

end TruthMines.Results.SubWeyl
