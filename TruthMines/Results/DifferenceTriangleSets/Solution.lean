module

public import TruthMines.Results.DifferenceTriangleSets.Statement
import TruthMines.Results.DifferenceTriangleSets.OptimalK3ZeroExcessRecords
import TruthMines.Results.DifferenceTriangleSets.OptimalK4Records

set_option autoImplicit false

namespace TruthMines.Results.DifferenceTriangleSets

public theorem simultaneousOptimalK4Order9_holds :
    Claim.simultaneousOptimalK4Order9_holds :=
  exists_simultaneousOptimal_dts_9_4

public theorem zeroExcessK3Records16To30AndHosc1086_holds :
    Claim.zeroExcessK3Records16To30AndHosc1086_holds := by
  refine ⟨exists_new_zeroExcess_perfect_k3_table, ?_⟩
  rcases exists_infinite_k3_hosc_memory_1086 with
    ⟨A, hmono, _, hperf, hsum, hmem, hbeat, hasymp⟩
  exact ⟨iteratedWildKotzigCount 30 3, A, hmono, hperf, hsum, hmem, hbeat, hasymp⟩

end TruthMines.Results.DifferenceTriangleSets
