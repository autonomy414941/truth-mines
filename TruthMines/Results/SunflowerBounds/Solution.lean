module

public import TruthMines.Results.SunflowerBounds.Statement
import TruthMines.Results.SunflowerBounds.IteratedBounds

set_option autoImplicit false

namespace TruthMines.Results.SunflowerBounds

public theorem rankThreeFivePetalSunflowerBounds :
    Claim.rankThreeFivePetalSunflowerBounds :=
  ⟨five_petal_witness_exists, fun _ _ _ h3 hSF => five_petal_upper_bound h3 hSF⟩

public theorem rankThreeSixPetalSunflowerUpperBound :
    Claim.rankThreeSixPetalSunflowerUpperBound :=
  fun _ _ _ h3 hSF => six_petal_upper_bound h3 hSF

public theorem rankThreeSevenPetalSunflowerBounds :
    Claim.rankThreeSevenPetalSunflowerBounds :=
  ⟨seven_petal_witness_exists, fun _ _ _ h3 hSF => seven_petal_upper_bound h3 hSF⟩

public theorem rankThreeIteratedSunflowerBounds :
    Claim.rankThreeIteratedSunflowerBounds :=
  fun _ hD => ⟨fun _ _ _ h3 hf => ⟨iterated_sunflower_bound hD h3 hf,
    fun _ hn => square_root_sunflower_bound hD h3 hf hn⟩,
    fun hd => ⟨iteratedUpperBound_lt_sunflowerUpperBound hd, iteratedUpperBound_lt_axante hd⟩⟩

public theorem iterated_bound_values : Claim.iterated_bound_values := by
  unfold Claim.iterated_bound_values
  decide

end TruthMines.Results.SunflowerBounds
