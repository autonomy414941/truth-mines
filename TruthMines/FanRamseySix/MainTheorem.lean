import TruthMines.FanRamseySix.Defs
import TruthMines.FanRamseySix.Certificates

namespace TruthMines.FanRamseySix

private lemma check25_G :
    ∀ hub : Fin 25, checkHubFree 25 6 adj25 hub (cert25G hub).1 (cert25G hub).2 = true := by
  decide
private lemma check25_Gc :
    ∀ hub : Fin 25, checkHubFree 25 6 (complAdj adj25) hub (cert25Gc hub).1 (cert25Gc hub).2 = true := by
  decide

/-- Explicit 25-vertex witness proving `R(F_6, F_6) ≥ 26`, improving `R(F_2, F_6) = 25`
(Lin–Li), Chen–Yu–Zhao's `9n/2 - 5 = 22`, and DeBiasio–Wimbish's `(3 + √3)n - 8 ≈ 20.39`
at `n = 6`. -/
theorem fan_ramsey_6_6_ge_26 :
    ∃ G : SimpleGraph (Fin 25), IsFanRamseyWitness 6 6 25 G :=
  ⟨graphOfAdj adj25 adj25_symm adj25_loopless,
    isFanRamseyWitness_of_cert adj25 adj25_symm adj25_loopless cert25G cert25Gc check25_G check25_Gc⟩

end TruthMines.FanRamseySix
