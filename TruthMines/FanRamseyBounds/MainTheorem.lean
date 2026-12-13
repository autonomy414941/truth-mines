import TruthMines.FanRamseyBounds.Defs
import TruthMines.FanRamseyBounds.Certificates

namespace TruthMines.FanRamseyBounds

private lemma check17_G :
    ∀ hub : Fin 17, checkHubFree 17 4 adj17 hub (cert17G hub).1 (cert17G hub).2 = true := by
  decide
private lemma check17_Gc :
    ∀ hub : Fin 17, checkHubFree 17 4 (complAdj adj17) hub (cert17Gc hub).1 (cert17Gc hub).2 = true := by
  decide

/-- Explicit 17-vertex witness proving `R(F_4, F_4) ≥ 18`, improving `R(F_2, F_4) = 17`
and the asymptotic lower bounds `9n/2 - 5 = 13` and `(3 + √3)n - 8 ≈ 10.93` at `n = 4`. -/
theorem fan_ramsey_4_4_ge_18 :
    ∃ G : SimpleGraph (Fin 17), IsFanRamseyWitness 4 4 17 G :=
  ⟨graphOfAdj adj17 adj17_symm adj17_loopless,
    isFanRamseyWitness_of_cert adj17 adj17_symm adj17_loopless cert17G cert17Gc check17_G check17_Gc⟩

private lemma check21_G :
    ∀ hub : Fin 21, checkHubFree 21 5 adj21 hub (cert21G hub).1 (cert21G hub).2 = true := by
  decide
private lemma check21_Gc :
    ∀ hub : Fin 21, checkHubFree 21 5 (complAdj adj21) hub (cert21Gc hub).1 (cert21Gc hub).2 = true := by
  decide

/-- Explicit 21-vertex witness proving `R(F_5, F_5) ≥ 22`, improving `R(F_2, F_5) = 21`
and the asymptotic lower bounds `9n/2 - 5 = 17.5` and `(3 + √3)n - 8 ≈ 15.66` at `n = 5`. -/
theorem fan_ramsey_5_5_ge_22 :
    ∃ G : SimpleGraph (Fin 21), IsFanRamseyWitness 5 5 21 G :=
  ⟨graphOfAdj adj21 adj21_symm adj21_loopless,
    isFanRamseyWitness_of_cert adj21 adj21_symm adj21_loopless cert21G cert21Gc check21_G check21_Gc⟩

end TruthMines.FanRamseyBounds
