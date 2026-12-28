module
public import TruthMines.Results.LinearQuantumGV.Statement
public import TruthMines.Results.LinearQuantumGV.QuantumArchitecture

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

attribute [local irreducible] familyCount

/-- Full stabilizer Gilbert--Varshamov encoding with linear elementary
gate count, logarithmic depth and no quantum workspace. -/
theorem linearAncillaFreeQuantumGV : Claim.linearAncillaFreeQuantumGV := by
  classical
  let C := 4*familyCount+quantumGateBound+quantumDepthBound+1
  refine ⟨C,4000,by dsimp [C]; omega,by decide,?_⟩
  intro n hn
  obtain ⟨F⟩ := balancingFamily_exists n hn
  refine ⟨totalSeedLength n,quantumArchitecture F,?_,?_,?_,quantumArchitecture_optional F,
    architecture_physically_realized _,quantumArchitecture_fiber_bound F,?_⟩
  · unfold totalSeedLength blockSeedLength
    dsimp [C]
    nlinarith
  · exact (quantumArchitecture_size F).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))
  · exact (quantumArchitecture_depth F).trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))
  · intro k hk δ hδ hδ'
    exact failure_count_of_fraction _ hk (quantumArchitecture_point_fraction F) δ hδ hδ'

end TruthMines.Results.LinearQuantumGV
