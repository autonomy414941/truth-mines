import TruthMines.UnconditionalPrimeGaps.Denom49V0DataA

/-!
# Certified `K = 49` `v0_49` `FU` and `UU` Integral Shard (`Denom49V0DataB`)
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

theorem bFU_v0_eq :
    sBilinearInt88 59 125 bg46Beta49_data hfBeta88_data huBeta88_data =
      (308853421898006361239409033, 308853702397697241743355491) := by decide +kernel

theorem bUU_v0_eq :
    sBilinearInt88 59 125 bg46Beta49_data huBeta88_data huBeta88_data =
      (342597132676308359241285758, 342597718722263740621653404) := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
