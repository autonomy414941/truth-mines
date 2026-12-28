module

public import TruthMines.Results.DiagonalRamsey.Witnesses
public import TruthMines.Results.DiagonalRamsey.Grids

/-!
# An upper bound for diagonal Ramsey numbers

See the [mathematical guide](README.md) for the argument and its relation
to [Erdős problem 77](https://www.erdosproblems.com/77).
-/

@[expose] public section

namespace TruthMines.Results.DiagonalRamsey

open Cert Twin Real

set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

private theorem balanced_valid : balanced.Valid := by
  let P : Profile := ⟨0.28, 0.820173149, 0.463936364, 0.493534787, 0.010245403, 0.463936364, 0, 1⟩
  have hp : P.check balancedGrid := by decide +kernel
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    P, 0.28, 1, Profile.check_sound hp, Profile.check_sound hp, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [P, balanced, Offer.plan, val, scale]

private theorem unequal_valid : unequal.Valid := by
  let P : Profile := ⟨0.272047, 0.896035, 0.582216, 0.487749, 0.009215, 0.403636, 0.00052, 1⟩
  have hp : P.check redGrid := by decide +kernel
  have hq : (P.turn 0.21955234 1.36926654).check blueGrid := by decide +kernel
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    P, 0.21955234, 1.36926654, Profile.check_sound hp, Profile.check_sound hq, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [P, unequal, Offer.plan, val, scale]

private theorem parameters : Verified menu := by
  intro c hc
  simp only [menu, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact balanced_valid
  · exact unequal_valid

/-- For every sufficiently large `k`, every graph on at least the floor of
this exponential has a clique or an independent set of order `k`. -/
theorem diagonal_ramsey_proof : EventualUpper (623 / 200) := by
  apply Twin.finish (covered parameters).close diagonal_supported (val_nn _) (by norm_num)
  rw [← val_add]
  exact diagonal_log (by decide +kernel) (by decide) (by decide)

end TruthMines.Results.DiagonalRamsey
