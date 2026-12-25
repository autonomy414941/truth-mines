module

public import TruthMines.Results.WeakRelay.Signals
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace TruthMines.Results.WeakRelay
open Matrix
namespace Code
variable (D : Code)

set_option maxHeartbeats 1600000

theorem source_power (i) : varG (D.source i) = D.beam^2 + D.p := by
  fin_cases i <;> norm_num [varG,source,basis,dotProduct,Fin.sum_univ_succ,p] <;> ring

theorem relay_first : varG (D.relay 0) = D.forward^2 := by
  norm_num [varG,relay,heard,source,basis,dotProduct,Fin.sum_univ_succ]; ring

theorem relay_second :
    varG (D.relay 1) = D.forward^2 + D.repeatGain^2 * (1+D.p) := by
  norm_num [varG,relay,heard,source,basis,dotProduct,Fin.sum_univ_succ,p]; ring

theorem noise : volume 4 D.dest = 1+D.repeatGain^2 := by
  unfold volume
  rw [det_fin_two]
  norm_num [gram, residual, tailForm, dest, relay, heard, source, basis, dotProduct, Fin.sum_univ_succ]; ring

end Code

end TruthMines.Results.WeakRelay
