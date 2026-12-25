module

public import TruthMines.Results.WeakRelay.Gram

@[expose] public noncomputable section

namespace TruthMines.Results.WeakRelay
open Matrix
namespace Code
variable (D : Code)

set_option maxHeartbeats 1800000

theorem heard_fresh : volume 2 D.heard = (1+D.p)^2 := by
  unfold volume
  rw [det_fin_two]
  norm_num [gram, residual, tailForm, heard, source, basis, dotProduct, Fin.sum_univ_succ, p]; ring

theorem heard_private : volume 3 D.heard = 1+D.p := by
  unfold volume
  rw [det_fin_two]
  norm_num [gram, residual, tailForm, heard, source, basis, dotProduct, Fin.sum_univ_succ, p]; ring

theorem dest_private : volume 3 D.dest =
    (1+D.p)*(1+D.repeatGain^2) + D.p * D.repeatGain := by
  unfold volume
  rw [det_fin_two]
  norm_num [gram, residual, tailForm, dest, relay, heard, source, basis, dotProduct, Fin.sum_univ_succ, p]; ring

theorem dest_all : volume 0 D.dest =
    D.q^2 + D.repeatGain^2 * (D.q * (1+D.p) - D.p^2) := by
  unfold volume
  rw [det_fin_two]
  norm_num [gram, residual, tailForm, dest, relay, heard, source, basis, dotProduct, Fin.sum_univ_succ, q, p]; ring

theorem joint_formula : D.joint =
    (D.q^2 + D.repeatGain^2 * (D.q*(1+D.p)-D.p^2)) / (1+D.repeatGain^2) := by
  rw [joint,dest_all,noise]

theorem split_formula : D.splitRateRatio =
    (1+D.p)^2 + (1+D.p)*D.p*D.repeatGain / (1+D.repeatGain^2) := by
  rw [splitRateRatio,heard_fresh,heard_private,dest_private,noise]
  have hp : 0 < 1+D.p := by unfold p; positivity
  have ha : 0 < 1+D.repeatGain^2 := by positivity
  field_simp

end Code

end TruthMines.Results.WeakRelay
