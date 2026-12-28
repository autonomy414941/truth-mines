module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Square

/-!
# Resolving a crossing square into two reflected paths
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology

variable {N : ℕ} (i : Fin 3) (x : SiteZ4)

/-- The path between the fixed corners through the positive vertex. -/
def bridge (u : InfiniteGaugeConfig N) (_ : Unit) : SUN N :=
  u (shiftSiteZ4 x 0,i.succ) * (u (shiftSiteZ4 x i.succ,0))⁻¹

theorem continuous_bridge : Continuous (bridge i x (N := N)) :=
  continuous_pi fun _ => (continuous_apply _).mul (continuous_apply _).inv

theorem depends_bridge (h : height i x = -1) :
    DependsOn (bridge i x (N := N)) (positive i) := by
  intro u v huv
  have he (j : Fin 4) (hj : reversed i j) : 0 ≤ height i (shiftSiteZ4 x j) := by
    rw [shift_eq, height_add, height_unit, h, rise, ite_eq_left hj]
    norm_num
  funext a
  exact congrArg₂ (· * ·)
    (huv _ ((mem_positive_iff i _).2 (he 0 (.inl rfl))))
    (congrArg Inv.inv (huv _ ((mem_positive_iff i _).2 (he i.succ (.inr rfl)))))

theorem mirror_bridge (h : height i x = -1) (u : InfiniteGaugeConfig N) :
    bridge i x (mirror i u) () = (u (x,0))⁻¹ * u (x,i.succ) := by
  have he (j : Fin 4) (hj : reversed i j) : site i (shiftSiteZ4 x j) = shiftSiteZ4 x j := by
    apply site_fixed
    rw [shift_eq, height_add, height_unit, h, rise, ite_eq_left hj]
    norm_num
  simp only [bridge, mirror, edge, back, he 0 (.inl rfl), he i.succ (.inr rfl),
    perm_succ, perm_zero, ite_eq_left (show reversed i 0 from .inl rfl),
    ite_eq_left (show reversed i i.succ from .inr rfl), inv_inv]
  simp [shift_eq]

open WilsonTransfer

/-- A diagonal crossing plaquette is a single Wilson kinetic coupling,
without gauge fixing or altering its sign or factor of N. -/
theorem cost_bridge (h : height i x = -1) (u : InfiniteGaugeConfig N) :
    cost x 0 i.succ u = wilsonKernelEnergy (bridge i x u) (bridge i x (mirror i u)) := by
  simp only [wilsonKernelEnergy, Fintype.sum_unique, show (default : Unit) = () from rfl, mirror_bridge i x h]
  unfold cost infinitePlaquetteHolonomy bridge
  rw [mul_assoc, mul_assoc, trace_cycle (u (x,0))]
  simp [mul_assoc]

theorem cost_fixed (h : height i x = -1) (u : InfiniteGaugeConfig N) :
    cost x 0 i.succ (mirror i u) = cost x 0 i.succ u := by
  rw [cost_bridge i x h, cost_bridge i x h, mirror_involutive i u]
  unfold wilsonKernelEnergy
  apply Finset.sum_congr rfl
  intro a _
  rw [← re_trace_sun_inv (bridge i x (mirror i u) a * _), mul_inv_rev, inv_inv]

end TruthMines.LatticeSpectralCondition.Wilson
