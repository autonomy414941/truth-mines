module

public import TruthMines.Results.VacuumCumulativeContinuation.ModeRate
public import TruthMines.Results.VacuumCumulativeContinuation.Polynomial
public import TruthMines.Results.VacuumCumulativeContinuation.LocalDiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Spacetime fluxes and the diagonal first variation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V}

def baseFlux (g : Sym2Field4) (q : V) := flow (modes g q)
def firstFlux (g : Sym2Field4) (d : Idx) (q : V) := flow (modesD g q d)
def correction (g : Sym2Field4) (q : V) (i : Idx) :=
  if i = 0 then 2 * cubic (modes g q) else 0
def corrected (g : Sym2Field4) (q : V) (i : Idx) :=
  (∑ d, firstFlux g d q i) + correction g q i

def diagonalPart (g : Sym2Field4) (p : V) (F : V → Idx → ℝ) (a : Idx) :=
  derivAlong g p a (fun q => F q a) + ∑ b, gamma g p a b a * F p b

theorem Region.base_regular (h : Region g U) (hp : p ∈ U) (a : Idx) :
    ContDiffAt ℝ 1 (fun q => baseFlux g q a) p :=
  ((h.modes_rate hp a).quadratic a).regular

theorem Region.first_regular (h : Region g U) (hp : p ∈ U) (d a : Idx) :
    ContDiffAt ℝ 1 (fun q => firstFlux g d q a) p :=
  ((h.modesD_rate hp a d).quadratic a).regular

theorem Region.correction_rate (h : Region g U) (hp : p ∈ U) (a : Idx) :
    Rate g p a (fun q => correction g q a)
      (if a = 0 then 2 * changeCubic (modes g p)
        (modesD g p a + changing g p a (modes g p)) else 0) := by
  by_cases ha : a = 0
  · simpa only [correction,ha,ite_true] using ((h.modes_rate hp a).third.scale 2)
  · simp only [correction,ha,ite_false]
    exact Rate.const _ _ _ _

theorem Region.corrected_regular (h : Region g U) (hp : p ∈ U) (a : Idx) :
    ContDiffAt ℝ 1 (fun q => corrected g q a) p :=
  (ContDiffAt.sum fun d _ => h.first_regular hp d a).add (h.correction_rate hp a).regular

theorem Region.diagonal_sum (h : Region g U) (hp : p ∈ U) (a : Idx) :
    diagonalPart g p (corrected g) a =
      (∑ d, diagonalPart g p (firstFlux g d) a) + diagonalPart g p (correction g) a := by
  have hf (d : Idx) := (h.modesD_rate hp a d).quadratic a
  have hc := h.correction_rate hp a
  have hr := (Rate.sum hf).add hc
  have hsum : derivAlong g p a (fun q => corrected g q a) =
      (∑ d, derivAlong g p a (fun q => firstFlux g d q a)) +
      derivAlong g p a (fun q => correction g q a) := by
    rw [hc.rate]
    simp_rw [show ∀ d, derivAlong g p a (fun q => firstFlux g d q a) = _ from
      fun d => (hf d).rate]
    exact hr.rate
  unfold diagonalPart
  rw [hsum]
  simp only [corrected,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun b d => gamma g p a b a * firstFlux g d p b)]
  ring

def cost (X : Pair) (u : Triple) (a : Idx) :=
  coordWork X (tilt u X) (generator 0 u) a

theorem Region.base_diagonal (h : Region g U) (hp : p ∈ U) (a : Idx) :
    diagonalPart g p (baseFlux g) a =
      work (modes g p) (modesD g p a) a + cost (modes g p) (pushAt g p a) a := by
  obtain ⟨E,B,hx⟩ := h.polarized hp
  unfold diagonalPart baseFlux
  rw [((h.modes_rate hp a).quadratic a).rate,h.generate' hp,hx]
  exact cancel_rot E B _ _ _ a

theorem Region.first_diagonal (h : Region g U) (hp : p ∈ U) (d a : Idx) :
    diagonalPart g p (firstFlux g d) a =
      work (modesD g p d) (modesDD g p a d) a +
      work (modesD g p d) (mix (gamma g p a) (modesD g p) d) a +
      cost (modesD g p d) (pushAt g p a) a := by
  obtain ⟨E,B,hx⟩ := h.polarized_d hp d
  unfold diagonalPart firstFlux
  rw [((h.modesD_rate hp a d).quadratic a).rate,← work_add,h.generate' hp,hx]
  exact cancel_rot E B _ _ _ a

end TruthMines.Results.VacuumCumulativeContinuation
