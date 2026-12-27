module

public import TruthMines.Results.VacuumCumulativeContinuation.Magnetic
public import TruthMines.Results.VacuumCumulativeContinuation.FourFlux
import Mathlib.Tactic.Ring

/-! # Differentiating the tangential magnetic flux -/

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

variable {g : Sym2Field4} {p : V} {a : Idx} {U : Set V}

theorem mag_rate {X K : V → A3} {Y Z : A3}
    (hx : MatRate g p a X Y) (hk : MatRate g p a K Z) (i : J) :
    Rate g p a (fun q => magFlux (X q) (K q) i) (varyMag (X p) (K p) Y Z i) := by
  have hm : Rate g p a (fun q => mag2 (X q)) (2 * inn (X p) Y) :=
    (hx.inner hx).congr (by rw [inn_sym Y,two_mul])
  have hc : Rate g p a (fun q => comm (X q) (K q) i)
      (comm Y (K p) i + comm (X p) Z i) :=
    (Rate.sum fun j => hx.spin_product hk i j).congr
      (by simp only [comm,Finset.sum_add_distrib])
  exact hm.mul hc

def magneticPart (g : Sym2Field4) (p : V) := (modes g p).2
def magSlope (g : Sym2Field4) (p : V) (a : Idx) :=
  (modesD g p a).2 - spin (pushAt g p a) (modes g p).1

def magVector (g : Sym2Field4) (p : V) : Idx → ℝ :=
  Fin.cases 0 (magFlux (magneticPart g p) (spatialShape g p))

theorem Region.mag_slope (h : Region g U) (hp : p ∈ U) (a : Idx) :
    MatRate g p a (magneticPart g)
      (magSlope g p a + spinBoth (spinAt g p a) (magneticPart g p)) := by
  obtain ⟨E,B,he⟩ := h.polarized hp
  have hv := (h.modes_rate hp a).magnetic
  have hr : (modesD g p a + changing g p a (modes g p)).2 =
      magSlope g p a + spinBoth (spinAt g p a) (magneticPart g p) := by
    unfold magSlope magneticPart changing act
    rw [he]
    simp only [blocks,Prod.snd_add,spinBoth_symmetric]
    abel
  rw [hr] at hv
  exact hv

theorem Region.mag_regular (h : Region g U) (hp : p ∈ U) (i : Idx) :
    ContDiffAt ℝ 1 (fun q => magVector g q i) p := by
  cases i using Fin.cases with
  | zero =>
    simp only [magVector, Fin.cases_zero]
    exact contDiffAt_const
  | succ i =>
    simp only [magVector, Fin.cases_succ]
    exact (mag_rate (h.mag_slope hp 0) (h.spatial_rate hp 0) i).regular

theorem Region.mag_space (h : Region g U) (hp : p ∈ U) (i : J) :
    diagonalPart g p (magVector g) i.succ =
      varyMag (magneticPart g p) (spatialShape g p) (magSlope g p i.succ)
        (shapeD g p i.succ + shapeTilt (pushAt g p i.succ) (shape g p)) i := by
  let a := i.succ
  have hr := h.spatial_rate hp a
  rw [add_comm (spinBoth _ _),← add_assoc] at hr
  have hd := (mag_rate (h.mag_slope hp a) hr i).rate
  unfold diagonalPart
  rw [Fin.sum_univ_succ]
  simp only [magVector,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add]
  rw [hd,h.generate' hp i.succ]
  exact spin_cancel _ _ _ _ _ _ i

theorem Region.mag_time (h : Region g U) (hp : p ∈ U) :
    diagonalPart g p (magVector g) 0 =
      ∑ i : J, pushAt g p 0 i * magFlux (magneticPart g p) (spatialShape g p) i := by
  unfold diagonalPart
  rw [Fin.sum_univ_succ]
  simp only [magVector,Fin.cases_zero,Fin.cases_succ,(Rate.const g p 0 0).rate,mul_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := (h.shape_coeff hp 0 i.succ).symm.trans (h.shape_push hp 0 i)
  rw [hs]

end TruthMines.Results.VacuumCumulativeContinuation
