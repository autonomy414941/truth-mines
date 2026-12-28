module

public import TruthMines.Results.VacuumHarmonicContinuation.VerticalControl
public import TruthMines.Results.VacuumHarmonicContinuation.CriticalEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The critical block in the adapted tetrad of the harmonic region -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def axes3 (g : Sym2Field4) (p : V) (i : J) : Col := adapted g p i.succ

def scaled (g : Sym2Field4) (p : V) (i j : Idx) :=
  -(admLapse4 g p)^2 * T g 2 p ![i,j]

def second (g : Sym2Field4) (p : V) : BGL.Square :=
  fun i j => scaled g p i.succ j.succ

def accel (g : Sym2Field4) (p : V) : BGL.Triple :=
  fun i => scaled g p i.succ 0

theorem tetrad (h : Region g U) (hp : p ∈ U) : spatialFrame (g p) (axes3 g p) := by
  constructor
  · intro i
    change adapted g p i.succ 0 = 0
    simp [frame_time]
  intro i j
  rw [axes3,axes3,h.ortho p hp]
  simp [minkowskiMetric4,Matrix.diagonal_apply]

theorem scaled_eval (g : Sym2Field4) (p : V) (i j : Idx) :
    clockForm g p (adapted g p i) (adapted g p j) = scaled g p i j := by
  change (admLapse4 g p)^2 *
    (∑ μ, adapted g p i μ * ∑ ν, adapted g p j ν * christoffel4 g p 0 μ ν) =
    -(admLapse4 g p)^2 * (∑ μ, adapted g p i μ *
      ∑ ν, adapted g p j ν * jetTime g 2 p (Fin.cons μ ![ν]))
  simp only [secondJet,mul_neg,Finset.sum_neg_distrib,neg_mul,neg_neg]

theorem block_eval (h : Region g U) (hp : p ∈ U) {r : ℝ} (hc : criticalBound g p r) :
    blockBound (second g p) (accel g p) r := by
  have hh := hc (axes3 g p) (tetrad h hp)
  change blockBound (fun i j => clockForm g p (adapted g p i.succ) (adapted g p j.succ))
    (fun i => clockForm g p (adapted g p i.succ) (adapted g p 0)) r at hh
  simp_rw [scaled_eval] at hh
  exact hh

theorem scaled_sym (h : Region g U) (hp : p ∈ U) (i j : Idx) :
    scaled g p i j = scaled g p j i := by
  have he : T g 2 p ![i,j] - T g 2 p ![j,i] = 0 :=
    congrFun (hessian_sym h hp) ![i,j]
  simp only [scaled,sub_eq_zero.mp he]

theorem second_mass (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) :
    scaled g p 0 0 = BGL.mass (second g p) := by
  have he := trace_solve (T g 2 p) Fin.elim0
  rw [harmonic h hp hw,Pi.zero_apply,sub_zero] at he
  unfold BGL.mass second scaled
  rw [← Finset.mul_sum]
  exact congrArg (-(admLapse4 g p)^2 * ·) he

theorem scaled_rate (h : Region g U) (hp : p ∈ U) (hn : 0 < admLapse4 g p)
    (i : Idx) : admLapse4 g p * derivAlong g p i (logN g) = scaled g p i 0 := by
  rw [(along_lapse h hp hn i).rate,scaled]
  ring

theorem trace_mass (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) :
    (admLapse4 g p)^2 * normalTrace g p = BGL.mass (second g p) := by
  rw [← second_mass h hp hw,normalTrace,scaled,neg_mul,mul_neg]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
