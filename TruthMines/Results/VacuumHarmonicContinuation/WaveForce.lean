module

public import TruthMines.Results.VacuumHarmonicContinuation.TraceSwap
public import TruthMines.Results.VacuumHarmonicContinuation.CurvatureRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower and upper order wave sources with uniform constants -/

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

def waveK (Λ : ℝ) := 7000 * (1+Λ)^3
def source₂ (y s : ℝ) := y*s
def source₄ (y s j l : ℝ) := y*l + s*j + y^2*j + y*s^2 + y^3*s

theorem source_est {Λ y s j l : ℝ} (hb : 0 ≤ Λ)
    (hy : 0 ≤ y) (hs : 0 ≤ s) (hj : 0 ≤ j) (hl : 0 ≤ l) :
    let u := W₀ Λ s
    let v := W₁ Λ y s j
    let w := W₂ Λ y s j l
    let x := 4*(4*(u*j))
    let t := 3*(4*(v*s)) + 3*(4*(u*j))
    let z := 2*(4*(w*y)) + 2*(4*(v*s)) + 2*(4*(v*s)) + 2*(4*(u*j))
    4*(x+2*t+z)+8*z ≤ waveK Λ * source₄ y s j l := by
  dsimp only [W₀,W₁,W₂,waveK,source₄]
  apply sub_nonneg.mp
  ring_nf
  positivity

variable {Λ : ℝ} (h : Region g U) (hp : p ∈ U)
  (hn : 0 < admLapse4 g p) (hl : admLapse4 g p ≤ Λ)
include h hp hn hl

theorem force_low (hw : waveTime g U) :
    Fits (tr (T g 4 p)) (waveK Λ * source₂ (mag g 2 p) (mag g 3 p)) := by
  have hc := (recover_zero h hp hn hl).act (T_bound g 2 p)
  rw [← commute h hp 2] at hc
  apply (residue_est (fourth_relation h hp hw) hc).le
  have hb := (hn.trans_le hl).le
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  apply sub_nonneg.mp
  unfold waveK source₂ W₀
  push_cast
  ring_nf
  positivity

theorem force_high (hw : waveTime g U) :
    Fits (tr (T g 6 p)) (waveK Λ * source₄ (mag g 2 p) (mag g 3 p) (mag g 4 p)
      (mag g 5 p)) := by
  have hs := recover_zero h hp hn hl
  have hj := recover_one h hp hn hl
  have hk := recover_two h hp hn hl
  have ha := hs.act (T_bound g 4 p)
  rw [← commute h hp 4] at ha
  have hb (d : Idx) := ((hj d).act (T_bound g 3 p)).add
    (hs.act ((T_bound g 4 p).cut d))
  have hc (d e : Idx) := ((((hk d e).act (T_bound g 2 p)).add
    ((hj e).act ((T_bound g 3 p).cut d))).add ((hj d).act ((T_bound g 3 p).cut e))).add
      (hs.act (((T_bound g 4 p).cut d).cut e))
  have hh (d e : Idx) := secondCommute h hp 2 d e
  unfold slice at hh hc
  simp_rw [← firstCommute h hp 3] at hb
  simp_rw [← hh] at hc
  refine (trace_swap (sixth_relation h hp hw) ha hb hc).le ?_
  push_cast
  exact source_est ((hn.trans_le hl).le) (mag_nn g 2 p) (mag_nn g 3 p)
    (mag_nn g 4 p) (mag_nn g 5 p)

theorem force_curl (n : ℕ) :
    Fits (curl (T g (n+2) p)) (n*(4*(W₀ Λ (mag g 3 p)*mag g n p))) := by
  rw [commute h hp n]
  exact (recover_zero h hp hn hl).act (T_bound g n p)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
