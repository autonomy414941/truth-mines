module

public import TruthMines.Results.VacuumHarmonicContinuation.ModelSpeed
public import TruthMines.Results.VacuumCurvatureContinuation.KasnerSymbols
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Direct verification of the harmonic equation for Kasner time -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Kasner
namespace Model

def power (i : Idx) : ℝ := if i = 0 then 1/10 else if i = 1 then -1/30 else 1/15

theorem scale_rate (i : Idx) (z : ℝ) : HasDerivAt (scale i) (power i * scale i z) z := by
  let s (t : ℝ) := 1/2+1/30*t
  have hh : HasDerivAt s (1/30) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (1/30:ℝ)).const_add (1/2:ℝ)
  rcases eq_or_ne i 0 with rfl|hi
  · change HasDerivAt (fun t => 1/10*Real.exp (3*s t)) (1/10*(1/10*Real.exp (3*s z))) z
    convert ((hh.const_mul 3).exp.const_mul (1/10:ℝ)) using 1
    ring
  rcases eq_or_ne i 1 with rfl|hk
  · change HasDerivAt (fun t => Real.exp (-s t)) (-1/30*Real.exp (-s z)) z
    convert hh.neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  unfold scale kasnerWindowScale4 power
  simp only [hi,hk,↓reduceIte]
  change HasDerivAt (fun t => Real.exp (2*s t)) (1/15*Real.exp (2*s z)) z
  convert (hh.const_mul 2).exp using 1
  ring

theorem timeSymbol (p : V) (i j : Idx) :
    Coordinate.christoffel dx gK p 0 i j =
      if i = j then power i * (scale i (p 0))^2 / (scale 0 (p 0))^2 else 0 := by
  have hn := (positive 0 (p 0)).ne'
  rcases eq_or_ne i 0 with rfl|hi
  · rw [symbols,(scale_rate j (p 0)).deriv]
    rcases eq_or_ne 0 j with hh|hh
    · subst j
      simp only [↓reduceIte]
      field_simp
    simp [hh]
  rw [Coordinate.christoffel,inverse,Finset.sum_eq_single 0]
  · rw [Matrix.diagonal_apply_eq,spatial_const _ _ _ _ hi,cross_const p j i 0 hi]
    rcases eq_or_ne i j with rfl|he
    · simp only [↓reduceIte,gK,diagonalTimeMetric4,Matrix.diagonal_apply_eq,hi]
      have hv := time_deriv p ((scale_rate i (p 0)).pow 2) 0
      simp only [Pi.pow_apply,↓reduceIte] at hv
      rw [hv]
      field_simp
      ring
    rw [cross_const _ _ _ _ he,ite_eq_right he]
    ring
  · intro k _ hk
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hk),zero_mul]
  exact fun h => (h (Finset.mem_univ _)).elim

theorem contracted (p : V) (i : Idx) :
    (∑ j, (gK p)⁻¹ i j * Coordinate.christoffel dx gK p 0 i j) =
      (if i = 0 then -power i else power i) / (scale 0 (p 0))^2 := by
  simp only [timeSymbol,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,inverse,Matrix.diagonal_apply_eq]
  have hi := (positive i (p 0)).ne'
  rcases eq_or_ne i 0 with rfl|hh
  · simp only [↓reduceIte]
    field_simp
  simp only [hh,↓reduceIte]
  field_simp

theorem harmonic : waveTime gK univ := by
  intro p _
  simp_rw [contracted]
  norm_num [Fin.sum_univ_four,power]
  ring

end Model

end TruthMines.Results.VacuumHarmonicContinuation
