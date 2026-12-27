/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodCoefficient

/-!
# Evaluation and absolute values with the entire measure normalization
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

public lemma Q_complex (n : ℤ) : ((Q v n).toReal : ℂ) = q v ^ n := by
  rw [Q,ENNReal.toReal_ofReal (zpow_pos (residue_pos v) _).le,Complex.ofReal_zpow,
    Complex.ofReal_natCast,q]

public lemma Q_norm (n : ℤ) : ‖q v ^ n‖ = (Q v n).toReal := by
  rw [← Q_complex,Complex.norm_of_nonneg ENNReal.toReal_nonneg]

namespace Level

variable {v} (P : Parameters) (χ : Scale v) (W : Functions v) {f : Section v}

public lemma layer_int (hu : supported v f) (hm : smooth v f) (m : Level) :
    Integrable (fun z => m.layer P χ W f z) (freeMeasure v) := by
  by_cases h : m.valid
  · rw [← chart_back h]
    let x := m.base
    let p := -m.w
    let n := fromChart x p
    have hi := local_integrable x 1 1 (opposite v χ) p hu hm
    have hj := ((change_measure v n.gap n.w).integrable_comp_emb
      (change_embedding v n.gap n.w)).mpr (hi.smul_measure ENNReal.ofReal_ne_top)
    simp only [layer_chart]
    exact hj.const_mul (n.coefficient v P W)
  · simp only [layer,amplitude,ite_eq_right h,mul_zero,zero_mul]
    exact integrable_zero _ _ _

@[expose] public def cellIntegral (f : Section v) (m : Level) : ℂ :=
  q v ^ m.modulus * ∫ z, m.layer P χ W f z ∂freeMeasure v

@[expose] public def cellNorm (f : Section v) (m : Level) : ℝ :=
  (Q v m.modulus).toReal * ∫ z, ‖m.layer P χ W f z‖ ∂freeMeasure v

public lemma cell_invalid (m : Level) (h : ¬m.valid) :
    cellIntegral P χ W f m = 0 ∧ cellNorm P χ W f m = 0 := by
  simp [cellIntegral,cellNorm,layer,amplitude,h]

variable {P χ W} {α : Satake}
  (hu : supported v f) (hm : smooth v f) (hs : spherical v f)
  (hw : unramified v (opposite v χ) α W) (hc : P.cone (rootQ v)) (x : Base) (p : ℤ)
include hu hm hs hw hc

public lemma cell_eval :
    cellIntegral P χ W f (fromChart x p) = zeta v (opposite v χ) f P α W (x,p) := by
  let m := fromChart x p
  have he := (change_measure v m.gap m.w).integral_comp (change_embedding v m.gap m.w)
    (localWave (opposite v χ) f x p 1 1)
  rw [integral_smul_measure,Complex.real_smul,Q_complex] at he
  simp only [cellIntegral,layer_chart,zeta,integral_const_mul]
  rw [he,orbital_free x (opposite v χ) p hu hm hs,← chart_coefficient x p hw hc]
  unfold jacobian
  dsimp only [m]
  ring

public lemma cell_absolute :
    cellNorm P χ W f (fromChart x p) = ‖weight v P α W x p‖ * fiberNorm v f x := by
  let m := fromChart x p
  have he := (change_measure v m.gap m.w).integral_comp (change_embedding v m.gap m.w)
    (fun z : Free v => ‖f x 1 z.1 z.2‖)
  rw [integral_smul_measure,smul_eq_mul] at he
  simp only [cellNorm,layer_chart,localWave,norm_mul,oscillator,phase_norm,
    mul_one,integral_const_mul]
  rw [he,fiber_free x hu hm hs,← chart_coefficient x p hw hc,norm_mul,norm_mul,Q_norm,Q_norm]
  unfold jacobian
  dsimp only [m]
  ring

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
