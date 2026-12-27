/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.RadialShift
public import TruthMines.Results.TripleProductBasic.Torus

/-!
# Removing the split stabilizer

Each long block contributes 2l and each short block l to the
exponent in the pushforward measure. The central coordinate
contributes counting measure.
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

attribute [local instance] radial_sigmaFinite countableT

public lemma root_order_two (m : Fin 2 → ℤ) : positiveRootOrderSum m = m 1 - m 0 := by
  have hp : positiveRootPairs 2 = {(0,1)} := by decide
  simp [positiveRootOrderSum,hp]

@[expose] public def d3 (l : ℤ) : B → ℤ := ![0,0,l]
@[expose] public def d2 (l : ℤ) : Fin 2 → ℤ := ![0,l]

@[expose] public def dilation (l : ℤ) : Gamma v :=
  (fun _ => iwasawaDiagonal v (d3 l),fun _ => iwasawaDiagonal v (d2 l),
    Multiplicative.ofAdd (2*l))

private lemma triple_shift {n : ℕ} (m : Fin n → ℤ) (j : ℤ) (h : positiveRootOrderSum m = j) :
    MeasurePreserving (fun g : B → FinitePlaceGL n v => fun i => iwasawaDiagonal v m * g i)
      (Measure.pi fun _ => radialMeasure v n)
      (Q v (j*3) • Measure.pi fun _ => radialMeasure v n) := by
  have hs := radial_shift v m
  rw [h] at hs
  have ht : Q v j ≠ ⊤ := ENNReal.ofReal_ne_top
  let : SigmaFinite (Q v j • radialMeasure v n) := by
    rw [← ENNReal.coe_toNNReal ht]
    exact inferInstanceAs (SigmaFinite ((Q v j).toNNReal • radialMeasure v n))
  have he : Measure.pi (fun _ : B => Q v j • radialMeasure v n) =
      Q v (j*3) • Measure.pi fun _ => radialMeasure v n := by
    apply Measure.pi_eq
    intro s _
    simp only [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,prod_mul_distrib]
    rw [prod_const,card_univ,Fintype.card_fin,Q_pow,Nat.cast_ofNat]
  rw [← he]
  exact project_three (fun _ => hs)

public lemma dilation_shift (l : ℤ) :
    MeasurePreserving (fun g => dilation v l * g) (flagMeasure v)
      (Q v (9*l) • flagMeasure v) := by
  have h₃ := triple_shift v (d3 l) (2*l) (by rw [root_order_three]; simp [d3])
  have h₂ := triple_shift v (d2 l) l (by rw [root_order_two]; simp [d2])
  have ht := measurePreserving_mul_left Measure.count (Multiplicative.ofAdd (2*l))
  have h := h₃.prod (h₂.prod ht)
  rw [Measure.prod_smul_left,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,← Q_add,show 2*l*3 + l*3 = 9*l by ring] at h
  exact h

public lemma order_mul (g h : Gamma v) : order v (g*h) = order v g + order v h := by
  simp only [order,Prod.snd_mul,Prod.fst_mul,Pi.mul_apply,map_mul,FinPlace.ord_mul,
    sum_add_distrib]

public lemma grade_mul (g h : Gamma v) : grade v (g*h) = grade v g + grade v h := by
  simp only [grade,order_mul,Prod.snd_mul,toAdd_mul]
  ring

public lemma order_dilation (l : ℤ) : order v (dilation v l) = 3*l := by
  simp [order,dilation,iwasawaDiagonal,Gn.det_diag,Fin.prod_univ_two,d2,FinPlace.ord_zpow,
    FinPlace.ord_uniformizer]

public lemma grade_dilation (l : ℤ) : grade v (dilation v l) = -l := by
  rw [grade,order_dilation]
  change 3*l - 2*(2*l) = -l
  ring

end Fourier

end TruthMines.Results.TripleProductBasic
