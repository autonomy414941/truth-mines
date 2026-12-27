/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ResolveLevels

/-!
# Cancellation of orbit mass, squared amplitude and additive Jacobian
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

@[expose] public def cost (x : Base) : ℤ :=
  x.mass + ∑ i, (2 * (x.a i : ℤ) + 4 * x.b i)

@[expose] public def energyAt (f : Section v) (x : Base) (z : Free v) : ℝ≥0∞ :=
  energy (f x 1 z.1 z.2)

@[expose] public def term (f : Section v) (x : Base) : ℝ≥0∞ :=
  Q v (-cost x) * ∫⁻ z, energyAt v f x z ∂freeMeasure v

variable {v}

public lemma energyAt_measurable {f : Section v} (hs : smooth v f) (x : Base) :
    Measurable (energyAt v f x) :=
  energy_measurable ((hs x).continuous.comp
    (continuous_const.prodMk (continuous_id (X := Free v)))).measurable

namespace Level

variable (m : Level)

public lemma root_identity (h : m.valid) :
    m.modulus + (m.degree + ((∑ i, m.gap i) + m.w)) = -cost m.base := by
  have ha (i : B) : m.L i 0 = -((m.base.a i : ℤ) + m.base.b i) :=
    congrFun (congrFun h.2.2.symm i) 0
  have hb (i : B) : m.L i 2 = (m.base.b i : ℤ) + m.R i :=
    sub_eq_iff_eq_add.mp (congrFun (congrFun h.2.2.symm i) 2)
  have ht (i) : (m.base.T i : ℤ) = -m.P i := Int.toNat_of_nonneg (h.1 i)
  have hk (i) : (m.base.κ i : ℤ) = m.κ i := Int.toNat_of_nonneg (h.2.1 i)
  have hn (i) : -positiveRootOrderSum (m.H i) = m.P i - m.R i := by
    rw [root_order_two,neg_sub,P,R]
  simp only [modulus,hn,root_order_three,ha,hb,degree,aux,gap,w,cost,Base.mass,
    Nat.cast_add,ht,hk,Fin.sum_univ_three]
  ring

public lemma amplitude_integral {f : Section v} (hs : smooth v f) (h : m.valid) :
    Q v m.modulus * (∫⁻ z, energy (m.amplitude v f z) ∂freeMeasure v) =
      term v f m.base := by
  have hc := change_measure v m.gap m.w
  have hm := energyAt_measurable hs m.base
  simp only [amplitude,ite_eq_left h,energy_scale]
  change Q v m.modulus * (∫⁻ z, Q v m.degree * energyAt v f m.base (change v m.gap m.w z)
    ∂freeMeasure v) = _
  rw [lintegral_const_mul _ (by exact hm.comp hc.measurable),hc.lintegral_comp hm,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc (Q v m.degree),← Q_add,
    ← mul_assoc,← Q_add,m.root_identity h,term]

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
