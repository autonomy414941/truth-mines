/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LongRows
public import TruthMines.Results.TripleProductBasic.Extension

/-!
# Evaluation of the normalized orbit vector

All matrix variables are retained in the input. Vanishing outside
admissible integer levels follows from the extension itself.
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

namespace Level

variable (m : Level)

@[expose] public def degree := m.t + m.aux - ∑ i, m.κ i

@[expose] public def amplitude (f : Section v) (z : Free v) : ℂ :=
  if m.valid then
    (rootQ v : ℂ) ^ m.degree *
      f m.base 1 (change v m.gap m.w z).1 (change v m.gap m.w z).2
  else 0

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
include hb hf

public lemma generator_frame (u : Uppers v) (h : ShortUppers v) (k : KParts v) :
    generator v b (m.frame u h k) = phase v χ (start u) * m.amplitude v f (free u h) := by
  have hn : (rootQ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  rw [generator,m.frameTime,m.frameOrder,m.base_frame,hb.1,m.reduced_matrices,prolong]
  by_cases hi : (0 : Levels) ≤ m.T ∧ (0 : Levels) ≤ m.κ
  swap
  · have hx : ¬ m.valid := fun a => hi ⟨a.1,a.2.1⟩
    rw [ite_eq_right hi,amplitude,ite_eq_right hx,mul_zero,mul_zero]
  rw [ite_eq_left hi,hf,value,← Level.base]
  by_cases hd : m.base.diagonal = m.diag
  swap
  · have hx : ¬ m.valid := fun a => hd a.2.2
    rw [ite_eq_right hd,amplitude,ite_eq_right hx,mul_zero,mul_zero,mul_zero]
  have hx : m.valid := ⟨hi.1,hi.2,hd⟩
  rw [ite_eq_left hd,amplitude,ite_eq_left hx,m.last_reduced]
  change (rootQ v : ℂ) ^ (m.t + m.aux) * ((rootQ v : ℂ) ^ (-(∑ i, m.κ i)) *
    (charge v (opposite v χ) m.base.T (m.reduced u h) *
      f m.base 1 (change v m.gap m.w (free u h)).1 (change v m.gap m.w (free u h)).2)) = _
  rw [m.charge_reduced u h χ hi.1,degree,sub_eq_add_neg,zpow_add₀ hn (m.t + m.aux)]
  ring

public lemma generator_input (z : Free v) (k : KParts v) :
    generator v b (input v z * (m.torus v * pack v k)) = m.amplitude v f z := by
  obtain ⟨u,h,he,hs,hz⟩ := input_exists z
  rw [he,← mul_assoc,← frame,m.generator_frame hb hf,hs,hz,AddChar.map_zero_eq_one,one_mul]

end Level

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
include hb hf

public lemma generator_compact (k : KParts v) (g : Gamma v) :
    generator v b (g * pack v k) = generator v b g := by
  obtain ⟨u,h,m,k',rfl⟩ := decompose v g
  have he : pack v k' * pack v k = pack v (k'*k) := Prod.ext rfl (Prod.ext rfl (one_mul _))
  rw [mul_assoc _ (pack v k'),he,← Level.frame,← Level.frame,
    m.generator_frame hb hf,m.generator_frame hb hf]

public lemma generator_upper (u : Uppers v) (h : ShortUppers v) (z : Free v) (g : Gamma v) :
    generator v b (input v z * (upper v u h * g)) =
      phase v χ (start u) * generator v b (input v (z + free u h) * g) := by
  obtain ⟨u',h',m,k,rfl⟩ := decompose v g
  obtain ⟨u₀,h₀,he,hs,hz⟩ := input_exists z
  obtain ⟨u₁,h₁,he',hs',hz'⟩ := input_exists (z + free u h)
  rw [he,he']
  simp only [← mul_assoc,← upper_mul]
  rw [← Level.frame,← Level.frame,m.generator_frame hb hf,m.generator_frame hb hf]
  simp only [start_mul,free_mul,
    hs,hz,hs',hz',zero_add,AddChar.map_add_eq_mul,mul_assoc,add_assoc]

end Fourier

end TruthMines.Results.TripleProductBasic
