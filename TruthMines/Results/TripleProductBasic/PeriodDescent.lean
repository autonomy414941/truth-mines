/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodFrame
public import TruthMines.Results.TripleProductBasic.CovariantWave

/-!
# Unipotent descent and right compact invariance of the period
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

variable {v} {χ : Scale v} {α : Satake} {W : Functions v} {F : Bundle v}
  {b : Physical v} {f : Section v} (P : Parameters)
  (hw : unramified v (opposite v χ) α W) (hb : Extends F b) (hf : Lifts (opposite v χ) f F)

include hw hb hf

public lemma period_compact (k : KParts v) (g : Gamma v) :
    period v P W b (g * pack v k) = period v P W b g := by
  obtain ⟨u,h,m,k',rfl⟩ := decompose v g
  have he : pack v k' * pack v k = pack v (k'*k) := Prod.ext rfl (Prod.ext rfl (one_mul _))
  rw [mul_assoc _ (pack v k'),he,← Level.frame,← Level.frame,
    m.period_frame P u h (k'*k) hw hb hf,m.period_frame P u h k' hw hb hf]

public lemma period_stabilizer (u : Uppers v) (h : ShortUppers v) (hz : free u h = 0)
    (g : Gamma v) :
    period v P W b (upper v u h * g) = period v P W b g := by
  obtain ⟨u',h',m,k,rfl⟩ := decompose v g
  rw [← mul_assoc,← mul_assoc,← upper_mul,← Level.frame,← Level.frame,
    m.period_frame P _ _ _ hw hb hf,m.period_frame P _ _ _ hw hb hf,free_mul,hz,zero_add]

public lemma period_coordinates (m : Level) (u : Uppers v) (h : ShortUppers v) (k : KParts v)
    (z : Free v) :
    onGroup v (period v P W b) (m.frame u h k,z) = m.layer P χ W f (z + free u h) := by
  obtain ⟨u',h',he,_,hz⟩ := input_exists z
  rw [onGroup,he,Level.frame,← mul_assoc,← mul_assoc,← upper_mul,← Level.frame,
    m.period_frame P _ _ _ hw hb hf,free_mul,hz]

public lemma period_continuous : Continuous (onGroup v (period v P W b)) := by
  have hc := (uniform_pack (period_compact P hw hb hf)).cont
  exact hc.comp ((continuous_input v).comp continuous_snd |>.mul continuous_fst)

end Fourier

end TruthMines.Results.TripleProductBasic
