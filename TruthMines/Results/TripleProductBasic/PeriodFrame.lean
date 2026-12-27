/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Period
public import TruthMines.Results.TripleProductBasic.GroupValue
public import TruthMines.Results.TripleProductBasic.WhittakerMatrix
public import TruthMines.Results.TripleProductBasic.Orbital

/-!
# Cancellation of the top roots in every matrix frame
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
  {b : Physical v} {f : Section v}

@[expose] public def linear (z : Free v) : LocalField v := z.2 + ∑ i, z.1 i

public lemma linear_free (u : Uppers v) (h : ShortUppers v) :
    linear (free u h) = ∑ i, lastRoot u i := by
  simp only [linear,free,Pi.sub_apply,sum_sub_distrib]
  abel

private lemma cancel_phase (χ : Scale v) (a b : LocalField v) :
    phase v χ a * phase v (opposite v χ) (a + b) =
      phase v (opposite v χ) b := by
  have hn : phase v χ a = phase v (opposite v χ) (-a) := by
    change (Place.fin v).psi (χ.val.val * a) = (Place.fin v).psi ((-χ.val.val) * (-a))
    rw [neg_mul_neg]
  rw [hn,← AddChar.map_add_eq_mul,neg_add_cancel_left]

namespace Level

variable (m : Level) (P : Parameters) (u : Uppers v) (h : ShortUppers v) (k : KParts v)

public lemma eta_frame :
    eta v P (m.frame u h k) = eta v P (m.torus v) := by
  have ht : (m.frame u h k).2.2.toAdd = (m.torus v).2.2.toAdd := m.frameTime u h k
  have hd (i) : v.ord (Gn.det ((m.frame u h k).2.1 i)) = v.ord (Gn.det ((m.torus v).2.1 i)) := by
    change v.ord (Gn.det ((h i).val * iwasawaDiagonal v (m.H i) * (k.2 i).val)) =
      v.ord (Gn.det (iwasawaDiagonal v (m.H i)))
    rw [map_mul,map_mul,short_det,one_mul,FinPlace.ord_mul,
      GodementJacquet.determinant_order_eq_zero_of_integral v _ (k.2 i).property,add_zero]
  simp only [eta,grade,ht,hd,frameOrder,order_torus]

public lemma whittaker_frame (hw : unramified v (opposite v χ) α W) :
    (∏ i, W i ((m.frame u h k).1 i)) =
      phase v (opposite v χ) (start u + linear (free u h)) *
        ∏ i, W i (iwasawaDiagonal v (m.L i)) := by
  rw [linear_free,start,← sum_add_distrib,phase_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change W i ((u i).val * iwasawaDiagonal v (m.L i) * (k.1 i).val) = _
  rw [(hw i).1.right,two_roots (hw i).1]
  rfl

@[expose] public def layer (χ : Scale v) (W : Functions v) (f : Section v) (z : Free v) : ℂ :=
  eta v P (m.torus v) * m.amplitude v f z *
    (phase v (opposite v χ) (linear z) * ∏ i, W i (iwasawaDiagonal v (m.L i)))

public lemma period_frame (hw : unramified v (opposite v χ) α W)
    (hb : Extends F b) (hf : Lifts (opposite v χ) f F) :
    period v P W b (m.frame u h k) = m.layer P χ W f (free u h) := by
  rw [period,eta_frame,m.generator_frame hb hf,m.whittaker_frame u h k hw,layer,
    ← cancel_phase χ (start u) (linear (free u h))]
  ring

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
