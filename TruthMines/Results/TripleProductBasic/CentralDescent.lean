/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.CentralCharacter
public import TruthMines.Results.TripleProductBasic.CentralEigen
public import TruthMines.Results.TripleProductBasic.CentralGeometry

/-!
# Absorption of the GL₁ variables in the actual integral

Both compact scalar units and the unrestricted auxiliary scalars
can vary independently with the effective group point.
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

namespace Central

variable {v} {χ : Scale v} {α : Satake} {W : Functions v}
  {b : Physical v} {A : Weights} {P : Parameters}

private lemma unit_tensor (hb : physicalCompact v b) (ε : Angular v)
    (p : Ambient v) (g : Groups v) :
    b (turn v p (1,ε)) g = b p g := by
  have he := hb p (1,ε) g 1
  simpa only [block,Pi.one_apply,Subgroup.coe_one,map_one,inv_one,one_mul,mul_one] using he

public lemma absorb (P : Parameters) (hw : unramified v χ α W) (hb : physicalCompact v b)
    (a : Scalars v) (ε : Angular v) (x : Gamma v) :
    (representative a ε x).value P α W b = period v P W b x := by
  rw [Arguments.value,invariant,multiplier,blocks,point,unit_tensor hb,period,generator]
  congr 1
  exact prod_congr rfl (fun i _ => auxiliary (a i) hw i (x.1 i))

public lemma original (hw : unramified v χ α W) (hb : physicalCompact v b)
    (ht : groupFormula v P W A (period v P W b)) : originalFormula P α W A b := by
  intro a ε
  have he : (fun g => (representative (a g) (ε g) g).value P α W b) =
      period v P W b := funext fun x => absorb P hw hb _ _ x
  rw [he]
  exact ht

end Central

end Fourier

end TruthMines.Results.TripleProductBasic
