import TruthMines.FanSubfieldObstruction.NrcTangentRankData
import TruthMines.FanSubfieldObstruction.GlynnFastProduct
import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks

/-!
# Unimodular degree-two polynomial left inverse on the rational-tangent pencil

Appending the free coordinate `row 177` to the `210 × 77` mixed pencil on the
infinity tangent line yields an augmented pencil `A + T B` over `GF(9)[T]`
with an exact degree-two polynomial left inverse `(P₀ + T P₁ + T² P₂)(A + T B) = I`.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant.TangentRankCertificate

open Finset Matrix GlynnPacked GlynnBoundary
open GlynnSplitWords (compact wide)
open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def unpack (w : Nat) : Row 77 :=
  ((BitVec.ofNat 77 w, BitVec.ofNat 77 (w >>> 77)),
   (BitVec.ofNat 77 (w >>> 154), BitVec.ofNat 77 (w >>> 231)))

private def input (b : Bool) :=
  if b then TangentRankData.linearRows else TangentRankData.constantRows

def packed (b : Bool) (s : Fin 211) := unpack (compact (input b) s.val)
def raw (b : Bool) (s : Fin 211) (k : Fin 77) := read (packed b s) k

def result (d : Fin 3) (b : Bool) (j : Fin 77) :=
  unpack (compact (TangentRankData.image d b) j.val)
def entry (d : Fin 3) (b : Bool) (j k : Fin 77) := read (result d b j) k

private theorem wide_input : ∀ b (s : Fin 211),
    wide (input b) s.val = GlynnFast.encode (packed b s) := by
  intro b
  cases b <;> check_rows

private theorem wide_output : ∀ d b (j : Fin 77),
    wide (TangentRankData.image d b) j.val = GlynnFast.encode (result d b j) := by
  intro d b
  fin_cases d <;> cases b <;> check_rows

private theorem checked : ∀ d b (j : Fin 77),
    GlynnFast.checkRow 211 (TangentRankData.co d j.val) (wide (input b)) 1
      (wide (TangentRankData.image d b) j.val) := by
  intro d b
  fin_cases d <;> cases b <;> check_rows

def weight (d : Fin 3) (j : Fin 77) (s : Fin 211) :=
  GlynnFast.coeff (GlynnFast.entry (TangentRankData.co d j.val) s.val)

theorem product_eq (d : Fin 3) (b : Bool) (j k : Fin 77) :
    ∑ s, weight d j s * raw b s k = entry d b j k := by
  simpa only [weight, raw, entry, show GlynnFast.coeff 1 = 1 by decide, one_mul] using
    GlynnFast.checked_product (by decide) (TangentRankData.co d j.val) (wide (input b))
      (packed b) (wide_input b) 1 (result d b j) (wide_output d b j ▸ checked d b j) k

def scalar : Fin 4 → F9 := ![1, 0, 0, 0]

def coefficientRow (j : Fin 77) : Fin 4 → Row 77 :=
  ![result 0 false j,
    add (result 1 false j) (result 0 true j),
    add (result 2 false j) (result 1 true j),
    result 2 true j]

theorem coefficients : ∀ (d : Fin 4) (j : Fin 77),
    coefficientRow j d = scale (scalar d) (packedUnit j) := by
  intro d
  fin_cases d <;> check_rows

theorem unit_read : ∀ j k : Fin 77, read (packedUnit j) k = if j = k then 1 else 0 := by
  decide +kernel

end TruthMines.FanSubfieldObstruction.NrcSecant.TangentRankCertificate
