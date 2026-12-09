import TruthMines.FanSubfieldObstruction.NrcSecantRankData
import TruthMines.FanSubfieldObstruction.GlynnFastProduct
import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks

/-!
# A polynomial left inverse on a secant of the quartic

Append the first free coordinate to the mixed matrix. A polynomial matrix
of degree four multiplies the augmented pencil to
$(T^2-(1+i))(T-(2+i)) I$. The packed row products establish its six
coefficient identities over the base field before any specialization.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant.RankCertificate

open Finset Matrix GlynnPacked GlynnBoundary
open GlynnSplitWords (compact wide)
open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def unpack (w : Nat) : Row 77 :=
  ((BitVec.ofNat 77 w, BitVec.ofNat 77 (w >>> 77)),
   (BitVec.ofNat 77 (w >>> 154), BitVec.ofNat 77 (w >>> 231)))

private def input (b : Bool) := if b then RankData.linearRows else RankData.constantRows

def packed (b : Bool) (s : Fin 211) := unpack (compact (input b) s.val)
def raw (b : Bool) (s : Fin 211) (k : Fin 77) := read (packed b s) k

def result (d : Fin 5) (b : Bool) (j : Fin 77) :=
  unpack (compact (RankData.image d b) j.val)
def entry (d : Fin 5) (b : Bool) (j k : Fin 77) := read (result d b j) k

private theorem wide_input : ∀ b (s : Fin 211),
    wide (input b) s.val = GlynnFast.encode (packed b s) := by
  intro b
  cases b <;> check_rows
private theorem wide_output : ∀ d b (j : Fin 77),
    wide (RankData.image d b) j.val = GlynnFast.encode (result d b j) := by
  intro d b
  fin_cases d <;> cases b <;> check_rows

private theorem checked : ∀ d b (j : Fin 77),
    GlynnFast.checkRow 211 (RankData.co d j.val) (wide (input b)) 1
      (wide (RankData.image d b) j.val) := by
  intro d b
  fin_cases d <;> cases b <;> check_rows

def weight (d : Fin 5) (j : Fin 77) (s : Fin 211) :=
  GlynnFast.coeff (GlynnFast.entry (RankData.co d j.val) s.val)

theorem product_eq (d : Fin 5) (b : Bool) (j k : Fin 77) :
    ∑ s, weight d j s * raw b s k = entry d b j k := by
  simpa only [weight, raw, entry, show GlynnFast.coeff 1 = 1 by decide, one_mul] using
    GlynnFast.checked_product (by decide) (RankData.co d j.val) (wide (input b))
      (packed b) (wide_input b) 1 (result d b j) (wide_output d b j ▸ checked d b j) k

def pole : F9 := ⟨1,1⟩
def root : F9 := ⟨2,1⟩
def scalar : Fin 6 → F9 := ![root*pole, -pole, -root, 1, 0, 0]

def coefficientRow (j : Fin 77) : Fin 6 → Row 77 :=
  ![result 0 false j, add (result 1 false j) (result 0 true j),
    add (result 2 false j) (result 1 true j), add (result 3 false j) (result 2 true j),
    add (result 4 false j) (result 3 true j), result 4 true j]

theorem coefficients : ∀ (d : Fin 6) (j : Fin 77),
    coefficientRow j d = scale (scalar d) (packedUnit j) := by
  intro d
  fin_cases d <;> check_rows

theorem unit_read : ∀ j k : Fin 77, read (packedUnit j) k = if j = k then 1 else 0 := by
  decide +kernel

end TruthMines.FanSubfieldObstruction.NrcSecant.RankCertificate
