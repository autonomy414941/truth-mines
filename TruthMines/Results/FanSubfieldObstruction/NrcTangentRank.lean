module

public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Checks
public import TruthMines.Results.FanSubfieldObstruction.GlynnPackedPencil
public import TruthMines.Results.FanSubfieldObstruction.NrcTangentChart
public import TruthMines.Results.FanSubfieldObstruction.NrcTangentRankCertificate

/-!
# One free coordinate determines the mixed kernel on the rational-tangent line

The first 210 rows of the certified tangent pencil are the mixed residual
equations in the unsigned boundary basis, and its last row reads `row 177`.
Because the polynomial left inverse is unimodular over `GF(9)[T]`, any solution
of the mixed pencil vanishing at `row 177` vanishes identically at every
parameter in every field extension.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix GlynnPacked GlynnBoundary GlynnSplitInputs
  TruthMines.ArcMatrixKernelRigidity
open TangentRankCertificate (raw)

private def m77 : Nat := (1 <<< 77) - 1

private def unpackNat (w : Nat) : NatRow :=
  (w, w >>> 77, w >>> 154, w >>> 231)

private def basisRowNat (d : Nat) : NatRow :=
  (GlynnPackedBasisData.rowOne d, GlynnPackedBasisData.rowTwo d, 0, 0)

private def checkRawRow (b : Bool) (s : Nat) : Bool :=
  let p := GlynnMinorData.pivot s % 10
  let lhs := unpackNat (GlynnSplitWords.compact
    (if b then TangentRankData.linearRows else TangentRankData.constantRows) s)
  let rhs := productWRange m77
    (fun j => TangentData.slopes (20 * (GlynnIncidenceData.extensions (6 * s + j) % 252) + 2 * p + b.toNat) % 9)
    (fun j => basisRowNat (GlynnIncidenceData.extensions (6 * s + j) % 252)) 0 6
  eqRowW m77 lhs rhs

private theorem check_raw_false : allRange 0 210 (checkRawRow false) = true := rfl
private theorem check_raw_true : allRange 0 210 (checkRawRow true) = true := rfl

private theorem raw_packed : ∀ b (s : Fin 210),
    TangentRankCertificate.packed b s.castSucc =
      product (fun j : Fin 6 => tangentSlope (extn s j) (pivotLabel s) b)
        (fun j => packedBasis (extn s j)) := by
  intro b s
  have hchk : checkRawRow b s.val = true := by
    cases b
    · simpa only [Nat.zero_add] using allRange_sound check_raw_false s.val s.isLt
    · simpa only [Nat.zero_add] using allRange_sound check_raw_true s.val s.isLt
  have heq := ofNatRow_eq_of_eqRowW _ _ hchk
  have hprod : ofNatRow 77 (productWRange m77
      (fun j => TangentData.slopes (20 * (GlynnIncidenceData.extensions (6 * s.val + j) % 252) +
        2 * (GlynnMinorData.pivot s.val % 10) + b.toNat) % 9)
      (fun j => basisRowNat (GlynnIncidenceData.extensions (6 * s.val + j) % 252)) 0 6) =
      product (fun j : Fin 6 => tangentSlope (extn s j) (pivotLabel s) b)
        (fun j => packedBasis (extn s j)) := by
    refine ofNatRow_productWRange (by omega) _ _ (fun j => ?_) _ _ (fun _ => rfl)
    simp only [tangentSlope, extn, pivotLabel, fin9ToF9_eq_f9OfNat]
    rfl
  exact heq.trans hprod

private theorem raw_eq (b : Bool) (s : Fin 210) (k : Fin 77) :
    raw b s.castSucc k = ∑ j : Fin 6, tangentSlope (extn s j) (pivotLabel s) b *
      basisEntry (extn s j) k := by
  simp only [raw, raw_packed, read_product, read_basis]

private theorem last_row : ∀ b k,
    raw b (Fin.last 210) k = if b then 0 else basisEntry 177 k := by
  intro b k
  rw [raw, ← read_basis]
  cases b
  · have heq : eqRowW m77
        (unpackNat (GlynnSplitWords.compact TangentRankData.constantRows 210))
        (basisRowNat 177) = true := rfl
    exact congrArg (fun r => read r k) (ofNatRow_eq_of_eqRowW _ _ heq)
  · have heq : eqRowW m77
        (unpackNat (GlynnSplitWords.compact TangentRankData.linearRows 210))
        (0, 0, 0, 0) = true := rfl
    have h0 : read (ofNatRow 77 (0, 0, 0, 0)) k = 0 := by
      unfold GlynnPacked.read trit ofNatRow
      simp only [BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    exact (congrArg (fun r => read r k) (ofNatRow_eq_of_eqRowW _ _ heq)).trans h0

variable {K : Type*} [Field K]

/-- Over every extension of `GF(9)` and at every parameter `t`, the mixed pencil
on the rational-tangent model line has at most one degree of freedom, detected by `row 177`. -/
theorem tangent_mixed_zero_of_row (φ : F9 →+* K) (t : K)
    {x : Finset (Fin 11) → K}
    (hx : InHeightPencil (tangentLift φ t) 0 pivot x)
    (h0 : x (row 177).val = 0) (d : Fin 252) : x (row d).val = 0 := by
  classical
  obtain ⟨c, hc⟩ := glynn_incidence_span basis extract combine reconstruct φ x
    (fun S => (hx S.val S.property.1 S.property.2).1)
  have coord (i : Fin 252) : x (row i).val = ∑ k, φ (basisEntry i k) * c k := by
    simpa [glynnColumns, basis, (row i).property] using
      hc (row i).val (row i).property.1 (row i).property.2
  have eq (s : Fin 211) :
      (∑ k, (φ (raw false s k) + t * φ (raw true s k)) * c k) = 0 := by
    cases s using Fin.lastCases with
    | last =>
      simp only [last_row, Bool.false_eq_true, ↓reduceIte, map_zero, mul_zero, add_zero]
      exact (coord 177).symm.trans h0
    | cast s =>
      have hm := (hx (face s).val (face s).property.1 (face s).property.2).2
      change (∑ i ∈ glynnExtensions (face s), x (insert i (face s).val) *
        (detRow (tangentLift φ t) (pivot (face s).val) (insert i (face s).val) /
         detRow (tangentLift φ t) 0 (insert i (face s).val))) = 0 at hm
      rw [NrcSecant.extension_sum s (fun C => x C *
        (detRow (tangentLift φ t) (pivot (face s).val) C /
          detRow (tangentLift φ t) 0 C))] at hm
      simp only [pivot_face, tangent_slope_eq, coord] at hm
      rw [← hm]
      simp only [raw_eq, map_sum, map_mul, mul_sum, ← sum_add_distrib, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have hz := TangentRankCertificate.injective φ t c eq
  simp [coord, hz]

end TruthMines.FanSubfieldObstruction.NrcSecant
