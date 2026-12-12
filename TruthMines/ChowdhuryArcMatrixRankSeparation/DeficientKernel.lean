module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.Minors9
public import TruthMines.ChowdhuryArcMatrixRankSeparation.Orbits9

/-! # A left kernel vector with ten zero coordinates -/

@[expose] public section

open Matrix Finset TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

/-- Encode a label set in an eight-bit mask. -/
def maskOf (C : Finset (Fin 8)) : Fin 256 := Fin.ofNat 256 (∑ i ∈ C, 2 ^ i.val)

set_option maxRecDepth 20000 in
theorem maskOf_labelSet : ∀ R : Fin 256, maskOf (labelSet R.val) = R := by decide +kernel

private def dualWeight (C : Row 8 4) : K9 :=
  decodeK9 (orbitDigit
    0x1000000000003068000000001000404000003064000101000000000030006074000080230086000000000031006802000015060003000000000000002000100500005032005104000000402300170600006001000200000000007071003001000006060005000000003200000100000007000000000000000
    (maskOf C.val).val)

private def firstTail (i : Fin 5) : K9 := decodeK9 (((orbitRep 1)[i.val]!).1.val)
private def secondTail (i : Fin 5) : K9 := decodeK9 (((orbitRep 1)[i.val]!).2.val)

private def checkedEntry (C : Row 8 4) (u : Fin 8) (S : Fin 256) : K9 :=
  let R := maskOf C.val
  if (S.val &&& R.val = S.val) ∧ ¬ R.val.testBit u.val then
    MinorExpr.eval firstTail secondTail (MinorExpr.formula R u)
  else 0

private theorem checkedEntry_eq (C : Row 8 4) (d : Col 8 4 1) (u : Fin 8) (S : Fin 256)
    (hu : d.val.1 = {u}) (hS : d.val.2 = labelSet S.val) :
    (chowdhury (orbitFrame (orbitRep 1)) 1) C d = checkedEntry C u S := by
  obtain ⟨R, hR⟩ := mask_covers C.val
  have hc : (labelSet R.val).card = 4 := hR ▸ C.property
  have he : (⟨_,hc⟩ : Row 8 4) = C := Subtype.ext hR
  rw [← he]
  simp only [checkedEntry, chowdhury, hu, hS, Finset.disjoint_singleton_right,
    mask_subset, mem_label, maskOf_labelSet, prod_singleton]
  split_ifs with h
  · rw [MinorExpr.eval_formula _ _ _ _ hc h.2, labelAt_eq R hc]
    rfl
  · rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem dual_checked :
    ∀ (u : Fin 8) (S : Fin 256), (labelSet S.val).card = 3 → u ∉ labelSet S.val →
      ∑ C : Row 8 4, dualWeight C * checkedEntry C u S = 0 := by decide +kernel

/-- The deficient representative has a nonzero left null vector vanishing at exactly ten rows. -/
theorem deficient_frame_kernel : ∃ w : Row 8 4 → K9, (∃ i, w i ≠ 0) ∧
    w ᵥ* chowdhury (orbitFrame (orbitRep 1)) 1 = 0 ∧
    (Finset.univ.filter (fun i => w i = 0)).card = 10 := by
  refine ⟨dualWeight, ⟨⟨labelSet 15, by decide⟩, by decide +kernel⟩, ?_, by decide +kernel⟩
  funext d
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp d.property.1
  obtain ⟨S, hS⟩ := mask_covers d.val.2
  have hs : (labelSet S.val).card = 3 := by rw [hS]; omega
  have hdis : u ∉ labelSet S.val := by
    have h := d.property.2.2
    rw [hu, ← hS, Finset.disjoint_singleton_left] at h
    exact h
  change ∑ C, dualWeight C * chowdhury _ 1 C d = 0
  simpa only [checkedEntry_eq _ d u S hu hS.symm] using dual_checked u S hs hdis

end TruthMines.ChowdhuryArcMatrixRankSeparation
