/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.FrameOverlap

/-!
# Exact two-stage input partition of compact frame correlations

The input decoding and parity/plane partition can be certified once
per orientation before multiplying matched integer coefficients.
No periodic support or truncation of the overlap shifts is assumed.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

/-- Partition a compact face list by the specified contiguous class bits. -/
def packedInputs (depth : ℕ) : ℕ → List PackedFaceTerm → List (List PackedFaceTerm)
  | 0,s => [s]
  | n+1,s =>
    let b := fun p : PackedFaceTerm => Nat.testBit p.bucket (depth+n)
    packedInputs depth n (s.filter fun p=> !(b p)) ++ packedInputs depth n (s.filter b)

theorem packedInputs_length (depth n : ℕ) (s : List PackedFaceTerm) :
    (packedInputs depth n s).length=2^n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [packedInputs,List.length_append,ih,pow_succ];omega

theorem packedInputs_append (depth n : ℕ) (s t : List PackedFaceTerm) :
    packedInputs depth n (s++t) =
      List.zipWith List.append (packedInputs depth n s) (packedInputs depth n t) := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [packedInputs,List.filter_append,ih]
    rw [List.zipWith_append (by rw [packedInputs_length,packedInputs_length])]

theorem packedSlices_eq_zipInputs (depth n : ℕ) (s t : List PackedFaceTerm) :
    packedSlices depth n s t = List.zipWith
      (fun a b=>normalizePacked (packedGroupedOverlap depth a b))
      (packedInputs depth n s) (packedInputs depth n t) := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [packedSlices,packedInputs,ih]
    rw [List.zipWith_append (by rw [packedInputs_length,packedInputs_length])]

theorem packedGroupedOverlap_eq_zipInputs (n : ℕ) (s t : List PackedFaceTerm) :
    packedGroupedOverlap n s t = (List.zipWith
      (fun a b=>normalizePacked (packedRawOverlap a b))
      (packedInputs 0 n s) (packedInputs 0 n t)).flatten := by
  induction n generalizing s t with
  | zero => simp [packedGroupedOverlap,packedInputs]
  | succ n ih =>
    simp only [packedGroupedOverlap,packedInputs,zero_add,ih]
    rw [List.zipWith_append (by rw [packedInputs_length,packedInputs_length]),List.flatten_append]

/-- Eight outer groups, each containing thirty-two fine class buckets. -/
def packedInputGroups (s : List PackedFaceTerm) : List (List (List PackedFaceTerm)) :=
  (packedInputs 5 3 s).map (packedInputs 0 5)

theorem packedInputGroups_append (s t : List PackedFaceTerm) :
    packedInputGroups (s++t) = List.zipWith (List.zipWith List.append)
      (packedInputGroups s) (packedInputGroups t) := by
  simp only [packedInputGroups,packedInputs_append,List.map_zipWith,List.zipWith_map]
  congr 1
  funext a b
  exact packedInputs_append 0 5 a b

def packedClassOverlap (s t : List PackedFaceTerm) : Terms PackedSite :=
  normalizePacked (packedRawOverlap s t)

def packedGroupOverlap (s t : List (List PackedFaceTerm)) : Terms PackedSite :=
  normalizePacked (List.zipWith packedClassOverlap s t).flatten

theorem packedOverlapSlices_eq_groups (t : Terms FaceZ4) (p q : Fin 6) :
    packedOverlapSlices t p q =
      List.zipWith packedGroupOverlap
        (packedInputGroups ((orientTerms p t).map packFace))
        (packedInputGroups ((orientTerms q t).map packFace)) := by
  simp only [packedOverlapSlices,packedSlices_eq_zipInputs,packedInputGroups,List.zipWith_map,
    packedGroupOverlap,packedGroupedOverlap_eq_zipInputs]
  rfl

/-- A compact signed input code: four base-five coordinates in [-1,3],
the physical class index, and an unrestricted integer numerator. -/
def decodePackedFace (v : ℤ) : PackedFaceTerm :=
  let k := (v%625).toNat
  ⟨((k/125%5:ℕ)-(1:ℤ),(k/25%5:ℕ)-(1:ℤ),
    (k/5%5:ℕ)-(1:ℤ),(k%5:ℕ)-(1:ℤ)),((v/625)%256).toNat,v/160000⟩

def decodePackedInput (t : List ℤ) : List PackedFaceTerm := t.map decodePackedFace

def decodePackedGroup (t : List (List ℤ)) : List (List PackedFaceTerm) :=
  t.map decodePackedInput

def decodePackedGroups (t : List (List (List ℤ))) : List (List (List PackedFaceTerm)) :=
  t.map decodePackedGroup

theorem decodePackedInput_append (s t : List ℤ) :
    decodePackedInput (s++t) = decodePackedInput s++decodePackedInput t := by
  simp [decodePackedInput]

theorem decodePackedGroup_zipAppend (s t : List (List ℤ)) :
    decodePackedGroup (s.zipWith List.append t) =
      (decodePackedGroup s).zipWith List.append (decodePackedGroup t) := by
  simp only [decodePackedGroup,List.map_zipWith,List.zipWith_map]
  congr 1
  funext a b
  exact decodePackedInput_append a b

theorem decodePackedGroups_zipAppend (s t : List (List (List ℤ))) :
    decodePackedGroups (s.zipWith (List.zipWith List.append) t) =
      (decodePackedGroups s).zipWith (List.zipWith List.append) (decodePackedGroups t) := by
  simp only [decodePackedGroups,List.map_zipWith,List.zipWith_map,decodePackedGroup_zipAppend]

def packedFrameInputs (p : Fin 6) (t : FaceData) : List (List (List PackedFaceTerm)) :=
  packedInputGroups ((orientTerms p (faceTerms t)).map packFace)

theorem packedFrameInputs_append (p : Fin 6) (s t : FaceData) :
    packedFrameInputs p (s++t) = List.zipWith (List.zipWith List.append)
      (packedFrameInputs p s) (packedFrameInputs p t) := by
  simp only [packedFrameInputs,faceTerms,orientTerms,List.map_append,packedInputGroups_append]

theorem packedOverlapSlices_eq_frameInputs (t : FaceData) (p q : Fin 6) :
    packedOverlapSlices (faceTerms t) p q =
      List.zipWith packedGroupOverlap (packedFrameInputs p t) (packedFrameInputs q t) :=
  packedOverlapSlices_eq_groups (faceTerms t) p q

theorem decodePackedGroup_append (s t : List (List ℤ)) :
    decodePackedGroup (s++t) = decodePackedGroup s++decodePackedGroup t := by
  simp [decodePackedGroup]

theorem packedGroupZip_append (s s' t t' : List (List ℤ)) (h : s.length=t.length) :
    List.zipWith packedClassOverlap (decodePackedGroup (s++s')) (decodePackedGroup (t++t')) =
      List.zipWith packedClassOverlap (decodePackedGroup s) (decodePackedGroup t) ++
        List.zipWith packedClassOverlap (decodePackedGroup s') (decodePackedGroup t') := by
  rw [decodePackedGroup_append,decodePackedGroup_append,List.zipWith_append]
  simpa [decodePackedGroup] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
