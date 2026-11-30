private abbrev Word := BitVec 64

-- Bit k is the value at the input whose six-bit encoding is k.
private def inputs : List Word :=
  [0xAAAAAAAAAAAAAAAA#64, 0xCCCCCCCCCCCCCCCC#64, 0xF0F0F0F0F0F0F0F0#64,
   0xFF00FF00FF00FF00#64, 0xFFFF0000FFFF0000#64, 0xFFFFFFFF00000000#64]

private def term (i j : Nat) : Word :=
  inputs[i - 1]! &&& inputs[j - 1]!

private def outputs : List Word :=
  [term 1 2 ^^^ term 1 3 ^^^ term 1 4,
   term 1 3 ^^^ term 1 4 ^^^ term 3 4,
   term 1 2 ^^^ term 1 3 ^^^ term 2 3 ^^^ term 2 4 ^^^ term 3 4,
   term 1 3 ^^^ term 2 3 ^^^ term 1 4 ^^^ term 3 4 ^^^ term 1 5 ^^^ term 3 5 ^^^
     term 4 5 ^^^ term 2 6 ^^^ term 4 6,
   term 1 3 ^^^ term 2 3 ^^^ term 1 4 ^^^ term 1 5 ^^^ term 2 5 ^^^ term 4 5 ^^^ term 4 6]

private def xorSelection : Nat → List Word → Word
  | _, [] => 0
  | mask, value :: rest =>
    let remaining := xorSelection (mask / 2) rest
    if mask % 2 == 0 then remaining else value ^^^ remaining

private def gateWithLinearCorrection (gate : Nat × Nat) : Word :=
  let (left, right) := gate
  ((xorSelection left inputs) &&& (xorSelection right inputs)) ^^^
    xorSelection (left &&& right) inputs

private def xorSpan : List Word → List Word
  | [] => [0]
  | value :: rest =>
    let suffix := xorSpan rest
    suffix ++ suffix.map (value ^^^ ·)

private def checksCircuit (normal : Nat) (gates : List (Nat × Nat)) : Bool :=
  let span := xorSpan (gates.map gateWithLinearCorrection)
  decide (gates.length ≤ 6) && (List.range 32).all fun mask =>
    let common := mask &&& normal
    let odd := (List.range 5).foldl (fun parity bit => parity != common.testBit bit) false
    odd || span.contains (xorSelection mask outputs)

-- Rows are ordered by the nonzero normal, starting at 1.
private def certificates : List (List (Nat × Nat)) := [
  [(5, 9), (6, 11), (1, 2), (16, 36), (26, 41), (24, 47)],
  [(1, 14), (6, 11), (1, 2), (16, 36), (26, 41), (24, 47)],
  [(6, 11), (1, 2), (4, 8), (18, 34), (24, 47), (16, 36)],
  [(1, 14), (5, 9), (1, 2), (20, 34), (30, 47), (22, 36)],
  [(5, 9), (1, 2), (7, 10), (18, 34), (24, 47), (26, 41)],
  [(1, 14), (1, 4), (2, 12), (18, 35), (26, 40), (24, 46)],
  [(1, 2), (4, 8), (7, 10), (20, 34), (30, 47), (22, 36)],
  [(1, 14), (5, 9), (6, 11), (3, 16), (8, 51)],
  [(5, 9), (6, 11), (1, 2), (18, 34), (24, 47), (16, 36)],
  [(1, 14), (6, 11), (1, 2), (18, 34), (24, 47), (16, 36)],
  [(6, 11), (1, 8), (3, 12), (19, 35), (27, 40), (17, 37)],
  [(1, 14), (5, 9), (1, 2), (23, 41), (29, 36), (21, 47)],
  [(5, 9), (1, 2), (7, 10), (18, 34), (16, 36), (26, 41)],
  [(1, 14), (1, 4), (2, 12), (18, 35), (16, 37), (26, 40)],
  [(1, 2), (4, 8), (7, 10), (23, 41), (29, 36), (21, 47)],
  [(1, 14), (5, 9), (6, 11), (7, 16), (10, 51)],
  [(5, 9), (6, 11), (1, 2), (18, 34), (16, 36), (26, 41)],
  [(1, 14), (6, 11), (1, 2), (18, 34), (16, 36), (26, 41)],
  [(6, 11), (1, 12), (18, 34), (24, 47), (16, 36), (26, 41)],
  [(1, 14), (5, 9), (1, 2), (17, 41), (27, 36), (19, 47)],
  [(5, 9), (1, 2), (7, 10), (18, 34), (24, 47), (16, 36)],
  [(1, 14), (1, 4), (2, 12), (18, 35), (16, 37), (24, 46)],
  [(1, 2), (4, 8), (7, 10), (17, 41), (27, 36), (19, 47)],
  [(1, 14), (5, 9), (6, 11), (2, 33), (6, 16)],
  [(5, 9), (6, 11), (1, 2), (18, 34), (24, 47), (26, 41)],
  [(1, 14), (6, 11), (1, 2), (18, 34), (24, 47), (26, 41)],
  [(6, 11), (1, 4), (2, 12), (18, 35), (16, 37), (26, 40)],
  [(1, 14), (5, 9), (1, 2), (18, 34), (24, 47), (16, 36)],
  [(5, 9), (1, 2), (7, 10), (16, 36), (26, 41), (24, 47)],
  [(1, 14), (1, 4), (2, 12), (16, 37), (26, 40), (24, 46)],
  [(1, 2), (4, 8), (7, 10), (18, 34), (24, 47), (16, 36)]
]

theorem projectionCertificateIsValid :
    certificates.length = 31 ∧
      ((List.range 31).zip certificates).all
        (fun (index, gates) => checksCircuit (index + 1) gates) = true := by
  decide

#print axioms projectionCertificateIsValid
