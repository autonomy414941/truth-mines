module

public import TruthMines.Results.BorsukLowDimension.SimplePolytopeCertData

/-!
# Mathlib-free interval-box data structures for angular-span certificates

Pure integer/Boolean definitions (`site`, `scTripled`, `wallPair`, `rawWall`,
`rawTangent`, `AngularCut`, `AngularBox`, `AngularBox.valid`, `boxesCover`) for
continuous angular-span certificates on `H₃(1/3)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ThreeContactAngularSpan

open SimplePolytopeCert

def site (m : Fin 4) : HalfspaceZ :=
  match m.val with
  | 0 => ⟨0, 0, 0, 0, 4⟩
  | 1 => ⟨2, 0, 0, 0, 12⟩
  | 2 => ⟨-1, 1, 0, 0, 12⟩
  | _ => ⟨-1, -1, 0, 0, 12⟩

structure TripledScoreRow where
  ca : Int
  cb : Int
  cc3 : Int
  cs3 : Int
  ec3 : Int
  es3 : Int
  k10 : Int

def scTripled (j : Fin 5) (s : Int) : TripledScoreRow :=
  match j.val with
  | 0 => ⟨-2, 4, 3, 0, 0, 3 * s, 0⟩
  | 1 => ⟨-2, -4, 3, 0, 0, 3 * s, 0⟩
  | 2 => ⟨1, 0, -6, -4 * s, 12, -6 * s, 0⟩
  | 3 => ⟨1, 0, -6, 4 * s, -12, -6 * s, 0⟩
  | _ => ⟨2, 0, 6, 0, 0, 6 * s, -3⟩

def wallPair (cid : Fin 5) (idx : Fin 8) : Int × Fin 5 :=
  if cid = 0 then
    match idx.val with
    | 0 => (1, 1) | 1 => (1, 2) | 2 => (1, 3) | 3 => (1, 4)
    | 4 => (-1, 1) | 5 => (-1, 2) | 6 => (-1, 3) | _ => (-1, 4)
  else if cid = 2 then
    match idx.val with
    | 0 => (1, 0) | 1 => (1, 1) | 2 => (1, 3) | 3 => (1, 4)
    | 4 => (-1, 0) | 5 => (-1, 1) | 6 => (-1, 3) | _ => (-1, 4)
  else
    match idx.val with
    | 0 => (1, 0) | 1 => (1, 1) | 2 => (1, 2) | 3 => (1, 3)
    | 4 => (-1, 0) | 5 => (-1, 1) | 6 => (-1, 2) | _ => (-1, 3)

def rawWall (cid : Fin 5) (cLo cHi sLo sHi : Int) (idx : Fin 8) : HalfspaceZ :=
  let p := wallPair cid idx
  let c0 := scTripled cid p.1
  let cj := scTripled p.2 p.1
  let ia0 : Int := 12000 * (cj.ca - c0.ca)
  let ia1 : Int := 12000 * (cj.cb - c0.cb)
  let dcc3 : Int := cj.cc3 - c0.cc3
  let dcs3 : Int := cj.cs3 - c0.cs3
  let dec3 : Int := cj.ec3 - c0.ec3
  let des3 : Int := cj.es3 - c0.es3
  let ia2 : Int := dcc3 * (cLo + cHi) + dcs3 * (sLo + sHi)
  let ia3 : Int := dec3 * (cLo + cHi) + des3 * (sLo + sHi)
  let adcc : Int := (dcc3.natAbs : Int)
  let adcs : Int := (dcs3.natAbs : Int)
  let adec : Int := (dec3.natAbs : Int)
  let ades : Int := (des3.natAbs : Int)
  let numE : Int := (adec * (cHi - cLo) + ades * (sHi - sLo)) * 5774
  let ceilE : Int := (numE + 4999) / 5000
  let idVal : Int :=
    1200 * (c0.k10 - cj.k10) + 2 * (adcc * (cHi - cLo) + adcs * (sHi - sLo)) + ceilE
  ⟨ia0, ia1, ia2, ia3, idVal⟩

def rawTangent (m : Fin 4) (u v w t : Int) : HalfspaceZ :=
  let p := site m
  ⟨32 * u, 96 * v, 32 * w, 96 * t,
    256 * p.d + u * (u + 32 * p.a0) + 3 * v * (v + 32 * p.a1) +
      w * (w + 32 * p.a2) + 3 * t * (t + 32 * p.a3)⟩

def relaxHalfspace (h : HalfspaceZ) (mult bump : Nat) : HalfspaceZ :=
  ⟨h.a0 * (mult : Int), h.a1 * (mult : Int), h.a2 * (mult : Int), h.a3 * (mult : Int),
    h.d * (mult : Int) + (bump : Int)⟩

inductive AngularCut where
  | wall (idx : Fin 8) (mult : Nat) (bump : Nat)
  | tangent (m : Fin 4) (u v w t : Int) (mult : Nat) (bump : Nat)

def angularFacet (cid : Fin 5) (cLo cHi sLo sHi : Int) : AngularCut → HalfspaceZ
  | .wall idx mult bump => relaxHalfspace (rawWall cid cLo cHi sLo sHi idx) mult bump
  | .tangent m u v w t mult bump => relaxHalfspace (rawTangent m u v w t) mult bump

structure AngularBox where
  cLo : Int
  cHi : Int
  sLo : Int
  sHi : Int
  cuts : BTree AngularCut
  certs : BTree VertexCertZ

def metricFull : MetricBoundZ := ⟨1, 3, 1, 3, 12, 998, 1000⟩

def AngularBox.polyCert (cid : Fin 5) (b : AngularBox) : PolyCertZ :=
  ⟨b.cuts.map (angularFacet cid b.cLo b.cHi b.sLo b.sHi), b.certs, metricFull⟩

def AngularBox.valid (cid : Fin 5) (b : AngularBox) : Bool :=
  decide (0 ≤ b.cLo) &&
  decide (b.cLo ≤ b.cHi) &&
  decide (0 ≤ b.sLo) &&
  decide (b.sLo ≤ b.sHi) &&
  decide (b.sLo ^ 2 ≤ 3 * (2000 ^ 2 - b.cHi ^ 2)) &&
  decide (3 * (2000 ^ 2 - b.cLo ^ 2) ≤ b.sHi ^ 2) &&
  (b.polyCert cid).check

def boxesCover (cid : Fin 5) : Int → Int → List AngularBox → Bool
  | _, _, [] => false
  | cur, top, [b] => decide (b.cLo ≤ cur) && decide (top ≤ b.cHi) && b.valid cid
  | cur, top, b :: b' :: bs =>
      decide (b.cLo ≤ cur) && b.valid cid && boxesCover cid b.cHi top (b' :: bs)

theorem boxesCover_step_of_valid {cid : Fin 5} {cur top : Int} {b b' : AngularBox}
    {bs : List AngularBox}
    (hlo : b.cLo ≤ cur) (hv : b.valid cid = true)
    (hrest : boxesCover cid b.cHi top (b' :: bs) = true) :
    boxesCover cid cur top (b :: b' :: bs) = true := by
  simp only [boxesCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hlo, hv⟩, hrest⟩

theorem boxesCover_last_of_valid {cid : Fin 5} {cur top : Int} {b : AngularBox}
    (hlo : b.cLo ≤ cur) (hhi : top ≤ b.cHi) (hv : b.valid cid = true) :
    boxesCover cid cur top [b] = true := by
  simp only [boxesCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hlo, hhi⟩, hv⟩

end TruthMines.BorsukLowDimension.ThreeContactAngularSpan
