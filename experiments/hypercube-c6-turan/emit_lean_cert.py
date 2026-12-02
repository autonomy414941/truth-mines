"""
Deterministic Lean 4 emitter for the Clean-Q4 Hypercube C_6 edge Turan certificate
(pi_e(C_6) <= 179/500 = 0.358, exact global max 36014547/100663296).

Reads `certificate_data.json`, verifies it via `verify_certificate.py`, and emits (all with zero Mathlib imports):
  - TruthMines/HypercubeC6Turan/Core.lean            (imports ONLY TruthMines.KroneckerSDP.Core)
  - TruthMines/HypercubeC6Turan/CertData.lean        (imports ONLY Core)
  - TruthMines/HypercubeC6Turan/CertU2Check.lean     (imports ONLY CertData)
  - TruthMines/HypercubeC6Turan/CertTablesCheck.lean (imports ONLY CertData)
  - 24 balanced pure-kernel `decide +kernel` shards  (each imports ONLY CertData)
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from verify_certificate import build_geometry, perm_mask, require, verify_certificate_dict

sys.set_int_max_str_digits(500000)

# Descriptive, serial-number-free shard specification for the 12 surviving canonical clean Q_3 roots:
# Each entry: (lo_mask, root_camel_name, [(shard_suffix, frac_lo, frac_hi), ...])
ROOT_SPECS: List[Tuple[int, str, List[Tuple[str, int, int]]]] = [
    (1641, "DoubleClaw", [("Low", 0, 6), ("Mid", 6, 12), ("High", 12, 18)]),
    (361, "PathSix", [
        ("Sparse", 0, 8), ("Light", 8, 16), ("LowMid", 16, 24),
        ("HighMid", 24, 31), ("Dense", 31, 38), ("Top", 38, 45),
    ]),
    (358, "ClawPath", [("Low", 0, 20), ("Mid", 20, 40), ("High", 40, 60)]),
    (294, "TwinPaths", [("Low", 0, 18), ("Mid", 18, 36), ("High", 36, 55)]),
    (278, "PathFive", [("Low", 0, 24), ("Mid", 24, 48), ("High", 48, 72)]),
    (281, "ClawEdge", [("Low", 0, 35), ("High", 35, 69)]),
    (280, "CherryEdge", [("Low", 0, 39), ("High", 39, 78)]),
    (286, "PathFiveEdge", [("", 0, 54)]),
    (426, "SplitPaths", [("", 0, 28)]),
    (874, "DoublePathThree", [("", 0, 21)]),
    (273, "Claw", [("", 0, 48)]),
    (316, "SkewPaths", [("", 0, 39)]),
]

MINOR_ROOT_MASKS = {426, 874, 273, 316}


def pack_row_compact(row: Sequence[int], bias: int, c_base: int) -> int:
    val = 0
    mult = 1
    for entry in row:
        digit = entry + bias
        require(0 <= digit < c_base, f"Biased digit {digit} out of [0, {c_base})")
        val += digit * mult
        mult *= c_base
    return val


def emit_nat_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def emit_int_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(f"({x} : Int)" if x < 0 else str(x) for x in xs) + "]"


def emit_core(out_dir: Path, cert: dict, geom: dict) -> None:
    S = int(cert["scale_S"])
    S2 = S * S
    denom = int(cert["denom"])
    target_num = int(cert["target_num"])
    D2_int = int(cert["D2_int"])
    D1_int = int(cert["D1_int"])
    DIM = int(cert["dim_q2"])
    BIAS = 544
    C_BASE = 1088
    R_BASE = 1 << 23  # 8388608 > 7 * 1088^2 = 8286208
    SHIFT_DIV = R_BASE ** (DIM - 1)
    VEC_BASE = R_BASE ** DIM  # 2^161
    SUM_BASE = 1 << 13  # 8192 > 7 * 1087 = 7609
    FACE_BASE = 1 << 54
    UB_BASE = 1 << 24

    # Inline unrolled 24-face dot product accumulation using pairings24
    pairings24 = geom["pairings24"]
    f_names = ["fl0", "fl1", "fl2", "fl3", "fl4", "fl5", "flLo", "flHi"]
    face_lines = []
    for idx_f, (fa, lfa, fb, lfb) in enumerate(pairings24):
        def ext9(var: str, slot: int) -> str:
            if slot == 0:
                return f"(Nat.mod {var} 512)"
            return f"(Nat.mod (Nat.div {var} {1 << (9 * slot)}) 512)"
        ga = ext9(f_names[fa], lfa)
        gb = ext9(f_names[fb], lfb)
        face_lines.append(
            f"  let (p{idx_f}, n{idx_f}) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl {ga} {gb}"
        )
    pos_expr = " + ".join(f"p{i}" for i in range(24))
    neg_expr = " + ".join(f"n{i}" for i in range(24))

    q2_faces_q3_str = "[" + ", ".join(emit_nat_list(f) for f in geom["q3_faces"]) + "]"
    q3_c6_edge_lists = []
    for cm in geom["c6_3"]:
        q3_c6_edge_lists.append([e for e in range(12) if (cm >> e) & 1])
    q3_c6_str = "[" + ", ".join(emit_nat_list(es) for es in q3_c6_edge_lists) + "]"
    q3_face_ext_str = "[" + ", ".join(
        f"({emit_nat_list(eq2)}, {emit_nat_list(eext)})" for (eq2, eext) in geom["q3_face_ext_map"]
    ) + "]"
    q3_q1_str = "[" + ", ".join(
        f"({eb}, {emit_nat_list(eA)}, {emit_nat_list(eB)})" for (eb, eA, eB) in geom["q3_q1_pairs"]
    ) + "]"
    q4_facet_str = "[" + ", ".join(emit_nat_list(fe) for fe in geom["facet_e4"]) + "]"
    pairings24_str = "[" + ", ".join(f"({a}, {la}, {b}, {lb})" for (a, la, b, lb) in pairings24) + "]"
    lo_to_side_str = "[" + ", ".join(
        "[" + ", ".join(f"({ei}, {k})" for (ei, k) in lst) + "]" for lst in geom["lo_to_side"]
    ) + "]"
    hi_to_side_str = "[" + ", ".join(
        "[" + ", ".join(f"({ei}, {k})" for (ei, k) in lst) + "]" for lst in geom["hi_to_side"]
    ) + "]"
    pil_to_side_str = "[" + ", ".join(
        "[" + ", ".join(f"({vi}, {k})" for (vi, k) in lst) + "]" for lst in geom["pil_to_side"]
    ) + "]"
    q2_type_str = emit_nat_list(geom["q2_type_of"])
    q2_iso_str = emit_nat_list(geom["q2_iso_of"])
    q2_aut_e_str = "[" + ", ".join(emit_nat_list(ep) for ep in geom["auts2_e"]) + "]"
    ext_perms_str = "[" + ", ".join(emit_nat_list(ep) for ep in geom["ext_perms"]) + "]"
    q2_in_q3_str = emit_nat_list(geom["q2_in_q3"])
    ext_in_q3_str = emit_nat_list(geom["ext_in_q3"])
    q3_edges_str = "[" + ", ".join(f"({u}, {v})" for (u, v) in geom["es3"]) + "]"

    # Global ext index lookup: for t in 0..3, list of 256 Nat (0 if invalid or Type 2, else gidx in 1..258)
    type_off = [1, 1 + 122, 0, 1 + 122 + 80]
    ext_to_gidx_tables = []
    for t in range(4):
        tbl = []
        for em in range(256):
            idx = geom["ext_to_idx"][t][em]
            if idx < 0 or t == 2:
                tbl.append(0)
            else:
                tbl.append(type_off[t] + idx)
        ext_to_gidx_tables.append(tbl)
    ext_to_gidx_str = "[" + ", ".join(emit_nat_list(tbl) for tbl in ext_to_gidx_tables) + "]"

    # Local ext index lookup for u2: for t in 0..3, list of 256 Nat (255 if invalid, else idx)
    ext_to_local_tables = []
    for t in range(4):
        tbl = [geom["ext_to_idx"][t][em] if geom["ext_to_idx"][t][em] >= 0 else 255 for em in range(256)]
        ext_to_local_tables.append(tbl)
    ext_to_local_str = "[" + ", ".join(emit_nat_list(tbl) for tbl in ext_to_local_tables) + "]"

    q1_to_idx_str = "[" + ", ".join(
        emit_nat_list([x if x >= 0 else 255 for x in geom["q1_to_idx"][b]]) for b in range(2)
    ) + "]"

    code = f"""import TruthMines.KroneckerSDP.Core

/-!
# Zero-Import Pure-Kernel Core for the Clean-`Q₄` Hypercube `C₆` Turán Bound (`≤ 179/500`)

This module imports only `TruthMines.KroneckerSDP.Core` so all downstream `decide +kernel` shards
load minimal Lean 4 core and execute via pure GMP `Nat` arithmetic (`Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.pow`).

It defines:
* Certificate parameters (`SCALE_S = 1024`, `DENOM = 100663296`, `TARGET_NUM = 36037459 < 179/500 * DENOM`)
  and `c6Spec : TruthMines.KroneckerSDP.PackingSpec`.
* Exact bitwise-free hypercube `Q₂`, `Q₃`, and `Q₄` face/edge incidence tables.
* Clean-`Q₃` predicate, `Q₂ → Q₃` global row indexing, `Q₁ → Q₂` scoring, and `Q₃` upper-bound evaluators.
* Pure-GMP packed-`Nat` table accessors and the unrolled 24-face `KroneckerSDP` leaf checker.
* Table-consistency, symmetry, and branch-and-bound coverage checkers verified in `CertTablesCheck.lean`.
-/

set_option autoImplicit false

namespace TruthMines.HypercubeC6Turan

/-! ## Certificate and Kronecker Packing Constants -/

def SCALE_S : Nat := {S}
def SCALE_S2 : Nat := {S2}
def DENOM : Nat := {denom}
def TARGET_NUM : Nat := {target_num}
def D2_INT : Nat := {D2_int}
def D1_INT : Nat := {D1_int}

def Q2_DIM : Nat := {DIM}
def Q2_BIAS : Nat := {BIAS}
def Q2_CBASE : Nat := {C_BASE}
def Q2_RBASE : Nat := {R_BASE}
def Q2_SHIFTDIV : Nat := {SHIFT_DIV}
def Q2_DIM_BIAS2 : Nat := {DIM * BIAS * BIAS}

def VEC_BASE : Nat := {VEC_BASE}
def SUM_BASE : Nat := {SUM_BASE}
def FACE_BASE : Nat := {FACE_BASE}
def UB_BASE : Nat := {UB_BASE}

def CLEAN_Q3_COUNT : Nat := 768
def GLOBAL_ROW_COUNT : Nat := 259

/-- `KroneckerSDP` packing specification for the 7-column clean `Q₂ → Q₃` integer Gram factors. -/
def c6Spec : TruthMines.KroneckerSDP.PackingSpec :=
  ⟨Q2_DIM, Q2_BIAS, Q2_CBASE, Q2_RBASE, Q2_SHIFTDIV⟩

/-! ## Bitwise-Free Mask Primitives -/

/-- Extract bit `i` of a `Nat` mask using pure GMP `Nat.div`/`Nat.mod`/`Nat.pow`. -/
def bit (m i : Nat) : Nat :=
  Nat.mod (Nat.div m (Nat.pow 2 i)) 2

/-- Sum bits of `m` over a list of edge indices. -/
def popcountList (m : Nat) : List Nat → Nat
  | [] => 0
  | e :: rest => Nat.add (bit m e) (popcountList m rest)

/-- Popcount of the low `len` bits of `m`. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => Nat.add (Nat.mod m 2) (popcountN n (Nat.div m 2))

/-- Extract a submask from `m` along an ordered list of edge indices. -/
def extractMaskGo (m : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | pow2, e :: rest =>
    Nat.add (Nat.mul (bit m e) pow2) (extractMaskGo m (Nat.mul pow2 2) rest)

def extractMask (m : Nat) (es : List Nat) : Nat :=
  extractMaskGo m 1 es

/-- Permute bit positions of a mask according to an edge permutation list `ep` (`i ↦ ep[i]`). -/
def permMaskGo (m : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, ni :: rest =>
    Nat.add (Nat.mul (bit m idx) (Nat.pow 2 ni)) (permMaskGo m (Nat.add idx 1) rest)

def permMask (m : Nat) (ep : List Nat) : Nat :=
  permMaskGo m 0 ep

/-- Check whether every edge in `es` is present in `m`. -/
def hasAllEdges (m : Nat) : List Nat → Bool
  | [] => true
  | e :: rest => if Nat.beq (bit m e) 1 then hasAllEdges m rest else false

/-- Combine a 4-bit `Q₂` mask and an 8-bit extension mask into a 12-bit `Q₃` mask. -/
def scatterBitsGo (src : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, dst :: rest =>
    Nat.add (Nat.mul (bit src idx) (Nat.pow 2 dst)) (scatterBitsGo src (Nat.add idx 1) rest)

/-! ## Canonical Hypercube `Q₂`, `Q₃`, `Q₄` Geometry Tables -/

def q3Edges : List (Nat × Nat) := {q3_edges_str}
def q2InQ3 : List Nat := {q2_in_q3_str}
def extInQ3 : List Nat := {ext_in_q3_str}
def q2FacesQ3 : List (List Nat) := {q2_faces_q3_str}
def q3C6EdgeLists : List (List Nat) := {q3_c6_str}
def q3FaceExtEdges : List (List Nat × List Nat) := {q3_face_ext_str}
def q3Q1Pairs : List (Nat × List Nat × List Nat) := {q3_q1_str}
def q4FacetEdges : List (List Nat) := {q4_facet_str}
def pairings24 : List (Nat × Nat × Nat × Nat) := {pairings24_str}
def loToSide : List (List (Nat × Nat)) := {lo_to_side_str}
def hiToSide : List (List (Nat × Nat)) := {hi_to_side_str}
def pilToSide : List (List (Nat × Nat)) := {pil_to_side_str}

def q2TypeOfList : List Nat := {q2_type_str}
def q2IsoOfList : List Nat := {q2_iso_str}
def q2AutEdgePerms : List (List Nat) := {q2_aut_e_str}
def q2ExtPerms : List (List Nat) := {ext_perms_str}
def extToGidxTables : List (List Nat) := {ext_to_gidx_str}
def extToLocalTables : List (List Nat) := {ext_to_local_str}
def q1ToIdxTables : List (List Nat) := {q1_to_idx_str}

def combineQ2Ext (m2 em : Nat) : Nat :=
  Nat.add (scatterBitsGo m2 0 q2InQ3) (scatterBitsGo em 0 extInQ3)

def allFacesAtMostTwo (m : Nat) : List (List Nat) → Bool
  | [] => true
  | f :: rest => if Nat.ble (popcountList m f) 2 then allFacesAtMostTwo m rest else false

def noC6InList (m : Nat) : List (List Nat) → Bool
  | [] => true
  | c :: rest => if hasAllEdges m c then false else noC6InList m rest

/-- True iff the 12-bit `Q₃` subgraph mask `m` has all 6 `Q₂`-faces of size `≤ 2` and no `C₆`. -/
def isCleanQ3 (m : Nat) : Bool :=
  if allFacesAtMostTwo m q2FacesQ3 then noC6InList m q3C6EdgeLists else false

def q2TypeOf (m2 : Nat) : Nat := q2TypeOfList.getD m2 5
def q2IsoOf (m2 : Nat) : Nat := q2IsoOfList.getD m2 0
def extPerm (g em : Nat) : Nat := permMask em (q2ExtPerms.getD g [])
def q2Perm (g m2 : Nat) : Nat := permMask m2 (q2AutEdgePerms.getD g [])

/-- Global `F₂` row index `∈ [0, 258]` for `(m2, em)`; returns `0` (the zero row) for dirty or
Type-2 extensions. -/
def f2GlobalIdx (m2 em : Nat) : Nat :=
  let t := q2TypeOf m2
  if Nat.ble 4 t then 0
  else
    let g := q2IsoOf m2
    let em' := extPerm g em
    (extToGidxTables.getD t []).getD em' 0

/-- Local clean extension index for `(m2, em)` used to index `u₂`; returns `255` when dirty. -/
def f2LocalIdx (m2 em : Nat) : Nat :=
  let t := q2TypeOf m2
  if Nat.ble 4 t then 255
  else
    let g := q2IsoOf m2
    let em' := extPerm g em
    (extToLocalTables.getD t []).getD em' 255

/-- Side-facet contribution from a `Q₃` mask `m` (or 8-bit pillar mask) along a list of `(src, dst)` pairs. -/
def sideContrib (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (src, dst) :: rest =>
    Nat.add (Nat.mul (bit m src) (Nat.pow 2 dst)) (sideContrib m rest)

/-- Signed integer dot product of two equal-length integer lists. -/
def listDotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDotInt xs ys

/-- Clean `Q₁ → Q₂` Gram matrix entry `M₁[b](extA, extB)`; `0` when either extension is dirty. -/
def m1Entry (f1Empty f1Edge : List (List Int)) (b extA extB : Nat) : Int :=
  let tbl := q1ToIdxTables.getD b []
  let ia := tbl.getD extA 255
  let ib := tbl.getD extB 255
  if Nat.ble 255 ia then 0
  else if Nat.ble 255 ib then 0
  else
    let rows := if Nat.beq b 0 then f1Empty else f1Edge
    listDotInt (rows.getD ia []) (rows.getD ib [])

/-- Sum of `M₁` over the 12 `Q₁`-pairs of a `Q₃` mask `m`. -/
def q1ScoreQ3Go (f1Empty f1Edge : List (List Int)) (m : Nat) :
    List (Nat × List Nat × List Nat) → Int
  | [] => 0
  | (eb, eA, eB) :: rest =>
    m1Entry f1Empty f1Edge (bit m eb) (extractMask m eA) (extractMask m eB) +
      q1ScoreQ3Go f1Empty f1Edge m rest

def q1ScoreQ3 (f1Empty f1Edge : List (List Int)) (m : Nat) : Int :=
  q1ScoreQ3Go f1Empty f1Edge m q3Q1Pairs

/-- Exact integer `Q₃` base score `S² * |E(m)| + q1ScoreQ3(m)`. -/
def q3BaseInt (f1Empty f1Edge : List (List Int)) (m : Nat) : Int :=
  Int.ofNat (Nat.mul SCALE_S2 (popcountN 12 m)) + q1ScoreQ3 f1Empty f1Edge m

/-- Sum of `u₂` over the 6 `Q₂`-faces of a clean `Q₃` mask `m`. -/
def q3U2SumGo (u2Tbl : List (List Int)) (m : Nat) : List (List Nat × List Nat) → Int
  | [] => 0
  | (eQ2, eExt) :: rest =>
    let m2 := extractMask m eQ2
    let em := extractMask m eExt
    let t := q2TypeOf m2
    let loc := f2LocalIdx m2 em
    (u2Tbl.getD t []).getD loc 0 + q3U2SumGo u2Tbl m rest

def q3UbInt (f1Empty f1Edge : List (List Int)) (u2Tbl : List (List Int)) (m : Nat) : Int :=
  q3BaseInt f1Empty f1Edge m + 4 * q3U2SumGo u2Tbl m q3FaceExtEdges

/-- Pack the 6 face global indices of `Q₃` mask `m` into a 54-bit `Nat`. -/
def q3FacesPackedGo (m : Nat) : Nat → List (List Nat × List Nat) → Nat
  | _, [] => 0
  | mult, (eQ2, eExt) :: rest =>
    let g := f2GlobalIdx (extractMask m eQ2) (extractMask m eExt)
    Nat.add (Nat.mul g mult) (q3FacesPackedGo m (Nat.mul mult 512) rest)

def q3FacesPacked (m : Nat) : Nat :=
  q3FacesPackedGo m 1 q3FaceExtEdges

/-! ## Pure-GMP Packed-`Nat` Accessors and Unrolled Clean-`Q₄` Checker -/

def getQ3Idx (q3IdxTbl m : Nat) : Nat :=
  Nat.mod (Nat.div q3IdxTbl (Nat.pow 1024 m)) 1024

def getQ3Ub (q3UbTbl c : Nat) : Nat :=
  Nat.mod (Nat.div q3UbTbl (Nat.pow UB_BASE c)) UB_BASE

def getQ3Base (q3BaseTbl c : Nat) : Nat :=
  Nat.mod (Nat.div q3BaseTbl (Nat.pow UB_BASE c)) UB_BASE

def getQ3Faces (q3FacesTbl c : Nat) : Nat :=
  Nat.mod (Nat.div q3FacesTbl (Nat.pow FACE_BASE c)) FACE_BASE

/-- Fast pure-GMP `KroneckerSDP` signed-parts inner product with zero-row short-circuit (`ga = 0` or `gb = 0`). -/
def kdotPartsFast (polyAscTbl polyDescTbl sumBiasedTbl ga gb : Nat) : Nat × Nat :=
  if Nat.beq ga 0 then (0, 0)
  else if Nat.beq gb 0 then (0, 0)
  else
    let pa := Nat.mod (Nat.div polyAscTbl (Nat.pow VEC_BASE ga)) VEC_BASE
    let pd := Nat.mod (Nat.div polyDescTbl (Nat.pow VEC_BASE gb)) VEC_BASE
    let sa := Nat.mod (Nat.div sumBiasedTbl (Nat.pow SUM_BASE ga)) SUM_BASE
    let sb := Nat.mod (Nat.div sumBiasedTbl (Nat.pow SUM_BASE gb)) SUM_BASE
    TruthMines.KroneckerSDP.kdotSignedParts c6Spec ⟨pa, 0, sa⟩ ⟨0, pd, sb⟩

/-- Exact unrolled 24-face Kronecker check for a tight clean `Q₄` leaf. -/
def checkTightLeaf (polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
    c0 c1 c2 c3 c4 c5 cLo cHi : Nat) : Bool :=
  let baseSum :=
    Nat.add (getQ3Base q3BaseTbl c0) (Nat.add (getQ3Base q3BaseTbl c1)
      (Nat.add (getQ3Base q3BaseTbl c2) (Nat.add (getQ3Base q3BaseTbl c3)
        (Nat.add (getQ3Base q3BaseTbl c4) (Nat.add (getQ3Base q3BaseTbl c5)
          (Nat.add (getQ3Base q3BaseTbl cLo) (getQ3Base q3BaseTbl cHi)))))))
  let fl0 := getQ3Faces q3FacesTbl c0
  let fl1 := getQ3Faces q3FacesTbl c1
  let fl2 := getQ3Faces q3FacesTbl c2
  let fl3 := getQ3Faces q3FacesTbl c3
  let fl4 := getQ3Faces q3FacesTbl c4
  let fl5 := getQ3Faces q3FacesTbl c5
  let flLo := getQ3Faces q3FacesTbl cLo
  let flHi := getQ3Faces q3FacesTbl cHi
{chr(10).join(face_lines)}
  let posSum := {pos_expr}
  let negSum := {neg_expr}
  Nat.ble (Nat.add baseSum (Nat.mul 4 posSum)) (Nat.add TARGET_NUM (Nat.mul 4 negSum))

/-- Precomputed side-facet contributions of a candidate top `Q₃` facet `hi`. -/
structure HiEntry where
  cHi : Nat
  ubHi : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat

/-- Precomputed side-facet contributions of a canonical pillar mask `p` paired with root `lo`. -/
structure PEntry where
  pMask : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

/-- Check one `(pe, he)` pair for root `(cLo, ubLo)`: prune if any side facet is dirty, exceeds
`ubLo`, or total `ub ≤ TARGET_NUM`; otherwise verify via `checkTightLeaf`. -/
def checkOnePair (polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
    cLo ubLo : Nat) (pe : PEntry) (he : HiEntry) : Bool :=
  let c0 := getQ3Idx q3IdxTbl (Nat.add pe.b0 he.h0)
  if Nat.ble CLEAN_Q3_COUNT c0 then true else
  let u0 := getQ3Ub q3UbTbl c0
  if Nat.blt ubLo u0 then true else
  let c1 := getQ3Idx q3IdxTbl (Nat.add pe.b1 he.h1)
  if Nat.ble CLEAN_Q3_COUNT c1 then true else
  let u1 := getQ3Ub q3UbTbl c1
  if Nat.blt ubLo u1 then true else
  let c2 := getQ3Idx q3IdxTbl (Nat.add pe.b2 he.h2)
  if Nat.ble CLEAN_Q3_COUNT c2 then true else
  let u2 := getQ3Ub q3UbTbl c2
  if Nat.blt ubLo u2 then true else
  let c3 := getQ3Idx q3IdxTbl (Nat.add pe.b3 he.h3)
  if Nat.ble CLEAN_Q3_COUNT c3 then true else
  let u3 := getQ3Ub q3UbTbl c3
  if Nat.blt ubLo u3 then true else
  let c4 := getQ3Idx q3IdxTbl (Nat.add pe.b4 he.h4)
  if Nat.ble CLEAN_Q3_COUNT c4 then true else
  let u4 := getQ3Ub q3UbTbl c4
  if Nat.blt ubLo u4 then true else
  let c5 := getQ3Idx q3IdxTbl (Nat.add pe.b5 he.h5)
  if Nat.ble CLEAN_Q3_COUNT c5 then true else
  let u5 := getQ3Ub q3UbTbl c5
  if Nat.blt ubLo u5 then true else
  let totUb := Nat.add ubLo (Nat.add he.ubHi
    (Nat.add u0 (Nat.add u1 (Nat.add u2 (Nat.add u3 (Nat.add u4 u5))))))
  if Nat.ble totUb TARGET_NUM then true
  else checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
    c0 c1 c2 c3 c4 c5 cLo he.cHi

def checkAllHi (polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
    cLo ubLo : Nat) (pe : PEntry) : List HiEntry → Bool
  | [] => true
  | h :: hs =>
    if checkOnePair polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo pe h
    then checkAllHi polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo pe hs
    else false

def checkAllP (polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
    cLo ubLo : Nat) (his : List HiEntry) : List PEntry → Bool
  | [] => true
  | p :: ps =>
    if checkAllHi polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo p his
    then checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo his ps
    else false

/-! ## Table-Consistency, `KroneckerSDP` `u₂`, Invariance, and Coverage Checkers -/

/-- Row record for `TruthMines.KroneckerSDP.checkUpperRange` verification of `M₂ ≤ u₂(a) + u₂(b)`. -/
structure U2CheckRow where
  idx : Nat
  gidx : Nat
  u2Val : Int
  packed : TruthMines.KroneckerSDP.PackedVec

/-- Check `M₂(a, b) ≤ u₂(a) + u₂(b)` (and `M₂(a, a) ≤ D2_INT` on the diagonal) via `KroneckerSDP`. -/
def checkU2Pair (r1 r2 : U2CheckRow) : Bool :=
  let dot := TruthMines.KroneckerSDP.kdotSigned c6Spec r1.packed r2.packed
  let okU2 := decide (dot ≤ r1.u2Val + r2.u2Val)
  let okDiag := if Nat.beq r1.idx r2.idx then decide (dot ≤ Int.ofNat D2_INT) else true
  okU2 && okDiag

/-- Build `U2CheckRow` list from compact rows and `u₂` values for a `Q₂` type. -/
def mkU2RowsGo (compactRows : List Nat) (u2Vals : List Int) (gOff idx : Nat) : Nat → List U2CheckRow
  | 0 => []
  | rem + 1 =>
    let g := Nat.add gOff idx
    let c := compactRows.getD g 0
    let u := u2Vals.getD idx 0
    ⟨idx, g, u, TruthMines.KroneckerSDP.unpackRow c6Spec c Q2_DIM⟩ ::
      mkU2RowsGo compactRows u2Vals gOff (Nat.add idx 1) rem

/-- Verify `q3IdxTbl` matches `isCleanQ3` and `cleanQ3Masks` for all `m ∈ [lo, hi)`. -/
def checkQ3IdxRange (q3IdxTbl : Nat) (cleanQ3Masks : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, m =>
    let idx := getQ3Idx q3IdxTbl m
    let cl := isCleanQ3 m
    let ok :=
      if cl then
        Nat.blt idx CLEAN_Q3_COUNT && Nat.beq (cleanQ3Masks.getD idx 9999) m
      else
        Nat.ble CLEAN_Q3_COUNT idx
    if ok then checkQ3IdxRange q3IdxTbl cleanQ3Masks rem (Nat.add m 1) else false

/-- Verify `q3BaseTbl`, `q3UbTbl`, and `q3FacesTbl` against exact definitions for all 768 clean `Q₃`s. -/
def checkQ3TablesGo (f1Empty f1Edge : List (List Int)) (u2Tbl : List (List Int))
    (q3BaseTbl q3UbTbl q3FacesTbl : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | c, m :: rest =>
    let bInt := q3BaseInt f1Empty f1Edge m
    let uInt := q3UbInt f1Empty f1Edge u2Tbl m
    let okBase := decide (Int.ofNat (getQ3Base q3BaseTbl c) = bInt)
    let okUb := decide (Int.ofNat (getQ3Ub q3UbTbl c) = uInt)
    let okFaces := Nat.beq (getQ3Faces q3FacesTbl c) (q3FacesPacked m)
    if okBase && okUb && okFaces then
      checkQ3TablesGo f1Empty f1Edge u2Tbl q3BaseTbl q3UbTbl q3FacesTbl (Nat.add c 1) rest
    else false

/-- Verify packed `polyAscTbl`, `polyDescTbl`, `sumBiasedTbl` match `unpackRow c6Spec`. -/
def checkPackedVecTblGo (polyAscTbl polyDescTbl sumBiasedTbl : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | g, compact :: rest =>
    let pv := TruthMines.KroneckerSDP.unpackRow c6Spec compact Q2_DIM
    let pa := Nat.mod (Nat.div polyAscTbl (Nat.pow VEC_BASE g)) VEC_BASE
    let pd := Nat.mod (Nat.div polyDescTbl (Nat.pow VEC_BASE g)) VEC_BASE
    let sb := Nat.mod (Nat.div sumBiasedTbl (Nat.pow SUM_BASE g)) SUM_BASE
    if Nat.beq pa pv.polyAsc && Nat.beq pd pv.polyDesc && Nat.beq sb pv.sumBiased then
      checkPackedVecTblGo polyAscTbl polyDescTbl sumBiasedTbl (Nat.add g 1) rest
    else false

/-- Verify that every entry `0..6` of `compactRow` at index `0` decodes to `0`. -/
def checkZeroCompactRow (compactRows : List Nat) : Bool :=
  let c0 := compactRows.getD 0 0
  (List.finRange Q2_DIM).all fun k =>
    decide (TruthMines.KroneckerSDP.unpackEntry c6Spec c0 Q2_DIM k = 0)

/-- Signed column permutation check for one `(t, g, colPerm, colSign)` stabilizer certificate. -/
def checkStabColCert (compactRows : List Nat) (t g : Nat) (colPerm : List Nat) (colSign : List Int)
    (cleanExtsT : List Nat) : Bool :=
  let permOk := (List.range Q2_DIM).all fun k => colPerm.contains k
  let signOk := colSign.length == Q2_DIM && colSign.all fun s => decide (s = 1 ∨ s = -1)
  if !(permOk && signOk && colPerm.length == Q2_DIM) then false
  else
    let gTbl := extToGidxTables.getD t []
    cleanExtsT.all fun em =>
      let g1 := gTbl.getD em 0
      let g2 := gTbl.getD (extPerm g em) 0
      let c1 := compactRows.getD g1 0
      let c2 := compactRows.getD g2 0
      (List.finRange Q2_DIM).all fun k =>
        let pk := colPerm.getD k.1 0
        if h : pk < Q2_DIM then
          let s := colSign.getD k.1 0
          decide (TruthMines.KroneckerSDP.unpackEntry c6Spec c2 Q2_DIM k =
            s * TruthMines.KroneckerSDP.unpackEntry c6Spec c1 Q2_DIM ⟨pk, h⟩)
        else false

/-- Verify `F₁` `ℤ₂`-invariance (swap bits 0 and 1 of 3-bit extension) and diagonal bound `≤ D1_INT`. -/
def swapExt3 (m : Nat) : Nat :=
  Nat.add (Nat.mul (bit m 0) 2) (Nat.add (bit m 1) (Nat.mul (bit m 2) 4))

def checkF1InvAndDiag (f1Empty f1Edge : List (List Int)) : Bool :=
  let okDiag := (List.range 2).all fun b =>
    (List.range 8).all fun a =>
      decide (m1Entry f1Empty f1Edge b a a ≤ Int.ofNat D1_INT)
  let okInv := (List.range 2).all fun b =>
    (List.range 8).all fun a =>
      (List.range 8).all fun c =>
        decide (m1Entry f1Empty f1Edge b (swapExt3 a) (swapExt3 c) = m1Entry f1Empty f1Edge b a c)
  okDiag && okInv

/-- Verify every non-surviving canonical clean `Q₃` satisfies `8 * ub ≤ TARGET_NUM`. -/
def checkPrunedRoots (q3IdxTbl q3UbTbl : Nat) (canonQ3Masks survivingMasks : List Nat) : Bool :=
  canonQ3Masks.all fun m =>
    if survivingMasks.contains m then true
    else Nat.ble (Nat.mul 8 (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl m))) TARGET_NUM

/-- Check whether `(lo, p)` has no dirty side `Q₂`-face (all 12 edges satisfy `lo[e] + p[u] + p[v] ≤ 2`). -/
def isCleanLoP (lo p : Nat) : Bool :=
  let rec go (idx : Nat) : List (Nat × Nat) → Bool
    | [] => true
    | (u, v) :: rest =>
      if Nat.ble (Nat.add (bit lo idx) (Nat.add (bit p u) (bit p v))) 2 then
        go (Nat.add idx 1) rest
      else false
  go 0 q3Edges

end TruthMines.HypercubeC6Turan
"""
    (out_dir / "Core.lean").write_text(code, encoding="utf-8")


def emit_data_and_shards(out_dir: Path, cert: dict, geom: dict) -> List[str]:
    S = int(cert["scale_S"])
    target_num = int(cert["target_num"])
    DIM = int(cert["dim_q2"])
    BIAS = 544
    C_BASE = 1088
    R_BASE = 1 << 23
    VEC_BASE = R_BASE ** DIM
    SUM_BASE = 1 << 13

    F2 = cert["F2"]
    F1 = cert["F1"]
    u2 = cert["u2"]

    # Build global F2 rows (0 = all-zero row, 1..122 = type 0, 123..202 = type 1, 203..258 = type 3)
    type_off = [1, 1 + 122, 0, 1 + 122 + 80]
    n_global = 1 + 122 + 80 + 56
    F_global: List[List[int]] = [[0] * DIM for _ in range(n_global)]
    for t in (0, 1, 3):
        r = len(F2[t][0])
        for i, row in enumerate(F2[t]):
            F_global[type_off[t] + i] = list(row) + [0] * (DIM - r)

    compact_rows = [pack_row_compact(row, BIAS, C_BASE) for row in F_global]
    poly_asc_tbl = 0
    poly_desc_tbl = 0
    sum_biased_tbl = 0
    for g, row in enumerate(F_global):
        biased = [x + BIAS for x in row]
        pa = sum(biased[k] * (R_BASE ** k) for k in range(DIM))
        pd = sum(biased[k] * (R_BASE ** (DIM - 1 - k)) for k in range(DIM))
        sb = sum(biased)
        poly_asc_tbl += pa * (VEC_BASE ** g)
        poly_desc_tbl += pd * (VEC_BASE ** g)
        sum_biased_tbl += sb * (SUM_BASE ** g)

    # Compute exact Q3 tables
    clean_q3 = geom["clean_q3"]
    q3_to_idx = geom["q3_to_idx"]
    M1_int = [
        [[sum(a * b for a, b in zip(F1[t][i], F1[t][j])) for j in range(len(F1[t]))] for i in range(len(F1[t]))]
        for t in range(2)
    ]
    base_q3: List[int] = []
    ub_q3: List[int] = []
    faces_q3: List[int] = []
    for m in clean_q3:
        v_e = (S * S) * m.bit_count()
        v_q1 = 0
        for eb, eA, eB in geom["q3_q1_pairs"]:
            b_e = (m >> eb) & 1
            mA = geom["q1_to_idx"][b_e][sum(((m >> e) & 1) << k for k, e in enumerate(eA))]
            mB = geom["q1_to_idx"][b_e][sum(((m >> e) & 1) << k for k, e in enumerate(eB))]
            v_q1 += M1_int[b_e][mA][mB]
        base_v = v_e + v_q1
        u2_sum = 0
        f_pack = 0
        for fi, (e_q2, e_ext) in enumerate(geom["q3_face_ext_map"]):
            m2 = sum(((m >> e) & 1) << k for k, e in enumerate(e_q2))
            em = sum(((m >> e) & 1) << k for k, e in enumerate(e_ext))
            t = geom["q2_type_of"][m2]
            g = geom["q2_iso_of"][m2]
            loc = geom["ext_to_idx"][t][geom["ext_perm_tab"][g][em]]
            u2_sum += u2[t][loc]
            g_row = 0 if t == 2 else type_off[t] + loc
            f_pack |= g_row << (9 * fi)
        ub_v = base_v + 4 * u2_sum
        require(0 <= base_v < (1 << 24) and 0 <= ub_v < (1 << 24), "Q3 score out of 24-bit range")
        base_q3.append(base_v)
        ub_q3.append(ub_v)
        faces_q3.append(f_pack)

    q3_idx_tbl = sum((q3_to_idx.get(m, 1023)) << (10 * m) for m in range(4096))
    q3_ub_tbl = sum(ub_q3[c] << (24 * c) for c in range(768))
    q3_base_tbl = sum(base_q3[c] << (24 * c) for c in range(768))
    q3_faces_tbl = sum(faces_q3[c] << (54 * c) for c in range(768))

    # Build per-root pList and hiList, verifying slice counts match!
    root_data_defs: List[str] = []
    shard_modules: List[Tuple[str, str, List[Tuple[str, int, int, str, str]]]] = []
    minor_shard_items: List[Tuple[str, int, int, str, str]] = []

    for lo, rname, slices in ROOT_SPECS:
        c_lo = q3_to_idx[lo]
        ub_lo = ub_q3[c_lo]
        require(8 * ub_lo > target_num, f"Root {lo} ({rname}) should be surviving")
        stabs_v = [geom["auts3_v"][k] for k, ep in enumerate(geom["auts3_e"]) if perm_mask(lo, ep) == lo]
        canon_ps = sorted({min(sum(((p >> v) & 1) << vp[v] for v in range(8)) for vp in stabs_v) for p in range(256)})
        valid_ps = [
            p for p in canon_ps
            if all(((lo >> idx) & 1) + ((p >> u) & 1) + ((p >> v) & 1) <= 2 for idx, (u, v) in enumerate(geom["es3"]))
        ]
        require(slices[-1][2] == len(valid_ps), f"Slice end mismatch for {rname}: {slices[-1][2]} != {len(valid_ps)}")
        cand_his = [c for c in range(768) if ub_q3[c] <= ub_lo and 7 * ub_lo + ub_q3[c] > target_num]

        p_entries = []
        for p in valid_ps:
            bs = [
                sum(((lo >> ei) & 1) << k for (ei, k) in geom["lo_to_side"][s])
                + sum(((p >> vi) & 1) << k for (vi, k) in geom["pil_to_side"][s])
                for s in range(6)
            ]
            p_entries.append((p, bs[0], bs[1], bs[2], bs[3], bs[4], bs[5]))

        hi_entries = []
        for c_hi in cand_his:
            hi = clean_q3[c_hi]
            hs = [sum(((hi >> ei) & 1) << k for (ei, k) in geom["hi_to_side"][s]) for s in range(6)]
            hi_entries.append((c_hi, ub_q3[c_hi], hs[0], hs[1], hs[2], hs[3], hs[4], hs[5]))

        hi_name = f"hiList{rname}"
        p_full_name = f"pList{rname}"
        root_data_defs.append(f"def rootMask{rname} : Nat := {lo}")
        root_data_defs.append(f"def rootIdx{rname} : Nat := {c_lo}")
        root_data_defs.append(f"def rootUb{rname} : Nat := {ub_lo}")
        root_data_defs.append(
            f"def {hi_name} : List HiEntry := ["
            + ", ".join(f"⟨{a},{b},{c},{d},{e},{f},{g},{h}⟩" for (a, b, c, d, e, f, g, h) in hi_entries)
            + "]"
        )
        if len(slices) == 1:
            root_data_defs.append(
                f"def {p_full_name} : List PEntry := ["
                + ", ".join(f"⟨{pm},{b0},{b1},{b2},{b3},{b4},{b5}⟩" for (pm, b0, b1, b2, b3, b4, b5) in p_entries)
                + "]"
            )
            if lo in MINOR_ROOT_MASKS:
                minor_shard_items.append((rname, c_lo, ub_lo, hi_name, p_full_name))
            else:
                shard_modules.append((f"Shard{rname}", rname, [(rname, c_lo, ub_lo, hi_name, p_full_name)]))
        else:
            slice_names = []
            for suf, a, b in slices:
                sname = f"pList{rname}{suf}"
                slice_names.append(sname)
                sub = p_entries[a:b]
                root_data_defs.append(
                    f"def {sname} : List PEntry := ["
                    + ", ".join(f"⟨{pm},{b0},{b1},{b2},{b3},{b4},{b5}⟩" for (pm, b0, b1, b2, b3, b4, b5) in sub)
                    + "]"
                )
                shard_modules.append((f"Shard{rname}{suf}", f"{rname}{suf}", [(f"{rname}{suf}", c_lo, ub_lo, hi_name, sname)]))
            root_data_defs.append(f"def {p_full_name} : List PEntry := " + " ++ ".join(slice_names))

    shard_modules.append(("ShardMinorRoots", "MinorRoots", minor_shard_items))

    # Emit CertData.lean
    f1_empty_str = "[" + ", ".join(emit_int_list(r) for r in F1[0]) + "]"
    f1_edge_str = "[" + ", ".join(emit_int_list(r) for r in F1[1]) + "]"
    u2_str = "[" + ", ".join(emit_int_list(u2[t]) for t in range(4)) + "]"
    clean_exts_str = "[" + ", ".join(emit_nat_list(geom["clean_exts"][t]) for t in range(4)) + "]"
    q3_aut_e_str = "[" + ", ".join(emit_nat_list(ep) for ep in geom["auts3_e"]) + "]"
    q3_aut_v_str = "[" + ", ".join(emit_nat_list(vp) for vp in geom["auts3_v"]) + "]"

    stab_certs_items = []
    for t_str, items in cert["stab_col_certs"].items():
        t = int(t_str)
        for it in items:
            stab_certs_items.append(
                f"({t}, {it['g']}, {emit_nat_list(it['col_perm'])}, {emit_int_list(it['col_sign'])})"
            )
    stab_certs_str = "[" + ", ".join(stab_certs_items) + "]"
    surviving_masks_str = emit_nat_list([lo for lo, _, _ in ROOT_SPECS])

    cert_data_code = f"""import TruthMines.HypercubeC6Turan.Core

/-!
# Exact Integer Certificate Data for the Clean-`Q₄` Hypercube `C₆` Turán Bound (`≤ 179/500`)

Stores the exact `S = 1024` clean `Q₂ → Q₃` and `Q₁ → Q₂` integer Gram factors (`ranks = [2, 7, 0, 6]`,
Type-2 identically zero), the LP-optimal 1D additive `u₂` upper bounds, the pure-GMP packed-`Nat`
lookup tables, and the 12 surviving canonical clean `Q₃` root candidate slices.

Imports only `TruthMines.HypercubeC6Turan.Core`.
-/

set_option autoImplicit false

namespace TruthMines.HypercubeC6Turan

def f2CompactRows : List Nat := {emit_nat_list(compact_rows)}
def f1EmptyRows : List (List Int) := {f1_empty_str}
def f1EdgeRows : List (List Int) := {f1_edge_str}
def u2Table : List (List Int) := {u2_str}
def cleanExtsByType : List (List Nat) := {clean_exts_str}
def stabColCerts : List (Nat × Nat × List Nat × List Int) := {stab_certs_str}

def cleanQ3Masks : List Nat := {emit_nat_list(clean_q3)}
def canonQ3Masks : List Nat := {emit_nat_list(geom["canon_q3"])}
def survivingRootMasks : List Nat := {surviving_masks_str}
def q3AutEdgePerms : List (List Nat) := {q3_aut_e_str}
def q3AutVertPerms : List (List Nat) := {q3_aut_v_str}

def polyAscTbl : Nat := {poly_asc_tbl}
def polyDescTbl : Nat := {poly_desc_tbl}
def sumBiasedTbl : Nat := {sum_biased_tbl}
def q3IdxTbl : Nat := {q3_idx_tbl}
def q3UbTbl : Nat := {q3_ub_tbl}
def q3BaseTbl : Nat := {q3_base_tbl}
def q3FacesTbl : Nat := {q3_faces_tbl}

{chr(10).join(root_data_defs)}

end TruthMines.HypercubeC6Turan
"""
    (out_dir / "CertData.lean").write_text(cert_data_code, encoding="utf-8")

    # Emit CertU2Check.lean (dedicated KroneckerSDP.checkUpperRange u2 + D2_INT verification)
    u2_check_code = """import TruthMines.HypercubeC6Turan.CertData

/-!
# Pure-Kernel `KroneckerSDP` Verification of `u₂` and Diagonal Bounds

Verifies `M₂(a, b) ≤ u₂(a) + u₂(b)` and `M₂(a, a) ≤ D2_INT` over all 12,339 upper-triangular
`(i ≤ j)` clean `Q₂ → Q₃` pairs (258 diagonal + 12,081 off-diagonal) of Types 0, 1, and 3 via
`TruthMines.KroneckerSDP.checkUpperRange`, plus nonnegativity of Type-2 `u₂` values.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

namespace TruthMines.HypercubeC6Turan

def u2RowsEmpty : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 0 []) 1 0 122
def u2RowsSingleEdge : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 1 []) 123 0 80
def u2RowsAdjacentPair : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 3 []) 203 0 56

theorem cert_u2Bound_empty :
    TruthMines.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 122 u2RowsEmpty = true := by
  decide +kernel

theorem cert_u2Bound_singleEdge :
    TruthMines.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 80 u2RowsSingleEdge = true := by
  decide +kernel

theorem cert_u2Bound_adjacentPair :
    TruthMines.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 56 u2RowsAdjacentPair = true := by
  decide +kernel

theorem cert_u2Nonneg_parallelPair :
    (u2Table.getD 2 []).all (fun u => decide (0 ≤ u)) = true := by
  decide +kernel

end TruthMines.HypercubeC6Turan
"""
    (out_dir / "CertU2Check.lean").write_text(u2_check_code, encoding="utf-8")

    # Identify the 3 generators of Aut(Q_3) inside q3AutEdgePerms:
    #   genSwap01: swap axes 0 <-> 1, mask = 0
    #   genSwap12: swap axes 1 <-> 2, mask = 0
    #   genFlip0:  id perm, mask = 1 (flip bit 0)
    def aut3_edge_perm_of(perm_axes, flip_mask):
        vp = []
        for v in range(8):
            nv = 0
            for i in range(3):
                if (v >> perm_axes[i]) & 1:
                    nv |= 1 << i
            vp.append(nv ^ flip_mask)
        return tuple(geom["e2i3"][(vp[u], vp[v])] for (u, v) in geom["es3"])

    gen_eps = [
        aut3_edge_perm_of((1, 0, 2), 0),
        aut3_edge_perm_of((0, 2, 1), 0),
        aut3_edge_perm_of((0, 1, 2), 1),
    ]
    gen_eps_str = "[" + ", ".join(emit_nat_list(ep) for ep in gen_eps) + "]"
    canon_set_bits = sum(1 << m for m in geom["canon_q3"])

    # Concrete 6-vertex cycles for each of the 16 masks in q3C6EdgeLists
    adj3 = [[] for _ in range(8)]
    for u, v in geom["es3"]:
        adj3[u].append(v)
        adj3[v].append(u)
    c6_vert_cycles: List[List[int]] = []
    for cm in geom["c6_3"]:
        found = None
        for v0 in range(8):
            def dfs_cyc(path: List[int]) -> None:
                nonlocal found
                if found is not None:
                    return
                cur = path[-1]
                if len(path) == 6:
                    if v0 in adj3[cur]:
                        em = 0
                        for k in range(6):
                            em |= 1 << geom["e2i3"][(path[k], path[(k + 1) % 6])]
                        if em == cm:
                            found = list(path)
                    return
                for nxt in adj3[cur]:
                    if nxt not in path and ((cm >> geom["e2i3"][(cur, nxt)]) & 1):
                        dfs_cyc(path + [nxt])
            dfs_cyc([v0])
            if found is not None:
                break
        require(found is not None, f"Failed to find vertex cycle for C6 mask {cm}")
        c6_vert_cycles.append(found)
    c6_vert_cycles_str = "[" + ", ".join(emit_nat_list(c) for c in c6_vert_cycles) + "]"

    # Emit fast O(N) CertTablesCheck.lean
    root_cov_theorems = []
    for lo, rname, _ in ROOT_SPECS:
        root_cov_theorems.append(
            f"theorem rootPCover_{rname} : checkRootPCoverFast rootMask{rname} pList{rname} = true := by decide +kernel"
        )
        root_cov_theorems.append(
            f"theorem rootHiCover_{rname} : checkRootHiCoverFast rootUb{rname} hiList{rname} = true := by decide +kernel"
        )

    tables_check_code = f"""import TruthMines.HypercubeC6Turan.CertData

/-!
# Pure-Kernel Verification of Certificate Tables, Symmetry Laws, and Coverage

Checks all finite table-consistency, `Stab(t)` signed-column-permutation invariance, `Aut(Q₂)`
group-reduction law, `F₁` `ℤ₂`-invariance, `Aut(Q₃)` generator invariance, pruned-root bounds,
structural hypercube geometry checks, and linear-time canonical/stabilizer coverage theorems
via `decide +kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

namespace TruthMines.HypercubeC6Turan

def q3GenEdgePerms : List (List Nat) := {gen_eps_str}
def canonQ3Bitset : Nat := {canon_set_bits}
def q3C6VertCycles : List (List Nat) := {c6_vert_cycles_str}

/-- Build a pure-`Nat` bitset from a list of indices. -/
def mkBitset : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add (Nat.pow 2 x) (mkBitset xs)

/-- Linear-time sorted check that `hiList` covers every `c < 768` with `ub c ≤ ubLo` and
`7 * ubLo + ub c > TARGET_NUM`, with exact precomputed fields. -/
def checkRootHiCoverGo (ubLo : Nat) : Nat → List Nat → List HiEntry → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | c, hi :: restMasks, his =>
    let u := getQ3Ub q3UbTbl c
    let need := !(Nat.blt ubLo u) && !(Nat.ble (Nat.add (Nat.mul 7 ubLo) u) TARGET_NUM)
    match his with
    | [] => if need then false else checkRootHiCoverGo ubLo (Nat.add c 1) restMasks []
    | he :: restHis =>
      if Nat.beq he.cHi c then
        let okEntry :=
          Nat.beq he.ubHi u &&
          Nat.beq he.h0 (sideContrib hi (hiToSide.getD 0 [])) &&
          Nat.beq he.h1 (sideContrib hi (hiToSide.getD 1 [])) &&
          Nat.beq he.h2 (sideContrib hi (hiToSide.getD 2 [])) &&
          Nat.beq he.h3 (sideContrib hi (hiToSide.getD 3 [])) &&
          Nat.beq he.h4 (sideContrib hi (hiToSide.getD 4 [])) &&
          Nat.beq he.h5 (sideContrib hi (hiToSide.getD 5 []))
        if okEntry then checkRootHiCoverGo ubLo (Nat.add c 1) restMasks restHis else false
      else
        if need then false else checkRootHiCoverGo ubLo (Nat.add c 1) restMasks his

def checkRootHiCoverFast (ubLo : Nat) (hiList : List HiEntry) : Bool :=
  checkRootHiCoverGo ubLo 0 cleanQ3Masks hiList

/-- Fast `O(256)` bitset check that `pList` covers every clean `p ∈ 0..255` up to `Stab(lo)`. -/
def checkRootPCoverFast (lo : Nat) (pList : List PEntry) : Bool :=
  let entriesOk := pList.all fun pe =>
    Nat.beq pe.b0 (Nat.add (sideContrib lo (loToSide.getD 0 [])) (sideContrib pe.pMask (pilToSide.getD 0 []))) &&
    Nat.beq pe.b1 (Nat.add (sideContrib lo (loToSide.getD 1 [])) (sideContrib pe.pMask (pilToSide.getD 1 []))) &&
    Nat.beq pe.b2 (Nat.add (sideContrib lo (loToSide.getD 2 [])) (sideContrib pe.pMask (pilToSide.getD 2 []))) &&
    Nat.beq pe.b3 (Nat.add (sideContrib lo (loToSide.getD 3 [])) (sideContrib pe.pMask (pilToSide.getD 3 []))) &&
    Nat.beq pe.b4 (Nat.add (sideContrib lo (loToSide.getD 4 [])) (sideContrib pe.pMask (pilToSide.getD 4 []))) &&
    Nat.beq pe.b5 (Nat.add (sideContrib lo (loToSide.getD 5 [])) (sideContrib pe.pMask (pilToSide.getD 5 [])))
  let stabsV := (List.zip q3AutEdgePerms q3AutVertPerms).filterMap fun (ep, vp) =>
    if Nat.beq (permMask lo ep) lo then some vp else none
  let pBitset := mkBitset (pList.map PEntry.pMask)
  let coverOk := (List.range 256).all fun p =>
    if !(isCleanLoP lo p) then true
    else stabsV.any fun vp => Nat.beq (bit pBitset (permMask p vp)) 1
  entriesOk && coverOk

/-- Fast check that every `m ∈ cleanQ3Masks` has an `Aut(Q₃)` image in `canonQ3Bitset`. -/
def checkCanonCoverFast : Bool :=
  cleanQ3Masks.all fun m =>
    q3AutEdgePerms.any fun ep => Nat.beq (bit canonQ3Bitset (permMask m ep)) 1

/-- Check `canonQ3Bitset` matches `canonQ3Masks`. -/
def checkBitsetsMatch : Bool :=
  Nat.beq canonQ3Bitset (mkBitset canonQ3Masks)

/-- Fast check that `getQ3Ub` is invariant under the 3 generators of `Aut(Q₃)`. -/
def checkQ3UbGenInv : Bool :=
  cleanQ3Masks.all fun m =>
    let c := getQ3Idx q3IdxTbl m
    let u := getQ3Ub q3UbTbl c
    q3GenEdgePerms.all fun ep =>
      let c' := getQ3Idx q3IdxTbl (permMask m ep)
      Nat.blt c' CLEAN_Q3_COUNT && Nat.beq (getQ3Ub q3UbTbl c') u

/-- Check that `q2AutEdgePerms` and `q2ExtPerms` reduce every `Aut(Q₂)` action on `f2GlobalIdx`
to a certified stabilizer element in `stabColCerts`. -/
def checkQ2AutStabLaw : Bool :=
  (List.range 16).all fun m2 =>
    let t := q2TypeOf m2
    let g1 := q2IsoOf m2
    let ep1 := q2ExtPerms.getD g1 []
    (List.range 8).all fun h =>
      let m2' := q2Perm h m2
      let t' := q2TypeOf m2'
      if !(Nat.beq t' t) then false
      else if Nat.beq t 2 || Nat.ble 4 t then true
      else
        let g2 := q2IsoOf m2'
        let ep2 := q2ExtPerms.getD g2 []
        let eph := q2ExtPerms.getD h []
        stabColCerts.any fun (tc, s, _, _) =>
          if !(Nat.beq tc t) then false
          else
            let eps := q2ExtPerms.getD s []
            (List.range 8).all fun i =>
              Nat.beq (ep2.getD (eph.getD i 0) 0) (eps.getD (ep1.getD i 0) 0)

/-- Fast bitset check that `extPerm s` preserves `cleanExtsByType[t]` for every stabilizer cert. -/
def checkStabPreservesCleanGo (cleanBits : Nat) (s : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | em, g :: rest =>
    let inClean := Nat.beq (bit cleanBits em) 1
    let inClean' := Nat.beq (bit cleanBits (extPerm s em)) 1
    let gOk := if inClean then Nat.blt 0 g else Nat.beq g 0
    if (inClean == inClean') && gOk then checkStabPreservesCleanGo cleanBits s (Nat.add em 1) rest
    else false

def checkStabPreservesClean : Bool :=
  stabColCerts.all fun (t, s, _, _) =>
    let cleanBits := mkBitset (cleanExtsByType.getD t [])
    let gTbl := extToGidxTables.getD t []
    Nat.beq gTbl.length 256 && checkStabPreservesCleanGo cleanBits s 0 gTbl

/-- Verify exact consistency between `extToGidxTables`, `extToLocalTables`, `u2Table`, and
`f2CompactRows` offsets `[1, 123, 0, 203]` with type sizes `[122, 80, 51, 56]`. -/
def checkExtIdxConsistentGo (t gOff cnt : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | g :: gs, l :: ls =>
    let ok :=
      if Nat.beq t 2 then
        Nat.beq g 0 && (Nat.blt l cnt || Nat.beq l 255)
      else if Nat.blt l cnt then
        Nat.beq g (Nat.add gOff l)
      else
        Nat.beq l 255 && Nat.beq g 0
    if ok then checkExtIdxConsistentGo t gOff cnt gs ls else false
  | _, _ => false

def checkExtIdxConsistent : Bool :=
  Nat.beq f2CompactRows.length GLOBAL_ROW_COUNT &&
  Nat.beq (u2Table.getD 0 []).length 122 &&
  Nat.beq (u2Table.getD 1 []).length 80 &&
  Nat.beq (u2Table.getD 2 []).length 51 &&
  Nat.beq (u2Table.getD 3 []).length 56 &&
  checkExtIdxConsistentGo 0 1 122 (extToGidxTables.getD 0 []) (extToLocalTables.getD 0 []) &&
  checkExtIdxConsistentGo 1 123 80 (extToGidxTables.getD 1 []) (extToLocalTables.getD 1 []) &&
  checkExtIdxConsistentGo 2 0 51 (extToGidxTables.getD 2 []) (extToLocalTables.getD 2 []) &&
  checkExtIdxConsistentGo 3 203 56 (extToGidxTables.getD 3 []) (extToLocalTables.getD 3 [])

/-- Verify every face of every clean `Q₃` has a valid `Q₂` type `< 4` and clean local index. -/
def checkCleanQ3FacesValid : Bool :=
  let lens : List Nat := [122, 80, 51, 56]
  cleanQ3Masks.all fun m =>
    q3FaceExtEdges.all fun (eQ2, eExt) =>
      let m2 := extractMask m eQ2
      let em := extractMask m eExt
      let t := q2TypeOf m2
      let loc := f2LocalIdx m2 em
      Nat.blt t 4 && Nat.blt loc (lens.getD t 0)

/-- Verify each entry of `q3C6VertCycles` is a 6-vertex simple cycle in `Q₃` whose edge set
is exactly the corresponding list in `q3C6EdgeLists`. -/
def edgeIdxQ3 (u v : Nat) : Nat :=
  let rec go (idx : Nat) : List (Nat × Nat) → Nat
    | [] => 99
    | (a, b) :: rest =>
      if (Nat.beq a u && Nat.beq b v) || (Nat.beq a v && Nat.beq b u) then idx
      else go (Nat.add idx 1) rest
  go 0 q3Edges

def checkQ3C6Cycles : Bool :=
  Nat.beq q3C6VertCycles.length q3C6EdgeLists.length &&
  (List.zip q3C6VertCycles q3C6EdgeLists).all fun (vs, es) =>
    let okLen := Nat.beq vs.length 6 && Nat.beq es.length 6
    let distinct := (List.range 6).all fun i =>
      (List.range 6).all fun j =>
        if Nat.beq i j then true else !(Nat.beq (vs.getD i 99) (vs.getD j 98))
    let edgesOk := (List.range 6).all fun i =>
      let u := vs.getD i 99
      let v := vs.getD (Nat.mod (Nat.add i 1) 6) 99
      let ei := edgeIdxQ3 u v
      Nat.blt ei 12 && es.contains ei
    okLen && distinct && edgesOk

theorem cert_zeroCompactRow : checkZeroCompactRow f2CompactRows = true := by decide +kernel
theorem cert_bitsetsMatch : checkBitsetsMatch = true := by decide +kernel
theorem cert_q3IdxTbl_lo : checkQ3IdxRange q3IdxTbl cleanQ3Masks 2048 0 = true := by decide +kernel
theorem cert_q3IdxTbl_hi : checkQ3IdxRange q3IdxTbl cleanQ3Masks 2048 2048 = true := by decide +kernel
theorem cert_q3Tables :
    checkQ3TablesGo f1EmptyRows f1EdgeRows u2Table q3BaseTbl q3UbTbl q3FacesTbl 0 cleanQ3Masks = true := by
  decide +kernel
theorem cert_packedVecTbl :
    checkPackedVecTblGo polyAscTbl polyDescTbl sumBiasedTbl 0 f2CompactRows = true := by
  decide +kernel
theorem cert_f2StabInvariance :
    stabColCerts.all (fun (t, g, cp, cs) =>
      checkStabColCert f2CompactRows t g cp cs (cleanExtsByType.getD t [])) = true := by
  decide +kernel
theorem cert_q2AutStabLaw : checkQ2AutStabLaw = true := by decide +kernel
theorem cert_stabPreservesClean : checkStabPreservesClean = true := by decide +kernel
theorem cert_extIdxConsistent : checkExtIdxConsistent = true := by decide +kernel
theorem cert_cleanQ3FacesValid : checkCleanQ3FacesValid = true := by decide +kernel
theorem cert_f1InvAndDiag : checkF1InvAndDiag f1EmptyRows f1EdgeRows = true := by decide +kernel
theorem cert_q3UbGenInv : checkQ3UbGenInv = true := by decide +kernel
theorem cert_canonCoverage : checkCanonCoverFast = true := by decide +kernel
theorem cert_prunedRoots : checkPrunedRoots q3IdxTbl q3UbTbl canonQ3Masks survivingRootMasks = true := by
  decide +kernel
theorem cert_q3C6Cycles : checkQ3C6Cycles = true := by decide +kernel

{chr(10).join(root_cov_theorems)}

end TruthMines.HypercubeC6Turan
"""
    (out_dir / "CertTablesCheck.lean").write_text(tables_check_code, encoding="utf-8")

    # Emit all 24 zero-import shards!
    emitted_shards: List[str] = []
    for mod_name, desc_name, items in shard_modules:
        thms = []
        for label, c_lo, ub_lo, hi_name, p_name in items:
            thms.append(
                f"theorem checkShard_{label} :\n"
                f"    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl\n"
                f"      {c_lo} {ub_lo} {hi_name} {p_name} = true := by\n"
                f"  decide +kernel"
            )
        shard_code = f"""import TruthMines.HypercubeC6Turan.CertData

/-!
# Pure-Kernel Clean-`Q₄` Verification Shard: `{desc_name}`

Verifies every clean `C₆`-free `Q₄` configuration in the `{desc_name}` canonical slice against the
`179/500 = 0.358` integer Kronecker certificate via `decide +kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

namespace TruthMines.HypercubeC6Turan

{chr(10).join(thms)}

end TruthMines.HypercubeC6Turan
"""
        (out_dir / f"{mod_name}.lean").write_text(shard_code, encoding="utf-8")
        emitted_shards.append(mod_name)

    return emitted_shards


def main() -> None:
    exp_dir = Path(__file__).resolve().parent
    repo_root = exp_dir.parent.parent
    out_dir = repo_root / "TruthMines" / "HypercubeC6Turan"
    out_dir.mkdir(parents=True, exist_ok=True)

    cert = json.loads((exp_dir / "certificate_data.json").read_text(encoding="utf-8"))
    summary = verify_certificate_dict(cert, check_full_bnb=False)
    print(f"Certificate pre-check OK: D2_int={summary['D2_int']}, D1_int={summary['D1_int']}")
    geom = build_geometry()
    emit_core(out_dir, cert, geom)
    shards = emit_data_and_shards(out_dir, cert, geom)
    print(f"Emitted Core.lean, CertData.lean, CertTablesCheck.lean, and {len(shards)} shards into {out_dir}")
    print("Shards:", ", ".join(shards))


if __name__ == "__main__":
    main()
