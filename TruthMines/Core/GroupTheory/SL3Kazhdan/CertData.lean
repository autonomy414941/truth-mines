/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Verification.PureKernelStreamEngine

/-!
# Pure-Kernel Automorphism-Compressed Kazhdan SOS Certificate for `SL₃(ℤ)`

Zero-Mathlib (`PureKernelStreamEngine`-only) pure-kernel certificate verifying via `decide +kernel`:
1. Every element `b_u` (`u < 121`) of `B₂ = B₁ · B₁ ⊂ SL₃(ℤ)` factors as `b₁[i₁] * b₁[i₂]` with
   explicit inverse `b₁[inv(i₂)] * b₁[inv(i₁)]`, where `b₁[0] = I` and `b₁[1..12]` are the 12
   elementary unit transvections `I ± E_{i,j}`, and all 121 matrices of `B₂` are distinct.
2. The 4 group-automorphism generators `π₀, π₁, π₂, π₃` of `Aut(SL₃(ℤ), S)` permute `B₂` (fixing `0`
   and permuting `{1..12}`), preserve the `121 × 121` symmetric `209`-orbit table `orbitRowsPacked`,
   and together with `swap(u, v) = (v, u)` connect every `(u, v) ∈ {0..120}²` to its canonical orbit
   representative `orbitRepsPacked[orb(u, v)]` in at most `6` steps (`stepDistRowsPacked`).
3. Symmetric `121 × 121` integer matrices `G_ℤ` and `R_ℤ` satisfy `G_ℤ 1 = 0`, `R_ℤ 1 = 0`, and
   `W_{u,v} = 121 · 2048² G_{ℤ,u,v} - 121 (R_ℤᵀ R_ℤ)_{u,v} ≤ 0` on all off-diagonal orbit
   representatives (hence for all `u ≠ v`).
4. For every canonical orbit representative `g_k = b_{u_k}⁻¹ b_{v_k}` (`k < 209`, hence by
   `<α₀..α₃, inv>`-invariance for all `g ∈ B₂⁻¹ B₂` and all `g ∈ SL₃(ℤ)`),
   `∑_{b_x⁻¹ b_y = g} G_{ℤ,x,y} = 8192 (Δ²)_g - 1024 Δ_g`.
-/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false

namespace TruthMines.Core.GroupTheory.SL3Kazhdan.Cert

open TruthMines.Core.Verification.PureKernelStream

def b1Packed : List Nat :=
  [nat_lit 12449310124363, nat_lit 12449310124395, nat_lit 12449310124331, nat_lit 12449310125387, nat_lit 12449310123339, nat_lit 12449310157131, nat_lit 12449310091595, nat_lit 12449343678795, nat_lit 12449276569931, nat_lit 12450383866187, nat_lit 12448236382539, nat_lit 12483669862731, nat_lit 12414950385995]

def b1InvIdx : List Nat :=
  [nat_lit 0, nat_lit 2, nat_lit 1, nat_lit 4, nat_lit 3, nat_lit 6, nat_lit 5, nat_lit 8, nat_lit 7, nat_lit 10, nat_lit 9, nat_lit 12, nat_lit 11]

def autPerm13Low : List Nat :=
  [nat_lit 795081549360905881831050970368, nat_lit 476926104634781723017425324288, nat_lit 954153212983327976970371793408, nat_lit 557076663549125058722793850368]

/-! ### Unpacked 9-Entry Shifted Matrix Representation (`e + 10 ∈ [0..31]`) -/

structure Mat9 where
  e00 : Nat
  e01 : Nat
  e02 : Nat
  e10 : Nat
  e11 : Nat
  e12 : Nat
  e20 : Nat
  e21 : Nat
  e22 : Nat

def unpackMat9Opt (p : Nat) : Option Mat9 :=
  forceNatK none (Nat.land p (nat_lit 31)) fun e00 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 5)) (nat_lit 31)) fun e01 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 10)) (nat_lit 31)) fun e02 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 15)) (nat_lit 31)) fun e10 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 20)) (nat_lit 31)) fun e11 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 25)) (nat_lit 31)) fun e12 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 30)) (nat_lit 31)) fun e20 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 35)) (nat_lit 31)) fun e21 =>
  forceNatK none (Nat.land (Nat.shiftRight p (nat_lit 40)) (nat_lit 31)) fun e22 =>
    some (Mat9.mk e00 e01 e02 e10 e11 e12 e20 e21 e22)

def dot3Shifted (a0 a1 a2 b0 b1 b2 : Nat) : Option Nat :=
  forceNatK none (Nat.add (Nat.add (Nat.add (Nat.mul a0 b0) (Nat.mul a1 b1)) (Nat.mul a2 b2)) (nat_lit 310)) fun pos =>
  forceNatK none (Nat.mul (nat_lit 10) (Nat.add (Nat.add (Nat.add a0 a1) a2) (Nat.add (Nat.add b0 b1) b2))) fun neg =>
    Bool.casesOn (Nat.ble neg pos) none
      (Bool.casesOn (Nat.ble pos (Nat.add neg (nat_lit 31))) none
        (forceNatK none (Nat.sub pos neg) fun e => some e))

def mulMat9ToCode (a b : Mat9) : Option Nat :=
  match dot3Shifted a.e00 a.e01 a.e02 b.e00 b.e10 b.e20,
        dot3Shifted a.e00 a.e01 a.e02 b.e01 b.e11 b.e21,
        dot3Shifted a.e00 a.e01 a.e02 b.e02 b.e12 b.e22,
        dot3Shifted a.e10 a.e11 a.e12 b.e00 b.e10 b.e20,
        dot3Shifted a.e10 a.e11 a.e12 b.e01 b.e11 b.e21,
        dot3Shifted a.e10 a.e11 a.e12 b.e02 b.e12 b.e22,
        dot3Shifted a.e20 a.e21 a.e22 b.e00 b.e10 b.e20,
        dot3Shifted a.e20 a.e21 a.e22 b.e01 b.e11 b.e21,
        dot3Shifted a.e20 a.e21 a.e22 b.e02 b.e12 b.e22 with
  | some c00, some c01, some c02, some c10, some c11, some c12, some c20, some c21, some c22 =>
    forceNatK none
      (Nat.lor c00
        (Nat.lor (Nat.shiftLeft c01 (nat_lit 5))
          (Nat.lor (Nat.shiftLeft c02 (nat_lit 10))
            (Nat.lor (Nat.shiftLeft c10 (nat_lit 15))
              (Nat.lor (Nat.shiftLeft c11 (nat_lit 20))
                (Nat.lor (Nat.shiftLeft c12 (nat_lit 25))
                  (Nat.lor (Nat.shiftLeft c20 (nat_lit 30))
                    (Nat.lor (Nat.shiftLeft c21 (nat_lit 35))
                      (Nat.shiftLeft c22 (nat_lit 40))))))))))
      fun res => some res
  | _, _, _, _, _, _, _, _, _ => none

def mulPackedMat9 (a b : Nat) : Option Nat :=
  match unpackMat9Opt a, unpackMat9Opt b with
  | some ma, some mb => mulMat9ToCode ma mb
  | _, _ => none

def unpackMat9ListStrict : List Nat → Option (List Mat9)
  | [] => some []
  | p :: ps =>
    match unpackMat9Opt p, unpackMat9ListStrict ps with
    | some m, some ms => some (m :: ms)
    | _, _ => none

def strictPTreeMat9 : PTree Mat9 → Option (PTree Mat9)
  | .empty => some .empty
  | .leaf m => some (.leaf m)
  | .node l r =>
    match strictPTreeMat9 l, strictPTreeMat9 r with
    | some l1, some r1 => some (.node l1 r1)
    | _, _ => none

/-! ### 1. Verify `B₂` Factorizations, Distinctness (`b2SortedKeys`), and `Aut` Permutations -/

def checkB2Factors (tB1 tInv : PTree Nat) : List Nat → List Nat → List Nat → Bool
  | b :: bs, bi :: bis, fc :: fcs =>
    let i1 := Nat.land fc (nat_lit 15)
    let i2 := Nat.shiftRight fc (nat_lit 4)
    Bool.casesOn (natLt i1 (nat_lit 13)) false
      (Bool.casesOn (natLt i2 (nat_lit 13)) false
        (match ptreeLookupFast tB1 i1, ptreeLookupFast tB1 i2,
               ptreeLookupFast tInv i1, ptreeLookupFast tInv i2 with
         | some m1, some m2, some inv1, some inv2 =>
           match ptreeLookupFast tB1 inv1, ptreeLookupFast tB1 inv2 with
           | some mi1, some mi2 =>
             match mulPackedMat9 m1 m2, mulPackedMat9 mi2 mi1 with
             | some prodF, some prodI =>
               Bool.casesOn (Nat.beq prodF b) false
                 (Bool.casesOn (Nat.beq prodI bi) false
                   (checkB2Factors tB1 tInv bs bis fcs))
             | _, _ => false
           | _, _ => false
         | _, _, _, _ => false))
  | [], [], [] => true
  | _, _, _ => false

def checkPrefixEq : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, y :: ys =>
    Bool.casesOn (Nat.beq x y) false (checkPrefixEq xs ys)
  | _ :: _, [] => false

def checkSortedBij (tB2 : PTree Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | prev, k :: ks, idx :: idxs =>
    Bool.casesOn (natLt prev k) false
      (Bool.casesOn (natLt idx (nat_lit 121)) false
        (match ptreeLookupFast tB2 idx with
         | none => false
         | some b =>
           Bool.casesOn (Nat.beq b k) false
             (checkSortedBij tB2 k ks idxs)))
  | _, _, _ => false

def unpackBytes : Nat → Nat → Option (List Nat)
  | 0, _ => some []
  | k + 1, packed =>
    forceNatK none (Nat.land packed (nat_lit 255)) fun b =>
    forceNatK none (Nat.shiftRight packed (nat_lit 8)) fun rest =>
      match unpackBytes k rest with
      | none => none
      | some bs => some (b :: bs)

def unpackAllRows121 : List Nat → Option (List (List Nat))
  | [] => some []
  | p :: ps =>
    match unpackBytes (nat_lit 121) p with
    | none => none
    | some row =>
      match unpackAllRows121 ps with
      | none => none
      | some rows => some (row :: rows)

def checkPermOnFactors (tB1 tB2 tPerm : PTree Nat) : Nat → List Nat → Bool
  | _, [] => true
  | u, fc :: fcs =>
    let i1 := Nat.land fc (nat_lit 15)
    let i2 := Nat.shiftRight fc (nat_lit 4)
    match ptreeLookupFast tPerm u, ptreeLookupFast tPerm i1, ptreeLookupFast tPerm i2 with
    | some pu, some pi1, some pi2 =>
      Bool.casesOn (natLt pu (nat_lit 121)) false
        (Bool.casesOn (Bool.casesOn (Nat.beq u (nat_lit 0)) true (Nat.beq pu (nat_lit 0))) false
          (Bool.casesOn (Bool.casesOn (natLt u (nat_lit 13)) true (natLt pu (nat_lit 13))) false
            (match ptreeLookupFast tB2 pu, ptreeLookupFast tB1 pi1, ptreeLookupFast tB1 pi2 with
             | some b_pu, some m1, some m2 =>
               match mulPackedMat9 m1 m2 with
               | none => false
               | some prodP =>
                 Bool.casesOn (Nat.beq prodP b_pu) false
                   (forceNatK false (Nat.add u (nat_lit 1)) fun u1 =>
                     checkPermOnFactors tB1 tB2 tPerm u1 fcs)
             | _, _, _ => false)))
    | _, _, _ => false

def checkRangeInPerm (tSeen : PTree Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    match ptreeLookupFast tSeen k with
    | some true => checkRangeInPerm tSeen k
    | _ => false

def markPermAll : List Nat → PTree Bool → Option (PTree Bool)
  | [], t => some t
  | x :: xs, t =>
    Bool.casesOn (natLt x (nat_lit 121)) none
      (match PTree.markTrue t x with
       | some t1 => markPermAll xs t1
       | none => none)

def checkAllAutPerms (tB1 tB2 : PTree Nat) (b2S : List Nat) (fcS : List Nat) :
    List (List Nat) → Bool
  | [] => true
  | perm :: perms =>
    Bool.casesOn (Nat.beq (listLen perm (nat_lit 0)) (nat_lit 121)) false
      (match markPermAll perm (PTree.mapFalse (PTree.ofList (nat_lit 8) b2S)),
             strictPTreeNat (PTree.ofList (nat_lit 8) perm) with
       | some tSeen, some tPerm =>
         Bool.casesOn (checkRangeInPerm tSeen (nat_lit 121)) false
           (Bool.casesOn (checkPermOnFactors tB1 tB2 tPerm (nat_lit 0) fcS) false
             (checkAllAutPerms tB1 tB2 b2S fcS perms))
       | _, _ => false)

def verifyB2StructureOn
    (b1P b1I b2P b2IP b2FC b2SK b2SI autP : List Nat) : Bool :=
  match strictListNat b1P, strictListNat b1I, strictListNat b2P,
        strictListNat b2IP, strictListNat b2FC,
        strictListNat b2SK, strictListNat b2SI,
        strictListNat autP with
  | some b1S, some invS, some b2S, some b2InvS, some fcS, some skS, some siS, some apS =>
    Bool.casesOn (Nat.beq (listLen b1S (nat_lit 0)) (nat_lit 13)) false
      (Bool.casesOn (Nat.beq (listLen b2S (nat_lit 0)) (nat_lit 121)) false
        (Bool.casesOn (Nat.beq (listLen skS (nat_lit 0)) (nat_lit 121)) false
          (Bool.casesOn (Nat.beq (listLen apS (nat_lit 0)) (nat_lit 4)) false
            (Bool.casesOn (checkPrefixEq b1S b2S) false
              (match strictPTreeNat (PTree.ofList (nat_lit 5) b1S),
                     strictPTreeNat (PTree.ofList (nat_lit 5) invS),
                     strictPTreeNat (PTree.ofList (nat_lit 8) b2S),
                     unpackAllRows121 apS with
               | some tB1, some tInv, some tB2, some autPerms =>
                 Bool.casesOn (checkB2Factors tB1 tInv b2S b2InvS fcS) false
                   (Bool.casesOn (checkSortedBij tB2 (nat_lit 0) skS siS) false
                     (checkAllAutPerms tB1 tB2 b2S fcS autPerms))
               | _, _, _, _ => false)))))
  | _, _, _, _, _, _, _, _ => false

/-! ### 2. Verify Orbit Symmetry, `≤ 6`-Step Schreier Witness Tree, Row Sums, and `205`-Orbit PSD -/

def strictPTree2 : PTree (PTree Nat) → Option (PTree (PTree Nat))
  | .empty => some .empty
  | .leaf t =>
    match strictPTreeNat t with
    | none => none
    | some t1 => some (.leaf t1)
  | .node l r =>
    match strictPTree2 l with
    | none => none
    | some l1 =>
      match strictPTree2 r with
      | none => none
      | some r1 => some (.node l1 r1)

def buildRowPTrees : List (List Nat) → Option (List (PTree Nat))
  | [] => some []
  | r :: rs =>
    match strictPTreeNat (PTree.ofList (nat_lit 8) r) with
    | none => none
    | some tr =>
      match buildRowPTrees rs with
      | none => none
      | some trs => some (tr :: trs)

def checkOrbitRepsValid (tOrb : PTree (PTree Nat)) : Nat → List Nat → Bool
  | k, [] => Nat.beq k (nat_lit 209)
  | k, code :: rest =>
    let ru := Nat.land code (nat_lit 127)
    let rv := Nat.shiftRight code (nat_lit 7)
    Bool.casesOn (natLt ru (nat_lit 121)) false
      (Bool.casesOn (natLt rv (nat_lit 121)) false
        (match ptreeLookupFast tOrb ru with
         | none => false
         | some tOrbRow =>
           match ptreeLookupFast tOrbRow rv with
           | none => false
           | some oid =>
             Bool.casesOn (Nat.beq oid k) false
               (forceNatK false (Nat.add k (nat_lit 1)) fun k1 =>
                 checkOrbitRepsValid tOrb k1 rest)))

def movePair (tAut : PTree (PTree Nat)) (step u v : Nat) : Option (Nat × Nat) :=
  Bool.casesOn (Nat.beq step (nat_lit 4))
    (Bool.casesOn (natLt step (nat_lit 4)) none
      (match ptreeLookupFast tAut step with
       | none => none
       | some tPerm =>
         match ptreeLookupFast tPerm u, ptreeLookupFast tPerm v with
         | some pu, some pv => some (pu, pv)
         | _, _ => none))
    (some (v, u))

def checkWitnessCell (tOrb tSD tAut : PTree (PTree Nat)) (tReps : PTree Nat)
    (u v oid sd : Nat) : Bool :=
  let d := Nat.shiftRight sd (nat_lit 3)
  let st := Nat.land sd (nat_lit 7)
  Bool.casesOn (natLt oid (nat_lit 209)) false
    (Bool.casesOn (Nat.beq d (nat_lit 0))
      (Bool.casesOn (natLt d (nat_lit 7)) false
        (match movePair tAut st u v with
         | none => false
         | some (u2, v2) =>
           match ptreeLookupFast tOrb u2, ptreeLookupFast tSD u2 with
           | some tOrb2, some tSD2 =>
             match ptreeLookupFast tOrb2 v2, ptreeLookupFast tSD2 v2 with
             | some oid2, some sd2 =>
               let d2 := Nat.shiftRight sd2 (nat_lit 3)
               Bool.casesOn (Nat.beq oid2 oid) false
                 (Nat.beq (Nat.add d2 (nat_lit 1)) d)
             | _, _ => false
           | _, _ => false))
      (Bool.casesOn (Nat.beq st (nat_lit 5)) false
        (match ptreeLookupFast tReps oid with
         | none => false
         | some repCode =>
           Bool.casesOn (Nat.beq u (Nat.land repCode (nat_lit 127))) false
             (Nat.beq v (Nat.shiftRight repCode (nat_lit 7))))))

def checkWitnessRow (tOrb tSD tAut : PTree (PTree Nat)) (tReps : PTree Nat)
    (u : Nat) : Nat → List Nat → List Nat → Bool
  | v, [], [] => Nat.beq v (nat_lit 121)
  | v, oid :: oids, sd :: sds =>
    match ptreeLookupFast tOrb v with
    | none => false
    | some tOrbV =>
      match ptreeLookupFast tOrbV u with
      | none => false
      | some oid_vu =>
        Bool.casesOn (Nat.beq oid oid_vu) false
          (Bool.casesOn (checkWitnessCell tOrb tSD tAut tReps u v oid sd) false
            (forceNatK false (Nat.add v (nat_lit 1)) fun v1 =>
              checkWitnessRow tOrb tSD tAut tReps u v1 oids sds))
  | _, _, _ => false

def checkWitnessAll (tOrb tSD tAut : PTree (PTree Nat)) (tReps : PTree Nat) :
    Nat → List (List Nat) → List (List Nat) → Bool
  | u, [], [] => Nat.beq u (nat_lit 121)
  | u, oRow :: oRows, sdRow :: sdRows =>
    Bool.casesOn (checkWitnessRow tOrb tSD tAut tReps u (nat_lit 0) oRow sdRow) false
      (forceNatK false (Nat.add u (nat_lit 1)) fun u1 =>
        checkWitnessAll tOrb tSD tAut tReps u1 oRows sdRows)
  | _, _, _ => false

def sumOrbitRow (tW : PTree Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | oid :: oids, acc =>
    match ptreeLookupFast tW oid with
    | none => none
    | some w =>
      forceNatK none (Nat.add acc w) fun acc1 => sumOrbitRow tW oids acc1

def checkRowSumsFromOrbits (tW : PTree Nat) (target : Nat) : List (List Nat) → Bool
  | [] => true
  | oRow :: oRows =>
    match sumOrbitRow tW oRow (nat_lit 0) with
    | none => false
    | some s =>
      Bool.casesOn (Nat.beq s target) false
        (checkRowSumsFromOrbits tW target oRows)

def dotOrbitRows (tR : PTree Nat) : List Nat → List Nat → Nat → Option Nat
  | [], [], acc => some acc
  | oidU :: uRest, oidV :: vRest, acc =>
    match ptreeLookupFast tR oidU, ptreeLookupFast tR oidV with
    | some ru, some rv =>
      forceNatK none (Nat.mul ru rv) fun prod =>
      forceNatK none (Nat.add acc prod) fun acc1 =>
        dotOrbitRows tR uRest vRest acc1
    | _, _ => none
  | _, _, _ => none

def expandStrictOrbitRows : List (List Nat) → Option (List (List Nat))
  | [] => some []
  | r :: rs =>
    match strictListNat r with
    | none => none
    | some r1 =>
      match expandStrictOrbitRows rs with
      | none => none
      | some rs1 => some (r1 :: rs1)

def checkPSDOnOrbitReps (tOrbRows : PTree (List Nat)) (tG tR : PTree Nat) :
    Nat → List Nat → Bool
  | k, [] => Nat.beq k (nat_lit 209)
  | k, repCode :: rest =>
    let ru := Nat.land repCode (nat_lit 127)
    let rv := Nat.shiftRight repCode (nat_lit 7)
    Bool.casesOn (Nat.beq ru rv)
      (match ptreeLookupFast tOrbRows ru, ptreeLookupFast tOrbRows rv, ptreeLookupFast tG k with
       | some oRowU, some oRowV, some g_uv =>
         match dotOrbitRows tR oRowU oRowV (nat_lit 0) with
         | none => false
         | some dotUV =>
           forceNatK false (Nat.add (Nat.mul (nat_lit 507510784) g_uv) (nat_lit 2964802500000000)) fun lhs =>
           forceNatK false (Nat.add (nat_lit 30450647040000) (Nat.mul (nat_lit 121) dotUV)) fun rhs =>
             Bool.casesOn (Nat.ble lhs rhs) false
               (forceNatK false (Nat.add k (nat_lit 1)) fun k1 =>
                 checkPSDOnOrbitReps tOrbRows tG tR k1 rest)
       | _, _, _ => false)
      (forceNatK false (Nat.add k (nat_lit 1)) fun k1 =>
        checkPSDOnOrbitReps tOrbRows tG tR k1 rest)

def verifyOrbitsAndGramPSDOn
    (opP sdpP apP repsP gP rP : List Nat) : Bool :=
  match strictListNat opP, strictListNat sdpP,
        strictListNat apP, strictListNat repsP,
        strictListNat gP, strictListNat rP with
  | some opS, some sdpS, some apS, some repsS, some gS, some rS =>
    match unpackAllRows121 opS, unpackAllRows121 sdpS, unpackAllRows121 apS with
    | some orbRows0, some sdRows, some autPerms =>
      match expandStrictOrbitRows orbRows0 with
      | none => false
      | some orbRows =>
        match buildRowPTrees orbRows, buildRowPTrees sdRows, buildRowPTrees autPerms,
              strictPTreeNat (PTree.ofList (nat_lit 9) repsS),
              strictPTreeNat (PTree.ofList (nat_lit 9) gS),
              strictPTreeNat (PTree.ofList (nat_lit 9) rS),
              strictPTreeList (PTree.ofList (nat_lit 8) orbRows) with
        | some orbTrees, some sdTrees, some autTrees, some tReps, some tG, some tR, some tOrbList =>
          match strictPTree2 (PTree.ofList (nat_lit 8) orbTrees),
                strictPTree2 (PTree.ofList (nat_lit 8) sdTrees),
                strictPTree2 (PTree.ofList (nat_lit 3) autTrees) with
          | some tOrb, some tSD, some tAut =>
            Bool.casesOn (Nat.beq (listLen gS (nat_lit 0)) (nat_lit 209)) false
              (Bool.casesOn (Nat.beq (listLen rS (nat_lit 0)) (nat_lit 209)) false
                (Bool.casesOn (checkOrbitRepsValid tOrb (nat_lit 0) repsS) false
                  (Bool.casesOn (checkWitnessAll tOrb tSD tAut tReps (nat_lit 0) orbRows sdRows) false
                    (Bool.casesOn (checkRowSumsFromOrbits tG (nat_lit 7260000) orbRows) false
                      (Bool.casesOn (checkRowSumsFromOrbits tR (nat_lit 54450000) orbRows) false
                        (checkPSDOnOrbitReps tOrbList tG tR (nat_lit 0) repsS))))))
          | _, _, _ => false
        | _, _, _, _, _, _, _ => false
    | _, _, _ => false
  | _, _, _, _, _, _ => false

/-! ### 3. Verify Group-Ring Convolution `∑_{b_x⁻¹ b_y = g} G_{ℤ,x,y} = 8192 (Δ²)_g - 1024 Δ_g` -/

/-- Binary-search tree over sorted `(key, value)` pairs for `O(log 121)` lookup in `B₂`. -/
inductive KVTree where
  | empty : KVTree
  | node  : Nat → Nat → KVTree → KVTree → KVTree

def dropPairs : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => dropPairs k xs

def takePairs : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => x :: takePairs k xs

def buildKVTree : Nat → List (Nat × Nat) → Option KVTree
  | 0, _ => some .empty
  | _, [] => some .empty
  | fuel + 1, xs =>
    let n := listLen xs (nat_lit 0)
    forceNatK none (Nat.div n (nat_lit 2)) fun mid =>
    match dropPairs mid xs with
    | [] => some .empty
    | (k, v) :: rightRest =>
      forceNatK none k fun k1 =>
      forceNatK none v fun v1 =>
      match buildKVTree fuel (takePairs mid xs), buildKVTree fuel rightRest with
      | some l1, some r1 => some (KVTree.node k1 v1 l1 r1)
      | _, _ => none

def kvLookup : KVTree → Nat → Option Nat
  | .empty, _ => none
  | .node k v l r, q =>
    Bool.casesOn (Nat.beq q k)
      (Bool.casesOn (natLt q k) (kvLookup r q) (kvLookup l q))
      (some v)

def zipLists : List Nat → List Nat → List (Nat × Nat)
  | x :: xs, y :: ys => (x, y) :: zipLists xs ys
  | _, _ => []

def delta1Nat (idKey pKey : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], pos, neg => (pos, neg)
  | g :: gs, pos, neg =>
    Bool.casesOn (Nat.beq g pKey)
      (delta1Nat idKey pKey gs pos neg)
      (Bool.casesOn (Nat.beq g idKey)
        (forceNatK (pos, neg) (Nat.add neg (nat_lit 1)) fun neg1 => delta1Nat idKey pKey gs pos neg1)
        (forceNatK (pos, neg) (Nat.add pos (nat_lit 12)) fun pos1 => delta1Nat idKey pKey gs pos1 neg))

def delta2RowNat (idKey pKey : Nat) (m1 : Mat9) (g1 : Nat) :
    List Mat9 → List Nat → Nat → Nat → Option (Nat × Nat)
  | [], [], pos, neg => some (pos, neg)
  | m2 :: ms, g2 :: gs, pos, neg =>
    match mulMat9ToCode m1 m2 with
    | none => none
    | some prod12 =>
      Bool.casesOn (Nat.beq prod12 pKey)
        (delta2RowNat idKey pKey m1 g1 ms gs pos neg)
        (Bool.casesOn (Nat.beq g1 idKey)
          (Bool.casesOn (Nat.beq g2 idKey)
            (forceNatK none (Nat.add pos (nat_lit 1)) fun pos1 => delta2RowNat idKey pKey m1 g1 ms gs pos1 neg)
            (forceNatK none (Nat.add neg (nat_lit 12)) fun neg1 => delta2RowNat idKey pKey m1 g1 ms gs pos neg1))
          (Bool.casesOn (Nat.beq g2 idKey)
            (forceNatK none (Nat.add neg (nat_lit 12)) fun neg1 => delta2RowNat idKey pKey m1 g1 ms gs pos neg1)
            (forceNatK none (Nat.add pos (nat_lit 144)) fun pos1 => delta2RowNat idKey pKey m1 g1 ms gs pos1 neg)))
  | _, _, _, _ => none

def delta2Nat (idKey pKey : Nat) (b1M : List Mat9) (b1S : List Nat) :
    List Mat9 → List Nat → Nat → Nat → Option (Nat × Nat)
  | [], [], pos, neg => some (pos, neg)
  | m1 :: ms, g1 :: gs, pos, neg =>
    match delta2RowNat idKey pKey m1 g1 b1M b1S pos neg with
    | none => none
    | some (pos1, neg1) => delta2Nat idKey pKey b1M b1S ms gs pos1 neg1
  | _, _, _, _ => none

def checkB1SqInB2Row (b2Tree : KVTree) (m1 : Mat9) : List Mat9 → Bool
  | [] => true
  | m2 :: ms =>
    match mulMat9ToCode m1 m2 with
    | none => false
    | some p =>
      match kvLookup b2Tree p with
      | none => false
      | some _ => checkB1SqInB2Row b2Tree m1 ms

def checkB1SqInB2 (b2Tree : KVTree) (b1M : List Mat9) : List Mat9 → Bool
  | [] => true
  | m1 :: ms =>
    Bool.casesOn (checkB1SqInB2Row b2Tree m1 b1M) false (checkB1SqInB2 b2Tree b1M ms)

def checkB2RhsTable (idKey : Nat) (b1M : List Mat9) (b1S : List Nat) :
    List Nat → List Nat → Bool
  | [], [] => true
  | k :: ks, rhsS :: rhss =>
    let (d1p, d1n) := delta1Nat idKey k b1S (nat_lit 0) (nat_lit 0)
    match delta2Nat idKey k b1M b1S b1M b1S (nat_lit 0) (nat_lit 0) with
    | none => false
    | some (d2p, d2n) =>
      forceNatK false (Nat.add (Nat.add (Nat.mul (nat_lit 8192) d2p) (Nat.mul (nat_lit 1024) d1n)) (nat_lit 250000)) fun lhs =>
      forceNatK false (Nat.add rhsS (Nat.add (Nat.mul (nat_lit 8192) d2n) (Nat.mul (nat_lit 1024) d1p))) fun rhs =>
        Bool.casesOn (Nat.beq lhs rhs) false
          (checkB2RhsTable idKey b1M b1S ks rhss)
  | _, _ => false

def sumBucketForRep (b2IdxTree : KVTree) (tOrb : PTree (PTree Nat)) (tG : PTree Nat)
    (gkM : Mat9) : Nat → List Mat9 → Nat → Nat → Option (Nat × Nat)
  | x, [], cnt, sumG =>
    Bool.casesOn (Nat.beq x (nat_lit 121)) none (some (cnt, sumG))
  | x, bxM :: rest, cnt, sumG =>
    match mulMat9ToCode bxM gkM with
    | none => none
    | some prodCode =>
      forceNatK none (Nat.add x (nat_lit 1)) fun x1 =>
      match kvLookup b2IdxTree prodCode with
      | none => sumBucketForRep b2IdxTree tOrb tG gkM x1 rest cnt sumG
      | some y =>
        match ptreeLookupFast tOrb x with
        | none => none
        | some tOrbX =>
          match ptreeLookupFast tOrbX y with
          | none => none
          | some oid =>
            match ptreeLookupFast tG oid with
            | none => none
            | some g_xy =>
              forceNatK none (Nat.add cnt (nat_lit 1)) fun cnt1 =>
              forceNatK none (Nat.add sumG g_xy) fun sumG1 =>
                sumBucketForRep b2IdxTree tOrb tG gkM x1 rest cnt1 sumG1

def checkAllRepConvolutions (b2IdxTree b2RhsTree : KVTree) (tB2M tB2InvM : PTree Mat9)
    (tOrb : PTree (PTree Nat)) (tG : PTree Nat) (b2M : List Mat9) : List Nat → Bool
  | [] => true
  | repCode :: rest =>
    let ru := Nat.land repCode (nat_lit 127)
    let rv := Nat.shiftRight repCode (nat_lit 7)
    match ptreeLookupFast tB2InvM ru, ptreeLookupFast tB2M rv with
    | some invRuM, some rvM =>
      match mulMat9ToCode invRuM rvM with
      | none => false
      | some gkCode =>
        match unpackMat9Opt gkCode with
        | none => false
        | some gkM =>
          let rhsS :=
            match kvLookup b2RhsTree gkCode with
            | none => nat_lit 250000
            | some r => r
          match sumBucketForRep b2IdxTree tOrb tG gkM (nat_lit 0) b2M (nat_lit 0) (nat_lit 0) with
          | none => false
          | some (cnt, sumG) =>
            forceNatK false (Nat.add sumG (nat_lit 250000)) fun lhs =>
            forceNatK false (Nat.add rhsS (Nat.mul cnt (nat_lit 60000))) fun rhs =>
              Bool.casesOn (Nat.beq lhs rhs) false
                (checkAllRepConvolutions b2IdxTree b2RhsTree tB2M tB2InvM tOrb tG b2M rest)
    | _, _ => false

def headNat : List Nat → Nat
  | [] => nat_lit 0
  | x :: _ => x

def verifyConvolutionOn
    (b1P b2P b2IP skP siP rhsP opP gP repsP : List Nat) : Bool :=
  match strictListNat b1P, strictListNat b2P, strictListNat b2IP,
        strictListNat skP, strictListNat siP, strictListNat rhsP,
        strictListNat opP, strictListNat gP, strictListNat repsP with
  | some b1S, some b2S, some b2InvS, some skS, some siS, some rhsListS, some opS, some gS, some repsS =>
    forceNatK false (headNat b1S) fun idKey =>
    match unpackMat9ListStrict b1S, unpackMat9ListStrict b2S, unpackMat9ListStrict b2InvS,
          buildKVTree (nat_lit 8) (zipLists skS siS),
          buildKVTree (nat_lit 8) (zipLists skS rhsListS),
          unpackAllRows121 opS,
          strictPTreeNat (PTree.ofList (nat_lit 9) gS) with
    | some b1M, some b2M, some b2InvM, some b2IdxTree, some b2RhsTree, some orbRows, some tG =>
      Bool.casesOn (Nat.beq (listLen siS (nat_lit 0)) (nat_lit 121)) false
        (Bool.casesOn (Nat.beq (listLen rhsListS (nat_lit 0)) (nat_lit 121)) false
          (Bool.casesOn (checkB1SqInB2 b2IdxTree b1M b1M) false
            (Bool.casesOn (checkB2RhsTable idKey b1M b1S skS rhsListS) false
              (match buildRowPTrees orbRows,
                     strictPTreeMat9 (PTree.ofList (nat_lit 8) b2M),
                     strictPTreeMat9 (PTree.ofList (nat_lit 8) b2InvM) with
               | some orbTrees, some tB2M, some tB2InvM =>
                 match strictPTree2 (PTree.ofList (nat_lit 8) orbTrees) with
                 | none => false
                 | some tOrb =>
                   checkAllRepConvolutions b2IdxTree b2RhsTree tB2M tB2InvM tOrb tG b2M repsS
               | _, _, _ => false))))
    | _, _, _, _, _, _, _ => false
  | _, _, _, _, _, _, _, _, _ => false

def checkPermPreservesOrbRow (tOrb : PTree (PTree Nat)) (tPerm : PTree Nat) (pu : Nat) :
    Nat → List Nat → Bool
  | v, [] => Nat.beq v (nat_lit 121)
  | v, oid :: oids =>
    match ptreeLookupFast tPerm v, ptreeLookupFast tOrb pu with
    | some pv, some tOrbPu =>
      match ptreeLookupFast tOrbPu pv with
      | none => false
      | some oidP =>
        Bool.casesOn (Nat.beq oidP oid) false
          (forceNatK false (Nat.add v (nat_lit 1)) fun v1 =>
            checkPermPreservesOrbRow tOrb tPerm pu v1 oids)
    | _, _ => false

def checkPermPreservesOrbAll (tOrb : PTree (PTree Nat)) (tPerm : PTree Nat) :
    Nat → List (List Nat) → Bool
  | u, [] => Nat.beq u (nat_lit 121)
  | u, oRow :: oRows =>
    match ptreeLookupFast tPerm u with
    | none => false
    | some pu =>
      Bool.casesOn (checkPermPreservesOrbRow tOrb tPerm pu (nat_lit 0) oRow) false
        (forceNatK false (Nat.add u (nat_lit 1)) fun u1 =>
          checkPermPreservesOrbAll tOrb tPerm u1 oRows)

def checkAllPermsPreserveOrb (tOrb : PTree (PTree Nat)) (orbRows : List (List Nat)) :
    List (List Nat) → Bool
  | [] => true
  | perm :: perms =>
    match strictPTreeNat (PTree.ofList (nat_lit 8) perm) with
    | none => false
    | some tPerm =>
      Bool.casesOn (checkPermPreservesOrbAll tOrb tPerm (nat_lit 0) orbRows) false
        (checkAllPermsPreserveOrb tOrb orbRows perms)

def verifyAutPreservesOrbitsOn (opP apP : List Nat) : Bool :=
  match strictListNat opP, strictListNat apP with
  | some opS, some apS =>
    match unpackAllRows121 opS, unpackAllRows121 apS with
    | some orbRows0, some autPerms =>
      match expandStrictOrbitRows orbRows0 with
      | none => false
      | some orbRows =>
        match buildRowPTrees orbRows with
        | none => false
        | some orbTrees =>
          match strictPTree2 (PTree.ofList (nat_lit 8) orbTrees) with
          | none => false
          | some tOrb =>
            checkAllPermsPreserveOrb tOrb orbRows autPerms
    | _, _ => false
  | _, _ => false

def checkAutPerm13Rows : List Nat → List Nat → Bool
  | [], [] => true
  | low :: lows, row :: rows =>
    match unpackBytes (nat_lit 13) low, unpackBytes (nat_lit 121) row with
    | some l13, some r121 =>
      Bool.casesOn (checkPrefixEq l13 r121) false (checkAutPerm13Rows lows rows)
    | _, _ => false
  | _, _ => false

end TruthMines.Core.GroupTheory.SL3Kazhdan.Cert
end

/-! ### Unexposed Certificate Payload & Pure-Kernel Proofs (`public section` without `@[expose]`) -/

public section
set_option autoImplicit false
set_option Elab.async false

namespace TruthMines.Core.GroupTheory.SL3Kazhdan.Cert

open TruthMines.Core.Verification.PureKernelStream

def b2Packed : List Nat :=
  [nat_lit 12449310124363, nat_lit 12449310124395, nat_lit 12449310124331, nat_lit 12449310125387, nat_lit 12449310123339, nat_lit 12449310157131, nat_lit 12449310091595, nat_lit 12449343678795, nat_lit 12449276569931, nat_lit 12450383866187, nat_lit 12448236382539, nat_lit 12483669862731, nat_lit 12414950385995, nat_lit 11315472312651, nat_lit 11348724755787, nat_lit 11350872237387, nat_lit 11384124680523, nat_lit 12380590647627, nat_lit 12413876644171, nat_lit 12413876644203, nat_lit 12413876676939, nat_lit 12414917880139, nat_lit 12414950353227, nat_lit 12414950384971, nat_lit 12414950385003, nat_lit 12414950385963, nat_lit 12414950386027, nat_lit 12414950386987, nat_lit 12414950387019, nat_lit 12414950418763, nat_lit 12414982891851, nat_lit 12416024095051, nat_lit 12416024127787, nat_lit 12416024127819, nat_lit 12447162640715, nat_lit 12448202828107, nat_lit 12448202860875, nat_lit 12448236349771, nat_lit 12448236381516, nat_lit 12448236382507, nat_lit 12448236382571, nat_lit 12448236383562, nat_lit 12448236415307, nat_lit 12448269904203, nat_lit 12448269936971] ++
  [nat_lit 12449243015499, nat_lit 12449276537163, nat_lit 12449276538187, nat_lit 12449276568907, nat_lit 12449276568939, nat_lit 12449276569899, nat_lit 12449276569963, nat_lit 12449276570923, nat_lit 12449276570955, nat_lit 12449276601675, nat_lit 12449276602699, nat_lit 12449309043051, nat_lit 12449309108523, nat_lit 12449310058827, nat_lit 12449310090571, nat_lit 12449310091564, nat_lit 12449310091626, nat_lit 12449310092619, nat_lit 12449310122315, nat_lit 12449310123307, nat_lit 12449310123371, nat_lit 12449310124299, nat_lit 12449310124427, nat_lit 12449310125355, nat_lit 12449310125419, nat_lit 12449310126411, nat_lit 12449310156107, nat_lit 12449310157098, nat_lit 12449310157164, nat_lit 12449310158155, nat_lit 12449310189899, nat_lit 12449311140139, nat_lit 12449311205739, nat_lit 12449343645003, nat_lit 12449343646027, nat_lit 12449343677739, nat_lit 12449343677771, nat_lit 12449343678763, nat_lit 12449343678827, nat_lit 12449343679819, nat_lit 12449343679851, nat_lit 12449343711563, nat_lit 12449343712587, nat_lit 12449377233227, nat_lit 12450350278987] ++
  [nat_lit 12450350311755, nat_lit 12450383833419, nat_lit 12450383865162, nat_lit 12450383866155, nat_lit 12450383866219, nat_lit 12450383867212, nat_lit 12450383898955, nat_lit 12450417420619, nat_lit 12450417453387, nat_lit 12451457608011, nat_lit 12482596088139, nat_lit 12482596120875, nat_lit 12482596120907, nat_lit 12483635259723, nat_lit 12483669829963, nat_lit 12483669861675, nat_lit 12483669861707, nat_lit 12483669862699, nat_lit 12483669862763, nat_lit 12483669863755, nat_lit 12483669863787, nat_lit 12483669895499, nat_lit 12483704465739, nat_lit 12484743604555, nat_lit 12484743604587, nat_lit 12484743637323, nat_lit 12518029601099, nat_lit 13514428459339, nat_lit 13547748009291, nat_lit 13549895494987, nat_lit 13583215044939]

def b2InvPacked : List Nat :=
  [nat_lit 12449310124363, nat_lit 12449310124331, nat_lit 12449310124395, nat_lit 12449310123339, nat_lit 12449310125387, nat_lit 12449310091595, nat_lit 12449310157131, nat_lit 12449276569931, nat_lit 12449343678795, nat_lit 12448236382539, nat_lit 12450383866187, nat_lit 12414950385995, nat_lit 12483669862731, nat_lit 12483635259723, nat_lit 12450383865162, nat_lit 12448236383562, nat_lit 12414982891851, nat_lit 12518029601099, nat_lit 12484743604555, nat_lit 12450383866155, nat_lit 12483669829963, nat_lit 13583215044939, nat_lit 12484743637323, nat_lit 12483669863787, nat_lit 12483669863755, nat_lit 12483669862763, nat_lit 12483669862699, nat_lit 12483669861707, nat_lit 12483669861675, nat_lit 12482596088139, nat_lit 11384124680523, nat_lit 12483669895499, nat_lit 12448236382571, nat_lit 12482596120907, nat_lit 12451457608011, nat_lit 12450417453387, nat_lit 12450417420619, nat_lit 12450383898955, nat_lit 13549895494987, nat_lit 12484743604587, nat_lit 12416024127787, nat_lit 11350872237387, nat_lit 12450383833419, nat_lit 12450350311755, nat_lit 12450350278987] ++
  [nat_lit 12449377233227, nat_lit 12449343711563, nat_lit 12449310156107, nat_lit 12449343679819, nat_lit 12449343678763, nat_lit 12449343679851, nat_lit 12449343677739, nat_lit 12449343678827, nat_lit 12449343677771, nat_lit 12449310092619, nat_lit 12449343646027, nat_lit 12449310157098, nat_lit 12449310091626, nat_lit 12449310189899, nat_lit 12449343712587, nat_lit 12449311205739, nat_lit 12449309108523, nat_lit 12449276601675, nat_lit 12449310126411, nat_lit 12449310125419, nat_lit 12449310125355, nat_lit 12449310124427, nat_lit 12449310124299, nat_lit 12449310123371, nat_lit 12449310123307, nat_lit 12449310122315, nat_lit 12449276538187, nat_lit 12449309043051, nat_lit 12449311140139, nat_lit 12449343645003, nat_lit 12449310058827, nat_lit 12449310157164, nat_lit 12449310091564, nat_lit 12449310158155, nat_lit 12449276602699, nat_lit 12449276569963, nat_lit 12449276570955, nat_lit 12449276568939, nat_lit 12449276570923, nat_lit 12449276568907, nat_lit 12449276569899, nat_lit 12449276537163, nat_lit 12449310090571, nat_lit 12449243015499, nat_lit 12448269936971] ++
  [nat_lit 12448269904203, nat_lit 12448236415307, nat_lit 11348724755787, nat_lit 12413876644203, nat_lit 12482596120875, nat_lit 13547748009291, nat_lit 12448236349771, nat_lit 12448202860875, nat_lit 12448202828107, nat_lit 12447162640715, nat_lit 12414950418763, nat_lit 12450383866219, nat_lit 12416024127819, nat_lit 11315472312651, nat_lit 12413876676939, nat_lit 12414950387019, nat_lit 12414950386987, nat_lit 12414950386027, nat_lit 12414950385963, nat_lit 12414950385003, nat_lit 12414950384971, nat_lit 12416024095051, nat_lit 13514428459339, nat_lit 12413876644171, nat_lit 12448236382507, nat_lit 12414950353227, nat_lit 12380590647627, nat_lit 12483704465739, nat_lit 12450383867212, nat_lit 12448236381516, nat_lit 12414917880139]

def b2FactorCode : List Nat :=
  [nat_lit 0, nat_lit 1, nat_lit 2, nat_lit 3, nat_lit 4, nat_lit 5, nat_lit 6, nat_lit 7, nat_lit 8, nat_lit 9, nat_lit 10, nat_lit 11, nat_lit 12, nat_lit 124, nat_lit 58, nat_lit 73, nat_lit 139, nat_lit 204, nat_lit 202, nat_lit 26, nat_lit 92, nat_lit 200, nat_lit 198, nat_lit 76, nat_lit 196, nat_lit 194, nat_lit 193, nat_lit 195, nat_lit 60, nat_lit 197, nat_lit 199, nat_lit 108, nat_lit 41, nat_lit 201, nat_lit 170, nat_lit 138, nat_lit 168, nat_lit 166, nat_lit 164, nat_lit 162, nat_lit 161, nat_lit 163, nat_lit 165, nat_lit 167, nat_lit 122] ++
  [nat_lit 136, nat_lit 134, nat_lit 54, nat_lit 132, nat_lit 129, nat_lit 40, nat_lit 24, nat_lit 130, nat_lit 131, nat_lit 69, nat_lit 133, nat_lit 22, nat_lit 37, nat_lit 102, nat_lit 100, nat_lit 98, nat_lit 97, nat_lit 99, nat_lit 68, nat_lit 66, nat_lit 65, nat_lit 34, nat_lit 17, nat_lit 50, nat_lit 49, nat_lit 51, nat_lit 84, nat_lit 82, nat_lit 81, nat_lit 83, nat_lit 85, nat_lit 38, nat_lit 21, nat_lit 70, nat_lit 118, nat_lit 114, nat_lit 116, nat_lit 39, nat_lit 23, nat_lit 115, nat_lit 113, nat_lit 117, nat_lit 53, nat_lit 119, nat_lit 152] ++
  [nat_lit 137, nat_lit 150, nat_lit 148, nat_lit 146, nat_lit 145, nat_lit 147, nat_lit 149, nat_lit 121, nat_lit 151, nat_lit 153, nat_lit 107, nat_lit 42, nat_lit 186, nat_lit 184, nat_lit 182, nat_lit 180, nat_lit 75, nat_lit 178, nat_lit 177, nat_lit 59, nat_lit 179, nat_lit 181, nat_lit 183, nat_lit 185, nat_lit 25, nat_lit 91, nat_lit 187, nat_lit 140, nat_lit 74, nat_lit 57, nat_lit 123]

def b2SortedKeys : List Nat :=
  [nat_lit 11315472312651, nat_lit 11348724755787, nat_lit 11350872237387, nat_lit 11384124680523, nat_lit 12380590647627, nat_lit 12413876644171, nat_lit 12413876644203, nat_lit 12413876676939, nat_lit 12414917880139, nat_lit 12414950353227, nat_lit 12414950384971, nat_lit 12414950385003, nat_lit 12414950385963, nat_lit 12414950385995, nat_lit 12414950386027, nat_lit 12414950386987, nat_lit 12414950387019, nat_lit 12414950418763, nat_lit 12414982891851, nat_lit 12416024095051, nat_lit 12416024127787, nat_lit 12416024127819, nat_lit 12447162640715, nat_lit 12448202828107, nat_lit 12448202860875, nat_lit 12448236349771, nat_lit 12448236381516, nat_lit 12448236382507, nat_lit 12448236382539, nat_lit 12448236382571, nat_lit 12448236383562, nat_lit 12448236415307, nat_lit 12448269904203, nat_lit 12448269936971, nat_lit 12449243015499, nat_lit 12449276537163, nat_lit 12449276538187, nat_lit 12449276568907, nat_lit 12449276568939, nat_lit 12449276569899, nat_lit 12449276569931, nat_lit 12449276569963, nat_lit 12449276570923, nat_lit 12449276570955, nat_lit 12449276601675] ++
  [nat_lit 12449276602699, nat_lit 12449309043051, nat_lit 12449309108523, nat_lit 12449310058827, nat_lit 12449310090571, nat_lit 12449310091564, nat_lit 12449310091595, nat_lit 12449310091626, nat_lit 12449310092619, nat_lit 12449310122315, nat_lit 12449310123307, nat_lit 12449310123339, nat_lit 12449310123371, nat_lit 12449310124299, nat_lit 12449310124331, nat_lit 12449310124363, nat_lit 12449310124395, nat_lit 12449310124427, nat_lit 12449310125355, nat_lit 12449310125387, nat_lit 12449310125419, nat_lit 12449310126411, nat_lit 12449310156107, nat_lit 12449310157098, nat_lit 12449310157131, nat_lit 12449310157164, nat_lit 12449310158155, nat_lit 12449310189899, nat_lit 12449311140139, nat_lit 12449311205739, nat_lit 12449343645003, nat_lit 12449343646027, nat_lit 12449343677739, nat_lit 12449343677771, nat_lit 12449343678763, nat_lit 12449343678795, nat_lit 12449343678827, nat_lit 12449343679819, nat_lit 12449343679851, nat_lit 12449343711563, nat_lit 12449343712587, nat_lit 12449377233227, nat_lit 12450350278987, nat_lit 12450350311755, nat_lit 12450383833419] ++
  [nat_lit 12450383865162, nat_lit 12450383866155, nat_lit 12450383866187, nat_lit 12450383866219, nat_lit 12450383867212, nat_lit 12450383898955, nat_lit 12450417420619, nat_lit 12450417453387, nat_lit 12451457608011, nat_lit 12482596088139, nat_lit 12482596120875, nat_lit 12482596120907, nat_lit 12483635259723, nat_lit 12483669829963, nat_lit 12483669861675, nat_lit 12483669861707, nat_lit 12483669862699, nat_lit 12483669862731, nat_lit 12483669862763, nat_lit 12483669863755, nat_lit 12483669863787, nat_lit 12483669895499, nat_lit 12483704465739, nat_lit 12484743604555, nat_lit 12484743604587, nat_lit 12484743637323, nat_lit 12518029601099, nat_lit 13514428459339, nat_lit 13547748009291, nat_lit 13549895494987, nat_lit 13583215044939]

def b2SortedIdx : List Nat :=
  [nat_lit 13, nat_lit 14, nat_lit 15, nat_lit 16, nat_lit 17, nat_lit 18, nat_lit 19, nat_lit 20, nat_lit 21, nat_lit 22, nat_lit 23, nat_lit 24, nat_lit 25, nat_lit 12, nat_lit 26, nat_lit 27, nat_lit 28, nat_lit 29, nat_lit 30, nat_lit 31, nat_lit 32, nat_lit 33, nat_lit 34, nat_lit 35, nat_lit 36, nat_lit 37, nat_lit 38, nat_lit 39, nat_lit 10, nat_lit 40, nat_lit 41, nat_lit 42, nat_lit 43, nat_lit 44, nat_lit 45, nat_lit 46, nat_lit 47, nat_lit 48, nat_lit 49, nat_lit 50, nat_lit 8, nat_lit 51, nat_lit 52, nat_lit 53, nat_lit 54] ++
  [nat_lit 55, nat_lit 56, nat_lit 57, nat_lit 58, nat_lit 59, nat_lit 60, nat_lit 6, nat_lit 61, nat_lit 62, nat_lit 63, nat_lit 64, nat_lit 4, nat_lit 65, nat_lit 66, nat_lit 2, nat_lit 0, nat_lit 1, nat_lit 67, nat_lit 68, nat_lit 3, nat_lit 69, nat_lit 70, nat_lit 71, nat_lit 72, nat_lit 5, nat_lit 73, nat_lit 74, nat_lit 75, nat_lit 76, nat_lit 77, nat_lit 78, nat_lit 79, nat_lit 80, nat_lit 81, nat_lit 82, nat_lit 7, nat_lit 83, nat_lit 84, nat_lit 85, nat_lit 86, nat_lit 87, nat_lit 88, nat_lit 89, nat_lit 90, nat_lit 91] ++
  [nat_lit 92, nat_lit 93, nat_lit 9, nat_lit 94, nat_lit 95, nat_lit 96, nat_lit 97, nat_lit 98, nat_lit 99, nat_lit 100, nat_lit 101, nat_lit 102, nat_lit 103, nat_lit 104, nat_lit 105, nat_lit 106, nat_lit 107, nat_lit 11, nat_lit 108, nat_lit 109, nat_lit 110, nat_lit 111, nat_lit 112, nat_lit 113, nat_lit 114, nat_lit 115, nat_lit 116, nat_lit 117, nat_lit 118, nat_lit 119, nat_lit 120]

def b2RhsShifted : List Nat :=
  [nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 54416, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 54416, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 54416, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192] ++
  [nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 54416, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 54416, nat_lit 266384, nat_lit 258192, nat_lit 54416, nat_lit 1515664, nat_lit 54416, nat_lit 258192, nat_lit 266384, nat_lit 54416, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 54416, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 54416, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384] ++
  [nat_lit 258192, nat_lit 258192, nat_lit 54416, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 54416, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 266384, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192, nat_lit 258192]

def autPermsPacked : List Nat :=
  [nat_lit 1164277950165104635400143216293630177495940847414098024963843017677491151454335491380870565498927063709795224508496313161645244419110664937014490083106846940364964023972461821459448277250599875625231102596019042692755142840185177207247897298025261272415631429693802818939850825329514763388160, nat_lit 754655920810059795357863718903723676578910398255913717044094138733498883238772167660381025087338757530140602981518595461561635363180874406555023714083526218508059788404560898299174427203239242051018087685260740584886333988800113299123341363871842253423842284974778964247114492502864210561280, nat_lit 1173947425771754846594708660653195990002063287835902384604751629827115775304372743685035682573994084895143765729214271884985747205827432684593137463361297776745955159841762063386555930031866470249346497883468407711444092885985102680843341315559398576924049877988456721804301283551092295139840, nat_lit 206112356108138015760705181916614055703677676420167070558531494333686654684007964798123270572041487447770564680518726784761787225424745018612411526075186464555273831393726071915504842554225528454986816467904602394943863672889125454943614035205812961998807928440103929846601738759916050777600]

def orbitRepsPacked : List Nat :=
  [nat_lit 0, nat_lit 128, nat_lit 1664, nat_lit 2176, nat_lit 2304, nat_lit 2432, nat_lit 2688, nat_lit 129, nat_lit 257, nat_lit 385, nat_lit 641, nat_lit 769, nat_lit 897, nat_lit 1665, nat_lit 1793, nat_lit 2177, nat_lit 2305, nat_lit 2433, nat_lit 2561, nat_lit 2689, nat_lit 2817, nat_lit 2945, nat_lit 3073, nat_lit 3201, nat_lit 3329, nat_lit 3713, nat_lit 3969, nat_lit 4097, nat_lit 4225, nat_lit 4353, nat_lit 4481, nat_lit 4609, nat_lit 4737, nat_lit 4865, nat_lit 4993, nat_lit 5121, nat_lit 5377, nat_lit 7169, nat_lit 7297, nat_lit 7425, nat_lit 7681, nat_lit 7809, nat_lit 8449, nat_lit 8577, nat_lit 9217] ++
  [nat_lit 9345, nat_lit 9601, nat_lit 9729, nat_lit 9857, nat_lit 1677, nat_lit 1805, nat_lit 2061, nat_lit 2189, nat_lit 2317, nat_lit 2445, nat_lit 2573, nat_lit 2701, nat_lit 2829, nat_lit 3853, nat_lit 4365, nat_lit 4493, nat_lit 4621, nat_lit 4749, nat_lit 4877, nat_lit 5133, nat_lit 5261, nat_lit 5389, nat_lit 5517, nat_lit 5645, nat_lit 5773, nat_lit 5901, nat_lit 6029, nat_lit 7437, nat_lit 7693, nat_lit 7949, nat_lit 10125, nat_lit 11277, nat_lit 12813, nat_lit 13069, nat_lit 13197, nat_lit 13325, nat_lit 14349, nat_lit 14861, nat_lit 14989, nat_lit 15373, nat_lit 2193, nat_lit 2321, nat_lit 2449, nat_lit 2577, nat_lit 2705] ++
  [nat_lit 2833, nat_lit 4369, nat_lit 4497, nat_lit 4625, nat_lit 4753, nat_lit 4881, nat_lit 5137, nat_lit 5393, nat_lit 5521, nat_lit 5649, nat_lit 5777, nat_lit 5905, nat_lit 6033, nat_lit 7441, nat_lit 7697, nat_lit 7953, nat_lit 10129, nat_lit 11281, nat_lit 12817, nat_lit 13073, nat_lit 13329, nat_lit 14353, nat_lit 14865, nat_lit 14993, nat_lit 15377, nat_lit 2322, nat_lit 2450, nat_lit 2706, nat_lit 2834, nat_lit 2962, nat_lit 3090, nat_lit 3218, nat_lit 3474, nat_lit 3602, nat_lit 3730, nat_lit 3986, nat_lit 4114, nat_lit 4242, nat_lit 5906, nat_lit 6034, nat_lit 6162, nat_lit 6290, nat_lit 6418, nat_lit 6546, nat_lit 6674] ++
  [nat_lit 6802, nat_lit 7058, nat_lit 7698, nat_lit 7954, nat_lit 8722, nat_lit 9362, nat_lit 9490, nat_lit 10770, nat_lit 10898, nat_lit 11410, nat_lit 11538, nat_lit 11666, nat_lit 11922, nat_lit 12050, nat_lit 12178, nat_lit 12306, nat_lit 12434, nat_lit 12562, nat_lit 14482, nat_lit 14610, nat_lit 14994, nat_lit 15250, nat_lit 2451, nat_lit 2579, nat_lit 2707, nat_lit 2835, nat_lit 2963, nat_lit 3091, nat_lit 3475, nat_lit 3731, nat_lit 3987, nat_lit 4115, nat_lit 4499, nat_lit 4627, nat_lit 4883, nat_lit 5011, nat_lit 5139, nat_lit 5523, nat_lit 6035, nat_lit 6419, nat_lit 6547, nat_lit 6675, nat_lit 6931, nat_lit 7571, nat_lit 7699] ++
  [nat_lit 7955, nat_lit 9107, nat_lit 9363, nat_lit 9491, nat_lit 9747, nat_lit 9875, nat_lit 10003, nat_lit 10259, nat_lit 10515, nat_lit 11539, nat_lit 11923, nat_lit 12179, nat_lit 12435, nat_lit 12947, nat_lit 13331, nat_lit 13459, nat_lit 14355, nat_lit 14611, nat_lit 14739, nat_lit 14995, nat_lit 15123, nat_lit 15251, nat_lit 15379, nat_lit 2709, nat_lit 4885, nat_lit 7701, nat_lit 14357, nat_lit 14997, nat_lit 15381]

def orbitRowsPacked : List Nat :=
  [nat_lit 58701185567734661289865914140691227252470729127726299186644563264556364348201154963675326892184088672047824609179946464809804148019204681796293144159999588581200769582567043676377641788986231672704437591544833671085652614286836313262322029046806946346243244742490373334642744932122753040640, nat_lit 322321491935382253335447355757401556390278441471956184246812524818568830254750353592076937903641289158088378409668205469092715931912275460646426076261429893717594068172981850775365544182418327452328214074098408680718196140534234485186027891099469300906266668503182309947462574556116368754433, nat_lit 322321491935453507673145608442545240375258141459644532310376214861992502954290887786137168977201384993025486317392859546710536129411309284766578393596462688536721033773337007050385010247376061547735287838458824950339657223639223620103078875594771657314310584350963024778813517470100433078273, nat_lit 186995212675737802925131646418741100179166925547829975187531957991108830074557249885455701364564430676883823266229675093191722639033972812905129052968504957794677954857235497228490085959891775291779862379472708542380914780231323626025653336395074630916959833204126740744155069630070343141633, nat_lit 186957293744562582493046307528982617313610410082406351713248495569537458751750497088621541007790702678671016313656032967160727929854139140291833726549258529365773842674859987523491468131680290089428629604825233929311267396173781989527187933498089724139485771891956573458922276289058758527233, nat_lit 186422116359086133911252067651028734961170652184842972862423566892521815519021817190016513296959756682508323056981231327379131247028588342122882633200353437781563655838882353166493195201589490773394974060745161716182584985557924431406063317239003381473406618813023308299457800011169017825793, nat_lit 186422116359175045627258753486222168631045361050623698914110831376057697427648647204479162245879832149689266600420677591715573530386545781451021358697123840062115226835238732440439797647974499998711291646715092672671364107199232648079125967131158113547609046363681964181661970042940740471553, nat_lit 468501210308907728140165678512177528921272648934423329536871156147525211618880148330434664140374495589182699127493964190205626193826930682149035141608219645491103754437108983744325610196634657518177134576757205173890138999828057201800983655845826422527538666964531848154773216967527758564353, nat_lit 458755896862446303073551652807758583850501240820262616527788125154989028793655752630558743200098898033470305660668490570158042867253303428319228849338511973862704673948518916327978076477540244187973502259556137613089090223624252823204784005161905002705777651756882834811364030345962312174593, nat_lit 323314373125208946615845583590439863040616928363934555569491858993134506330346061164188411820690173573081552694414681097000817878999974938572010864499379566641695101763619142390409332442643429398799386587061180140715270043534549872168686382751007165069679120896843352647733463802324575849473, nat_lit 323124778469369131206326579958374473471305209429672111605444794882063606877256496571912383568219134766240183903202787854689250810475871701375759820229724293175954707349835510928731037928886558151298143470569304177030698172604950811137928854443574975879185015922775180628770923418786357578753, nat_lit 439800292885597474816985501775274697019868288071834131642999535215608101503218287623088770957848984025200620741363534439874445998747881954190442513645195368818931872870194307606133295883361566381578549179607990772841907846624386684085507339816543581408911556648003901836403631497254214895873, nat_lit 391073725730649472982483446685970518152078288917450532453614023524927139063115395320017412601804925510604191339087666127848435707301734083412813709304193067314001947924144145801912809798038357689460736285355696845759482394684353621248612320772234744828457682439853261495302729348278737504513, nat_lit 821396217778214756687620866215955664946156533133455313249089818902594628920976337075972529102024611268002699318110450977248135475290920148196059802142305332872365955410077076594221988395546999158445746262301026411727690402082359667646113064329506838461424479083932223027973617739681862847746, nat_lit 714617988770188838708109353875490986864232560960979761987284765562135724076987720283683500033150494551128648609210687393936666407193377605055726992278275365839805585261058740633238673397944772105355045794858432899509801956324842293205815648089953927936515290045169726648622484142444298243586, nat_lit 714580069838933257053510138935939503676818338288763991376060991893259952759538954829460723586898246665706597181873375252834596877238351538185674894918594215706208552939873841432647411407147268794008934603546325844953424648968301165966681440142628762761640621800032736723206412864601180737026, nat_lit 811650904279415162995326876699894346264855574151632341346379972109328825092986225213417793770133568019752805546434267706584900121395114553971526780261743965040595620198591400501114149499307121529646029071751432713524574524811102778157625547095395683800311979059125821278219289221039295106306, nat_lit 1114940361985524481882537783372033889861907555840001874692447166234374266456207876693286020102478933199132310883574532919263413057077410631426020669169285084424632575680785196151898386154884831052596005638692386097552017455551474398262434328237819663563722166741426475053163694199031806758659, nat_lit 1526230675549097162668223737570477330855685142259589277308330185163504031898385102040444084181712814888606547671613694991591569586090100127488072131001411404420242950218650264352913754410476305340498932982678195704094737758120219647112715860783929114611808264417191352147127640387820906614788, nat_lit 1976234880657149165021726547477296383956631251600643748291647447762093687334356902904973235958503878724084178961910286647843195269403248341076891931293669518346603772116431937418421012752268113800777306560900148053482111376045528203267600564142262857115735464647404333747716101953796209053957, nat_lit 1966527486185000593398435671915169918467584882630061432668221455435958929861947442968512298159567002316250670370981501619595847500744626731920433845939609670262678781549172639554891103355294531994076632083803654728586592178649762408175254360791117022180094268758473610653885938228256204001797, nat_lit 2034859783446332399908910686900836482295949942554046674848424961085926398210542416935600802554234933692903625446286349506291266840800378966336094627051842246206039716247992071022641438278375811520944327714454097571968125447812431042678522947113265121745552603548748739675108318284082851287814, nat_lit 1752130567483088808744140808993711019748288060062714819673282508816565572701512552314388290261348347158061091057520590065792731508597450343423488963704318711023756344854137724578368760287244307563699259573631998540889644599232981620366981554383401673333058603340822088125713715292894054126597, nat_lit 1965840186969857706614548722524141960885224054761221640308903087186590695273794114129169542633741356054497192079659230879873164592070887805305580178987602202336654605706630963168590607895346356821728666090080983492913051047559966581724905550571287611891699198015021910833524474695616766022917, nat_lit 1751707362470810872708632899561827424651784494229251866445357173666310040016643928997880968937633984231789888906220590332084897227172084083146308395527893982024959029052404258112586579943237198445297234892546518451639507314311108401053161320998942087409337069408016881563675311995334736287237, nat_lit 1525505159999424019074634783699904167062380856825280739474430958684328714042825439615118727502242628853008529551956747201430178414599826312940632918467765991016205822783611369910780851857817571499753415207904805720454681800988609860387136616771285309623677332780717534236357816015026403153668, nat_lit 1525618916792868593837994016752596716495769626879184952278308183255982473130871792861525147180537424343107248746771290629342122896918735136879390542819988643284392939022930345157985734876873871077043934429907601496526543270892216204927971210697678979510275654646060768456369617448004708931588, nat_lit 1750873145985253439668482954677637637578050671239976196756576435188410541303955526775506677709948369440992658590556934405219824661042268826793341991683783258243170193343105034668134988979566142691197249734075388060235521194201332743743231649044556614885422795731145720305659464465893897409797, nat_lit 1965878105900996260667518992646970994372820352761137400987737098299010360920568339139015085603264105559778409839167969421858411531819268171667745485539718774862026407117106524195327015331664994603291565486075998151330160609974046381754615661101689063707229192575749857761363088860336834811397, nat_lit 1752016810689411849709683174191483902766680355826659245615034513308943427147674431053815022752611585095722202292687331359631563649517362665922967543579273008761251586146292064242258360253246959844147543414730388725411761700985296533701404953518668425501305238797359163958806387637402345937157, nat_lit 548145260922165360193708665451821455951967633986078472886441877920512106525396172834945765261142397789088919793519621116062887930247734922047943751661775783143660246542155738822971338727383892684050831662867973767683178396752002228475542052599746022854616384497328678367518936074955057401346, nat_lit 1966413729391226134015839894597615163090450563960437024171743950902929190226128694878603936435064508004178817436044068447965706583617913884760619435473242821692251129765112030667852549510444268054612163324937471691210632021110344317893324324499123703381464165166194929289719515937954793134597, nat_lit 1976196961725690349864197486408278880603181783276233910374160504992796142392235823066739057457863859828845031660500981457552720082514140731665041480855965151302302662508793486751293729712504756133950771605683155185858645800286765804794436754668140417405164113596834403274633695034335338502917, nat_lit 1526192756617681798915896986835034082508639440103321850811777353953951088742388429166692249725763006336197787908676999422305712809854951084366070005305591555130738547406315924867478903443261944019502788309609295753560231890186876629823365948903155579832115010311258674835921782366545411841028, nat_lit 1017869231239763507990779301412559332883187941377834238541183106906480172910782298510166846653660438796138874931402373974552216249407013012436463592526468545749357275995524050942612195300169909290736938538431683633362429004752636843612003541470355842230284870012001880541993285050988159114499, nat_lit 1800819220326596859767042842117052137905331970512614696496826028369057360820724533165957388911442717073281233570598029080047558458554058092478565941367134532646585147990810752814118168357519461493559716545591688115461207817901335381570165773431845410910555554295446784086972557383554383683077, nat_lit 1868196244556706903713622424929220536317667448633844737391152783086705360873496804785734664331867746006599751866066214874605203809668906220816762175004757003743358705418037593099785906268776030117485594985836017052743819891109614320488445256224767212760404762613386306607442598869798798368517, nat_lit 1341069700592217241222655908932128889671432248487591216422945139812209182955816385918614980668478056177058920859718073624131243744783834784878896024722465566516199473283243389754234935998154392318706190680484464422147423999437671821609922126087337221365769005122730030019795712799785466732548, nat_lit 2005738340516093251917926999888145393549423981863207411708479291485419458082191389483853786034218770773404305038385870209814297700771370111679564758505271996163535799465524913227105664957388620795937498182318635405151292683020971678635722846297903035362303406930238112909658814238331422974214, nat_lit 1975394716103823521042531543984167362945388647055032149625937528928752105104187032231231029492587310503168342266780028308555967591204922089225600885296219399572031150723066488357403193616776488851531739665813617731610208153340986594124775229286913217980766405303036937477179026416306246328837, nat_lit 1946158775791507212210213815454549281058214626303591433272176501609840830831296815534945605982724014946631962097882466600424769502899768665734852621198940825093631752770817970701283920865911050122730932698579139638266780592926067899658881544436633081972760749437337807706296546595557259485957, nat_lit 616098651753709067394326611603291614083521565007145517349433029879860232598824178576938793988994589639287161743447798000246940357848110938885779335391490718139023083212769986448978540092842737646988390136090999590615303021684245516017073236800183310130529248123149108346944949076740264496386, nat_lit 1370305640876808212284748457049497781120001602870446019305913881670513922089066793541148507776484959191904697653044951033983652003796654408702567664056886787702508859616340434326747135713548479954017138232232255755545872322800031985427521918204895654091726586969810752043739359202873639445508, nat_lit 1653799349073897448237062128064308845796882648212172487862304669040429677328954319867748913618990952095673448849303502622328251920182696747995116719692592151064677577336285390837009419114876211619853410165260251419519946119122554921639909505413213273311206625696074221372339561602213675474437, nat_lit 1810564533740981820815443295645024163674183140224575649362850143171084424073394862596242929895458795483895102866148054392655898661656693706803992470954728638053382863368323039286004766323602689898245688232197743199978839797354779452454165413931934577955019556235464354988017262963692947775237] ++
  [nat_lit 1085360458988176695852440160048355574110634379327311268642206749845407453322211585265987882146550161217744363071138181975073226321221446513275257521076636555187854876349803049737122444618059393391710388821708274509465060680245961225117135781264674905779529774896546534411956400171916512271619, nat_lit 1457401696633417041376933890692365197612960177266121443566098695784238157080495784577752201046441813284098519634285275290009012687341821506020505044282087469536880816645365859019568581013525160804904816363541864920881826676755977774814517635973427815790825618228359235998757548736133063778308, nat_lit 1917151512021569604384594253511740343683317492154066085748291045189340642158416567104787866026344272661455497050805563731274696818296623305805965127523804072932811061786340846361908977094519417852454046638754887557828435261203156664075536372806901192654138078761226728153658983719351828943877, nat_lit 1457741331295189107962163125132179974970847806108032614056798191957415020724691915917903937068104375510699150197271009424122051751079011490389815800304699841948288835111526464252469139317036703098614801442920108666512199804767730151538315522952451797386370756544238454933116732654147192495108, nat_lit 1800622785392915344604635021105370895911573638294702066404626004615736458644961022420111156286786771109622430045484748900245867040881391199117500058291964538841270315067982116380770729516515607585116784820372542374686522913023430919788870258937589323638661027094525889415509336211556002833157, nat_lit 1868839974176538025870680003163871985271688578170652432153831721359661095282248977326677231005551166427752649500280694824240527018779984001511183484495457626857385517625095161735603875916005444158232660933357835796554720906094702266419668883557670144612530082453577441112484670569480274909957, nat_lit 1867436973723415377801033127236434993212464688360126408071293911140496545494769132087131602680654888836216243141777507715610506592422252754874387936468709944632411722315880908258921806702679866334765219793949492989562233225314226268978686594430432472129031725377865523153075257635584291311877, nat_lit 1799219784939651850677151200231499021268091913473788228460052069176426102821228274551102180361948393259358432602592283025040039898808195664810838336832765389664715068806969147512907977922660864989807343385421543142765574376651021101594809844181954104285951515822546070506363849450953963151877, nat_lit 1456527925497897652859074253597947374215722833439956049762458645657505851218995222644893107325175894030470341200981907411853967722651364534503898017657401733749426333196494347691764758853071172187295937948217901200028366294266234093549426746342764744309218520586203886237309792694768911519748, nat_lit 1917113593090367968887790105593001112275401355134756475915193232469035252723720628547726141082440223740602443664492898165237396520855979525412209772760764917939507334997113740242002056300616082888976171854270840422875136691251599521101084695890845733923343592781740437539110698326067357423877, nat_lit 1457287939839652280027963957748831644626847091468910290525983066284943474446989205216978749306270878037137409752999474255410828322179637419777357372894949116516637852702677964760505669762562096492905275213268770995196413791446188448818321472865037867269807414607143557877258858552070145844228, nat_lit 616744611898831827975155918203597904091584434613419318251097671042132610325466278663887010513731694732588892413957632224062486440370571904022043670645887769646170272615724628614005232583258519866477930702119442770489787793623357130198950289038259933528211594026272646648127630379192865400066, nat_lit 616744611898627694292062672897935737635350928491102594646794669334729478041802288232659459489049398934117567500668254047667503021779625311392896100125401435338279038453887482296776579311385248117981354073482126674025813748719863049636679706987689496306520660612938435280528321963245485499906, nat_lit 929779385292933620879690445873383311031971824733230020826046194167742427850293647637612343269490795809423980238129914958044900616991249608593872224832643953525009548375572120566076038277994179318565268274559580856591891703886378769100615774221585466450967415950303115226800721691111733470979, nat_lit 1917377687293455227733072708034824903057300541854499575228275448187878581669877580617450100218135861955619015325964094501922560794358312455814583621113364061900957654688066421923382696064588670728763215009309333817663584502224547277668228778432850541872544586056302805461816512838563024476677, nat_lit 1995878525642188776444977230467462961277978474643784719000265674749802525938306575403839637667041142276783836270865610771722004771322263227324037181926296609883082931117650927072222847041549358992375470840664152061224083952795117255725440998362625198848240117720157010792438115676935800301574, nat_lit 713815594446338079111493683187862427246692118053292082496287792227884225166591936285695387547553090831421757071179991883972124050480796899896937926296620381356019067336678062333557535150021595383552204508934810129582951977821339812623276409377906850252110511186035068415854835316016458508546, nat_lit 1555966873871109301184940452903039210409544026059143663435617774287050787300838092255974958488447394688281481335857894297399779680284972563957797337000329844095756862173776101290157117229091009585542760135200997646599440358753447424776116566426083823325909836112723313734727965863362616760837, nat_lit 930043628197525772967515102433974382059779562674957960418327320245676517802829914286849046698775208360011944010415111284926906152938771368677525100666261769146763992309421182315135838805834956852423344183331840917486922990882989676485443064786501293007035630633942322460734544337415214927619, nat_lit 1370033516782725421770552609541415506155834115822964542581885510581115439443519481753552767149367551323054782011555398761277147740104941859241825384566878742293352329127573031747802426180935710633604777973292704914573753081137675143247911490967566011528705368007742354467566248470893500569348, nat_lit 1340797576497849578879484703577291503371793620377510728265008582885457620580686837355637311347047148463039246606698788961309731173050350733289098084010065483351927395387724749029501582275596968444267620074734943178419588091578491579535275868442646004818747993047625034531968596417561937516548, nat_lit 1017143269585071311855625401666878507578366907052670483474089643879763162494276028601220653988551784004151242827880523267650463776907254401272095200901201603697250704802912904775515225777003285458044435158454788599424810856441089235794816553212817224078652705976024462071201443969822704216579, nat_lit 1017143269585008575823453588625350342262754657358489629300166111883634671600349942814087109738195738246200461509227248102357153796175943319159880875718754478842144715803616759080809268016713907672175884131938456375856189884603403464311901465944488715973526608806828562615190482392102342372099, nat_lit 1339584170700488151546102684079952359432838825507487999387929795697901416208076023600108422981984923985365040012651908366895656272988493448758308364374385522852665165386930484112559639942917064922764605680395358480267491935767614529732475259503601355150627192594129279267673724585348089517828, nat_lit 1368820110985300082734104032747885200339983999614065625650384537292114808229596366289630684630427482661850078724070899718859998274273312472770151463871931867016936961372239307921350065660525746802812052961973208443239236890731009437203823311087475749564418564703586414545659241443120133904388, nat_lit 929209411711842972947141010740079533583444170997894392554048534829521105871779090672380505068730520266697978984240951408832728199217587313199122289732599406428043417359623218126163701802346189376011236920347326076298747101499827438124570112008773522121795558802897423658293712342861455757059, nat_lit 1556801090356774375123356878756403969168854667188984700626143011201698367550197929676339865960273924321314197934705370873130356303059996679144815551789240247952557130640545391369508862599516239989970085600804900666776758801333506990429845328681126360679383365616651743074619880209218052690437, nat_lit 713815594446409782457302627182538698403512176497550085088402755694605228831255028273445792688287664525603696918201433712590619714481747734145075408021913969770613206708904146260750674298819000020609489720918358278530527165148047428566898043375740713754192229548263582256909945951719392881666, nat_lit 1995878525642197744029053665281338355400310328607935412656605355797526619005527044043862141014097411172308433019585831213879417089239620946503856893488160870486831844769150016408243232200385321859158563482900424948233518707833517236559201234843930544993093276126351753672785204036339656830214, nat_lit 1916543470807684002331918968058714180029248443954369653459739338801046622228376208563577416056721555836645364675274373956868787180038196356427799163689528703485131050927379279456279697171433262329463350023175613938872368027594180653827988066581160169423725700156105242162678933112197658317317, nat_lit 929779385292756111888536565689858769223588111069610035292327323421538793773298510668182508416550098703060811742172337437618680190724301093063429915423373059667662161788080049648964852272515580148770115639392436019550407429245327476177668627465879150430852886699636653936158532378964743630339, nat_lit 2005585623879441663323542533779870643430968083366164372830730977499529345437019379940532639591935699838795805844266890643416688865707912920924292203907392755695277817884116335166227236871658570113099457585961241386228577474381636225939512195327242538079955405435895686447111947237979661020934, nat_lit 2005585623879468288285962210791109125937985408446234891490802311703921655780725923302886100363081129598300176134627417264877895142528052893655474553536255904485078533139965883270719377530354382587765150373915513702819810213253830217348270812297311065706277495589584723496280689052437164535814, nat_lit 1556536996153934732742948230969975648875633297471009752306874105954779959379544376229477255183838645513770480887375608149591700629750412016310308016305697967202472513141031831435197195681377197910526512961339821317054964039119891349288951389188521005636647667756546508291855331709926478779397, nat_lit 1145437910051413445011945709320337840185528477646549472008089426695942807985266037170940349404645167068791077453272832253344665289294667057106265280344734159167190347280655546561994085707554352576012074336472655578072968551030409716550246172446919068016367754222112927942066616305948891029508, nat_lit 1810368098807566446947317479899978080087058395160123144375456898923068085993573772361573781477337336922919322703828626985433428617895659253510766311769717521298686575987101002409113397246396169224119434244947444348129721324285971229407523560380460704297091558272017266034660068934767408783877, nat_lit 1145891301506711241056127246805366853690445782124689775790986163597163555587629787324717966100602702547795140192632460362424463185099677178873352806830334943324761682234468145675437705430594333459055871254970355535464058803001861211701931959634388701070060405594902548923059235337159260770308, nat_lit 1653040078240277564197458543114557080108027196097615104287297219715178571950060187508960317399960544195497096811694316103866079398993424394269158309574277467510127024868053401136580402942804903023959347474204104817725950818026391490377212632049753303918407602863745174758303158238605841865477, nat_lit 1654443078693452977209125205267658894131525301653833113689242980423482301367239485054485068640440086480361275901152379520475836421722767451896930704860018612839765895144106436791298914707626340721044917238316665835331456259443267587429884998073086322358186505015010512274262137820181975208197, nat_lit 1144677895709384194488418994214785079458050517479854407150490711167320867756143245661981579851521984628943181018968889847248232058166993914541839966831323293311869067409474945364047956253158611572738783018560023408522003520227048040582460356007179084568241781554168488157592692790005146328068, nat_lit 1808965098354337611440205382279710134858696516243776722085601187755410218924119611452607793356128245362005669116651019513204917985517822170401084664338174052061051544935456639599825897319648509381965824207715952874036260265825073505386408236747907260026220704095941366379297635556120382808837, nat_lit 1145551666844699346267712504067955274223410307801590149379588813953518231878986615596937852277203014051389988293580460856093860470985655974939104756877996885193783737845749820217517173979385922943547341292252357555503881569098998153324674845007357855703370413857826676962803108853933794141188, nat_lit 1556574915084932652052983332921314358315179806991408403982836826164444916826441627918763183876958273640277517979692379297415896815893054908838601193566446945125050304306245571875950942795882838922120977611035892945594236811961788651472459869574277658886519374806770364148057730098887281350917, nat_lit 870963563500500798077437208678981876468148934185940662824145584193700649985917926193843704647289214631805241126167822770790633587559063215444531769646560112561437416617884227811726941499423445768139373860782108598067771677832095710743950375006799795699236693063216117852624034139458250808579, nat_lit 1868310001350205311571453176566857452450736602580720181443831019303395598911644340451215913757129735779836984086893573892205434404349702479011856851671278828472576833286333393360083701275666283807119945224845706922714689288931816514014670003750516239083715786668641415641553264872038227451397] ++
  [nat_lit 1800781301395128454364710083395511361220833860148614575925804432887769862811841095530321529414001088497127822540140599240301738930069814153519107965651649853285967534181979214199252609713123750166918636304562707715727453294010444434214401252456939775000925768940937137633521616706338079776517, nat_lit 1370267721945853982678889788751840053664458477967113691711650664601291759532574340269458177633941270261041117189538085964117710262722549769873989240670482685480800991441456649478159786563220693526747454765659690398386024944268615105784346855279282966421712708635136930261447777196803503693828, nat_lit 617046625032890452441315163801866037117978046844231362763920485096918254596011739921022527492816211161311723073923629670944283745479285496274719066981561479933884599206819400140917890932433858507633926011844632017071239686531285879368973928039604207233684857743422312167941272499776020876546, nat_lit 1946272532584996895245757482008461997426005432571775038061193712009008743973278082755473348792383169213549703364540489580425601259542557890102429559352699445478966095726399334540410330834748448949655345606347673016287592753408919727641182142303955682934792691375983804089521355111339623916037, nat_lit 1975508472897055511168591257206552907209613751723154624904274748348663142496710691880782426841922765703329064183342946917723925132294920294355164735463216559974185728061197908981208518594541747607081930390382798966945951555784711251004125408166586721415154111326033018866786352581305518138117, nat_lit 2005700421584598359907246736277678624810290177858066107979727751086857315504843933391695615981931760828285520979476222501640284016429167249726581090591410500453699897571950677033893268361327333483751954548702342385931007005878176611373439079663049873142746818245364295786212312302715974787334, nat_lit 1341031781660792910427180915333190277209491805789014980165124476360273270865782937283820523827199493259359985596596781530889134897476568870981343483736557555212111769105184767136715895758646022037351347001607782235495626089967699994187615993991872299826897767481974701226443934202228394435588, nat_lit 1810526614809788282205885994931029988301108512636532886370348582819793973697782224546513075983189298003701307343642868669098649570726710888283241426630431267646823351698383280719886124407071881248320553445698421324581284864933644377771113531139052725858574604596914965288344129280609435459077, nat_lit 1653913105867102848293424960730612121894713439472602552945938472993103175783315308858538491667345803803276873781641425541294285185574315143177520661625822743902516024842518185354117714849840159926679230232183028472035151836871355159780614666608483918906932720171694201218032120491753275793157, nat_lit 1017831312308516859162746097651514220224109564084599319050110003260706751915944925447939815602033659537732876903865072211802957710521121162022921315176082354736640756281068963755313205396935079911439080011373290819222328971859758931880225090088686362408424784007138204214148015189930079493379, nat_lit 1956782172709049819798783587262234590089886710308801405893820721016806891177235140264889667030770858705650759276186371707301923320914294296034279931346815490081584583537221640766887862903224744711928722152626057631672346282419780716767436878261318976273914516605761493488354794166748886211077, nat_lit 1946998940344832471421936175235542119751797665235258693394170475126458650708993736400276724336168344458396761440492236613769063932594332960733856306580950191711116749692575579085294389257393180872186649597465971844415148526331989136209826014037591336742630274740090369170116984741476317600517, nat_lit 1516485362066117956592346698407562574631893312675830110972427136686024662269491155033999493313483263684307868990671442961036263809143610992734467517764577147142292945019021935169099479363678981291268174698065122818540526517849492242025676458166426279824730796780326164363050115610611884760068, nat_lit 791778096701452178898832290792618846837532514548938688233131452437521204665706957689276459826447556690236844101287658568855199348771359836201864993818295722915131247508218636064858285799605553073226983844597026249918184191995476901877792223663192267545600083144715631035376307532628981845506, nat_lit 1781252750935633713971598740503709184858230937248096576557374622251222225798464704580370316144605177341071378557921726048250575241591639829804497842172213918585422769430677193508474978291062978981009865081795721006202054515995026271414771233116973870722914425160911229790077784921590583596037, nat_lit 1780943302716997318347010981760840734701736036020787878685879550021091298500932685410855281905087567006184253846056439755354998673697246591074099919891223348369101234456196726946920539081604468632539926945369822677559250759287615348405094197816155644930022784379872789245313689795632934819077, nat_lit 1956094873493720768987142891384212490565474865184987419745531528042360627799419957696866690219565130290452209256886309730325125847314892920332841812397763251588883674966241484038534949653569247187450339063688992659427453263537217190049755766126773191143569532058822593142296494504979616568837, nat_lit 1515873603309953230896767117766857377094488127686755763721027045674696184380484147945348529565271646776244185528468553967128297316091693687966719005436799805246246657119142207607512525685395428183851259466134236295539199256963267601696371775360247923360906828137713477620055705163607156725508, nat_lit 1515759846516418188577305188266549979255747971497345853917276340816503829484777182921066395974866099715044795632082324951224585105155816028009742603157341805451704976376183547600385163731574182035937952264180714064246074674936474057359097684152059013249155347296493816070471535627193814554628, nat_lit 1956132792424886986536589296132641182440428119044306153380024443802133093876764164275133838056647206218515916251322301119183228359948658669265205645847370755417471663618355503754341218869611903318141464302692761354751968564968984391667873171171622983526716316207357908578291915302588493731077, nat_lit 1780109086231305793910141826711754595116903427965836517922661906369792962658403635916916941962009521301527754622530976914297315742033687614342297597029540042984966344600617499720636215837591052645077330586681909861730943389627328643202598101066761145240547441956296187308097268479634078766597, nat_lit 1781366507729141266987982698023391787762797867171508127530560102475123704861177983933035110085535861844752153785189797497909233310417029059120524819149224542360888874754020127396094677391251224759021810702810812390164743199701734668165780659407550921519877388006594303208944067350961044330757, nat_lit 2025114469965683932350271188443754652008793615961302036009773132963515575006346460886956480171780217117453403247202940048318962603281216928844855805351136841293841207990056864803987071554960500159956075226324747117146112067328451896127985952767648943434820547798500110117058524850899073045254, nat_lit 1516447443134871655475088652720093189426547157352999695669488788318569412641039022973634249874682914079164483086673688215177106963116735442802183697695266230439805766850422847987714746402472327492330685556229505251155594561605866837368177978344938303703068750814478782154522306369321866891268, nat_lit 1946961021413603931820392166472653084240422184265920753747064261727322983059305997479945025623383109773435918082611947028380472738925289315346081338147233617438563285931634695876557029053046785767537259202144504457166760910834369263705379273778618797699139395268847355715868441809511346016517, nat_lit 1956668415915231946608540875480230333609558565395403103787039512256834281350651723853178420930291540556315606953392771791577745800029158025846018725698244086513980133984161508554587433390069789790927535117788809626458082141238225605376655547238207325560029350809532899033458067631390536110597, nat_lit 1105195048493549672909203056575108272111401571380914874199171774037521191572851299725100676337941484258433245678583658547492291637575153065409172338961800965120993903171930733330890162663532158477159643110899161687237828086201155944466560197892662841215799382636634469047787110265606464540419, nat_lit 2015330936772416468224821187681835845704681020563352432074171130567436910883565260163750469312821783537360007585300513939815492641120008213406766489998696893363825004941164968901791857224672729828221693163088670674092050200274717891654281416292776491773994348278956554584591820018681773105414, nat_lit 1995916295871824416001530627969716223442054661320738823859665692706895956665817236039403505522487544384457141626395975980617816123776901179934167749061907658557483690593319595863680810204022198936329334495464855904274426276721686504538920851047460023848314793605708002901771333024713435976454, nat_lit 1995802539078299240905297352005186716616653719557325085027388080976793054003513744543523074537785255708315401036752696622081481623251062918389199426272214063642635311886483464485805245122056600634242007611748034758779955290949265074164922014149931599922873671786029680982023788368454663475974, nat_lit 1986094996478536435558122592561851111686872770980292911877362654685220452979838950755995554769324240988122132602116557781876802664110715999951849927986718577048847275577857680156986185792008977954684660236508535098736798070905459329210941669935617217934833919040442970202722097035365962555654]

def stepDistRowsPacked : List Nat :=
  [nat_lit 107923086813444703955338685940123338739160921648174802759815885678620101769447326980980772017407479031849340236684560093634825940158900055017002564087233320489264587015184759175342286294868639681184410882469012622384862897378594980429193838702577904691974677204856757698147595821632126059781, nat_lit 264155335101422962754986341675810785822896848258389844859193476591123690953961699296353504096808951719992599904074193859657236927956971124427903200658828515562761096247977715024191843488603284737685389944592305937268203554708980887005498034079550872445183178767750440817003758807013726160140, nat_lit 185889476185042283326140743548896533892147562962361708085448138609965569502223689030263323325188224550514991364170620443729512654418703522050145343359939406998332806436843484857675162919727306350700882066358620387763691369064746785073582111459558921054906294556517726904563727610000320367124, nat_lit 234499006999850927003939061040851252149488810760966592072585385797291614913268479019976911980647984474419768337382037336910180876366717845457878594188148031575640401097643600321630325112060629171551089760850805644123429998032860388063738148600775591302381460051106011047102050098451741936668, nat_lit 322589002238463757714262881604698454595049596528823428408022788315753336294681059928875104268231978510049763807475982019079608235263108012245151049230699614689174647562897004886214725055671604852465606220180461436702735616243499830158383070068570608673290103197562623131158024254189265494308, nat_lit 186496179088257030422618346522283262604993120373067022754398110045932492138276355656247649003458233984851394030700702319640479385959227353228458966893295610688941680449484003855852459879811978224274026796361761777477867145799385068296355046284873285201448493052963185339675899121462336292884, nat_lit 107623617273235211642179687413783120105342423148589853871967960427257063650728231445151215127829700108272492053516791953416261437353854638269954662469851186134640783974197696106302925035257029079669598077055246556677446776784521336710966160036262378591106518393902699690499527694286785809172, nat_lit 88394387057769916476480361504646252514062447718972972239610304764996873978441297157332547875643178704446330363910451203138601409773144518620043878533224859714018279055118958634543702766769616462053861225768531866124353235103499713752848189742707253212729823582276768675363297346264526752788, nat_lit 166662634490362246212529851613012698509260630548617619453825198499614465695151675030250848893191834047849029222484600340039528058816580241608908847411549136250442297660271375520325373608910129059572151488402045477723064046114524180738060353682277007159758922700927528040623843809104127271708, nat_lit 244282537926673925273086048027736730929132085256754802408226415966563349066670484159201896557335860769722376815413407879437269460270073945468368433450446622922841650656789041911204215862914391664457395633561201999717808267345751171533198964438646756157932527754503018208557944258117678731548, nat_lit 244664706481811644096149732455985093782606740670375578069127763184304568627154799684140441250335212193819652681587125891733500742852888320189440964736473995076658433086443207530537049632823828779555990657048365321723041824613092945583253694925985637272761648235776499524826894312746948237604, nat_lit 166662634490433118081919822560389778506270223514315974783208081822463541609556010233941566837859730579426866047632183883728591412605045680827396834461152310787466765850055051128823441600626227330075472702319439345358754901987545314291364121031849922899417115566484498190416304992355971439388, nat_lit 186116385660030786018256301094363643170858752340797038041542269453138488994989920028345742958821788666854935077480305995205559919161207432369165689134875481121845068186772833094987939046502910127127464834213253785848068986024335701384158888013601048008092982875945895579561320381727129148188, nat_lit 50065334295467604762338819721191768112013467297993884320906498626639780651688624477582720966244675553501165408842145284033398598514013678930282558935580263780658128331414604933482623339592043012542556956434066912032675820917609144866051506838350157754364399177727652406304241370896476146700, nat_lit 263429229351107198734578905104124134241060811497195307728483930322497814379983428061736509348907118497965896025099217029276244924106653814362134797341755018683654074860875113370369965523861923976142427443243891688463229627870207591087085266792402913112862766701267664913551198750655488723988, nat_lit 185848875981068812462310278672893317362231738591444265575961593253302379593330982901637172107179433734021006394458566807437363480885386615749951601723342857439159090799045940519826464319424294467737799581207677245795397903454042234483095613450723326788791801020273439160940032399673501428764, nat_lit 234920580915461730773837408309038856725739530258389739896549831529151767495284703954651967953272636559149165898290665312732473574125966222293782155533824663372386026566288311901214873954525192096225927821538650659877756486895873552414958335035713623346784285434562024058350386192953651768356, nat_lit 50065334295467604762338819721191768112016040324517809805702208126762436488326421777232565532625889482412947151506048454195255051835831362341141224753508964031643915883605430152873585200087170198571625699883163483957786881130529540818840858334425336105783593462921554431012416867635729533964, nat_lit 78154042855097189175481335915297584242656986590418774400009058912567245698235834692813630950192656330075464267223694533284328022939834087237047887870322510164426709442934249177571946730962151953335295688166338339878220253306201528371081883576351048168369863119763251044596458822603638049804, nat_lit 48917654715798063938103137521846410412510848996144486444588880006262398205359210138486057759912360528694701630649848986307484890449296105363587885144646331413260340446950071088478704080906836744286350191368333813941246435380753327997311031418406750938788052213117518392700807953100855053324, nat_lit 78268247496266330596657347578824252469728333330031408375430792208367405035057605291069429472126564184959293743350866392761321232893472291178740797637746227155945399053575862705016940345334188078008777060315929464280911535099549092750969078579785995780327477628035443009367794350293194640404, nat_lit 49795440797148611123505877035401824200728828168319107714373703494205694232351236045703478004894409556919873432462152535120824842662436687688877227989653661217955877056516962750747317484126971525165666358017488153599282431134927638145116430629697585631769911997094147718935608394742637005836, nat_lit 264155335124051343403474490022075907403178364370428338406408020160784139808930440746201015018167761384016049597280967862303230504363749528005244507762505182793274081491724924852040187224270782773439316176318369047294934819884204590569267371077575039011415902055842001418071077551865404328996, nat_lit 342423582538632802132236734815075397772076262336873718557342132519160392019729300412645732235459499980074970774647053446330351144206531176313496775026609525781203336770239154034276192491527556537164046546814857189165655088356348004551307259076329267605668568099486389303502520557125549952044, nat_lit 244588273270405242997192733279913618083399051175948201989131646441791914677698204027653949453772925681088303562865398904737570947765192794233430035695977562851414305663133298429846187325717532260121227582092875229823687284794998107286573704352429176917271100876347708484642841047087618722852, nat_lit 342423582538632801996974753928595716847824421494012023029818610610993291580015408347336220965419412261478415150073900216423851743637034622505560503852067421252371498448772546025651019616698627992931615623236975067229544641194647890441819947422142623224801545526819682701556150191739494468652, nat_lit 342729317843791611451934819014594284833257635597778324505752236703729343091720617556738489380666603319757724288106935365210498724039893283158755684953926118347460052483087924805901877286014002199746093229433654065541478314387440515279446320716305395685256959514127264969846993586780814707756, nat_lit 244588273252253181126126045501616956729029252888285952263044058190523817503043590403123499021232378726543983506143828742662402896328422119040771887276568530037259848784858415207041037950030275107862930703943969452283546289969753796502046968005637101157007353163526196569812786876030718845988, nat_lit 342423582520489603572630528817920482834383401990286622646249721827928601083672749761389613623237994552124238849199430500700699234038243115659582152373956323555557127335541989790624760745558610758496991314436433136514952189012609759913856056596575336927006469726639048466694518748299033584684, nat_lit 185887087691316645645110793129966920997645687778672473581079533039282206788075882834724170972201422310696253286287112205364543375241773762744054920472912768462411144385060518277482167972005555091691525117925132665150191702260751041846129919715575071840741966295115728237891788243818681469980, nat_lit 107620029833652171550568821626545813445826953945085141610070130395143353448877542618793316026030354120356078738154818606660084633655105315698226277031563307789025594853436969968517801163966260915233228165388028058542943900287013859993066971723715222632887254449422658305937954301848904803348, nat_lit 176103556782645951602675083946748552293795623057838958600553034234507283158770433686956744617702930956229312021773190694998897989250403443906499061873483528041909565324764480542000574091235817960878008922079490164689637895869288425720416216079739474944330307267053814497907179850845559983132, nat_lit 97835309368294350392627129731093451967282620453545986852199145066284001904315467424490840313482015745802754513522575398032756019561366284024360851639540947545047706678341756902083710264167300958792665398817890897008169764743022890386857241034011947430795306457472422719867691579811311127572, nat_lit 176102362522191327948771429677006078592294584109024106447201643880753715756032926233982500121996990822583157315664621048185119362797427209643997612604878334558535174379066588639163629713472529116365787691537041645160843219985502937596664599343436660283541396943848489900748108893748815203348, nat_lit 263429229351107198734578905104124134241062153945816486242290387452999043073478256465335518679426062374318799535833073948379839724508691925560849592491818024879844107998526737651077615798845516230203213728932769837645991428583498221238314269766859210199405336711312297313144609324839064570900, nat_lit 342423582520480741343117238741486345598934142819245594951544704772665706553227937677397566305654938718367862320097053837540470917524199831357501950012811297544190097157446145445583164688667445023913652394323574033557368261862489053514747482032507843345974598062142569435628138284242361388076, nat_lit 254371804179075938121612933038621530332440547969746349365603944108591861651380449583995647594389834162173700618199182527314197759802752977133265998192641066906424052533554920182403836007771702210900194166949691589420819792504573439269635091206297251498821474226229767090145770860732991933476, nat_lit 264459876168755219771858333899014718019998184652414245649426928736057497078119243317185733713934896816199621560174778169778847813111538470264709104221697437481907049853097860830803299064094899218604353559302072046721547793222126117245793740481883090299780902095343259829614360356243982519332, nat_lit 263429225330435330816292968329282937127526918372316239175008948693216541187796123080261624015517968886582663512577209043025680148758484806851716321354925580013030917895475143753478987211613119840195536633279326184603784585905596028087416515516521649555070563270605847957558352221706146548756, nat_lit 342423582520489604654577720806027364678597902434971565895003741383083081383579564817532886753380988960108772451908448637779511562707983966601041551415647709869692226891352734155753234071716487315197454209638606915067787984175674851238854460184572408255155738444961848641779428789709938363436, nat_lit 264155335105898694035078329391342726473087328259630212440150425339106579686989936938735956246176510040650728189803622515281187323446320583723036784117182807920359586428257244946163058866339770592235153922251229009858664094173856013669536126892466727083101756678318895209027282237467438353444, nat_lit 185887092315616414508540984333372557213684462250541340523267127462747928581899589030534415873668471786401419835084885481477982350464703306513389896684196709354205971343823512228316294252717122099123652860553969099187347136728146389452422429254169525566219549470490047682019469228971598291996, nat_lit 342423582520480740125908066150303379823148014713682236690577608356277803315115140504240031942392158875154259167150366549696396068203974128402258564368675577533686939354926476991004259584372988083604614375323246490521276380744695980987588216154376613955105890597966846515484789747540021218348, nat_lit 244588273252253182208112454627192106413622055203025963131758905142241641958543177364327108427965911095291109595498840347437289168800360158496985819474585431608579728947339792879214748535831645342801770272676460545115963306462688476387596233048389603222979443965450043331259513664447082406948, nat_lit 342423582520480741343098674231410193502056664819288159307361476302740156793282186606677186360055420637330653344078879818812301298148132692355920299748473819707873720252095368628247135870799898464674528351133846790467397078384008191122762469671119926697350424574973051498565958226308929692716] ++
  [nat_lit 157263794835494273487523185924042634145868304835719786346781161487266414567481705972476243634732154148547860482590933817291156010091901131542122885017956436885201184090969497219944500778147444762913006104039789976131534410413805493129846619055893100576228451691479829082981630161661046039580, nat_lit 166320025274948352503575834383625229091703155845605573323724311853356023378388447238741167859455939633095844266782555835320759350305992336501808087279210450944082985279404558382995163951176337625940239456954759332211314792108603049206710085159016711976250425964336807126703832665712711443484, nat_lit 156536494911026613558503954866172099643918010852672604042614742031949493051866596683808664793658384717483914335376797304986809612956482653785731897105746278975181089883846597949820534861579867024132225972718884919455784018873564373181165502390081050653816930232597676087030594014677336597532, nat_lit 342728128248417167939791073168693094643319442566572895898064298353701568741296164239494577956538026771440049536401133740623695021873556108465838206373993369719194708844754065426835884116369317101327768598145914783500648646160928890719839024748716808089860257733447873371001907956878559421484, nat_lit 166320025837671134900053061933487456248413422581331764520251956576790699702346668771248149724602098092773723923140502300643134186518754328446204988565193808040316030150356274186483451341652372348751782974107167564907516752616599007588610183588625489135879269728832434720697704719446600066076, nat_lit 342423582538632802132218162243864428449985805230455917720538377849370238225488542039072460053455014882488998145999075600941270001227218621055686588949677326971772853862137175212338620301590160330810202484078611297924410454192990334928980607215536062162172351777771766952262620036125541803052, nat_lit 264155335105898692953166284234421867856098330266329744333098206647476180253081850202899082596340302047995399867782337444961477087872892628885256370419233404866907693427658278841596732394081465703710353545587119784616960300163494261626719777868812664210576400420726330709402893081658024272932, nat_lit 254371804197228622112282340467091819739220529495929241509012638911962585971122857418708443174422333897640572630899316242567631375202679076462786890214981741263986836836084774057136917819858940959782057574142134158724504310290914952545500293940840549608668386455970040628500199721679027184676, nat_lit 264156529366353312955479348786961237420918633152951451062697483289007126711726830740952124807587787605981893281614825464547820595935453796325378818268858919248372574021127940756290355965341074958817399140059707891261700406972800062610938118487933097951858232111622055763337979677071806047268, nat_lit 254371804197227998910732421051075785925723254755200754556399430812937573255159204593711161717549229570456355220946626097103074312559438231441548710331776909470897916266505333018316926209375652421918810846826082218571599300864259557029834893331671889344101174859814035677788857396520234525732, nat_lit 254371804179075935687194587855016918446657017220439891601150801433530479571523771919046935265056468491689818572700171958708433730012451570288926178421590156983806695181078461942603233427574163604756035241577754245005720043331884215489373545914215827127013325546762863075234272975726375085092, nat_lit 244587078989618531380489405488237068162987031841512700132597375182779384156807654217621034275511389839201905268221545054163010068707448042664119140943295320826911980813791573328370526080621185596916626519070918604176470381486411912557721202374543423917241128663139827999596878084064071126044, nat_lit 244626341445572917293146043555007194550583711983442365696629870566188697811416579968075586298258232021935984300517578294356589910280522402525260187126245493870766485290793088573485129588994414664180782860293178313761396005284331924205986744381495082034972728515048674751106355143134550428708, nat_lit 244587078989618531380489405488237068162988262419415447103586627552404426037817769632067964370691681815425873233158763797783298944117823258674662138802653356386067537573556624847387503213276979977289307565400221667667098627144566879560064023157578841800088944313844392193667299381032453934108, nat_lit 420691829953152807341962261296259038257188715868343287668782062594146818947214277368288227351475855758756275703840382014144423859020946337878649102566816819491470288201287865624906904931092775239754795674794863039348211665504591271578081138707782037657650958704824248897374900878709499896884, nat_lit 244587079010048777114902624518425236437257100648349979308204229585458904927177644556719538362059388482005341332064617145385312961416861921636633443880668613513697578300480433236794980253205454145256234886096672602730816949309352375207214075274266260659748518773354729434122462370355096063004, nat_lit 244626341445572917293129534350909205011635421610640636652597528649740391252843939283214471572846905398245908266276960316245591855258586932327480787139711772397845905059891008799675931769746478779721620587122046271040932741100057828309792273116858110993409991200804170669353269944905228356644, nat_lit 107618840276734598337090456634433586974490292955875686542557052607769643365632726956464564902556895256417464148731502411872479986310526674048654336468657698189355315571438003557596005204663448680538255296668413913439056712963954248256601126624312329249845280117225871461634671958386871641108, nat_lit 263467445687924120251258246384180485564595990664781038465185390033274254580505224014057124072968734807205859385129616471875928543002922436729777139963704190955143059902239642654120183051806914889089843034156290861036473254775896866480193261836200969742425428314055197178120785756963698648084, nat_lit 166318836242296137561943352588059050419850764764189118215148494579085251072324385665754492636461255390349773192898465830103461754867661544766537707116918304806075279008373434963335833990371030037822708189821087514068031389831788588819252722047118793550844663059226125007486298466022505325588, nat_lit 244587083638726397407772051123133758311629890329557347532821200433177158185841298335789196978883171055064833365953508017827392238271414984544243292221217369661345958062156316438932101866952258939201801880086610591027890279944294522517972382517464137243961710390652068890357896775206880158748, nat_lit 244587078989618531380489405488237068162990052350910351788661903726394497134636005311332473261556556449701354316522265697425852974992088679801888267013161268360793057879704528399099528028816901890286057763695710321970225147266805485904834168328981970696549305497535616280877500839880448805916, nat_lit 244626341445572917293129534350909205011638106507883019727141821347666015814733225095821837256148564378580647986018446827527046219425546904795875176724940098675081395017558779885576953585197676229672062208932274455491967844472842342366092468934543548277621415672219492266434153752129097174052, nat_lit 244626340903271170825467604533694930794973218901477157957855253859330953447585977628852639340196690198286269723584296745002899839606057205944754457037641806201617907839800761882936119793134640886154351238917058152578376061765116380128084669384818684188445565195150141013489450568950526780452, nat_lit 254067263116219684629759988389783797098935383491694570264954900827831690840345143751096998975842526745329478364397169254107281677748949947446854091150169386561362923468859202102481456702215165975530873901145010064425292929025386622553377679413577771846637232956821842056633490386669948118044, nat_lit 185887092315616414508540984333372557213686364052754676751159608397618885650429828172865927316994807200037222902479710422996988079740471753076956567486315816612179003792968300256696142319971728643464754804671581205822217546872707314564686337313319795192516337069647883932509658495812544242716, nat_lit 185887087709468708598176272724132420818892301096938502780501527198928042786497273154572630193847699752116496140382232873304437900413454350796150099224648532081109003657614372742163990241666318932665426435997553512673224072028148838175183568648973390618554608926002927894743077300145190872092, nat_lit 244587078989618531380489405488237068162989157385162899446124265639395485374573026301464514470869604827298630175869944692766978804367455720206550999000491652264044070156212848467634660994120029364386923185559855432726833204161523373904502927109838319104932535344024157229149338488219916045340, nat_lit 244702476731788410072488790290338155453780716515960708508446276193732904185111740398130430522681602087917725719966762059138107974658918363212103997852287254963509503622572580597794423652881689803022635589842876528934134839161139045205530500795897686916706278245524123141697168227492227714084, nat_lit 342423582520489603572630528817920482834354766582328098667193759152858509554780095921649207405382388956268913301696491969747653798398136616119335498860022959971345223360350253448559432850200905590765596510109032062541788525333081118340962028547869649505892128715881454880730686258141778945068, nat_lit 244626341445572917293146043555007194550584830690626681124801918174944782355676275430162626876735915945361196185672495685669091144132943515725056319591613382055172786195433964561427351278600894314374850977503315255738753926430108380264182270367983128291213469027376028165432654451483188923428, nat_lit 244587079010048776032955424752582811907667007574858922856967144388694763052264193605133890378505135086554946628729000662995534333951367106606236146343092345764756242696489343691641733713105976601464247663709729818760587468931107304687509264973700991688021305295405101341089973372218437274652, nat_lit 195899771409074351095959417785214514461130768632169653426566009256230840744363824155992321398665700663401340097983810482661370199265482652416461659636270526062489529604816014260701509407889630947701791762425477440598387553699925540589607865175437442199038663102020985259833512019690777742372, nat_lit 322856520685013881321541714884714662750219925239612802777053274982313186738613953523146457722762357402172074220042190263428860185156984341510741420213707614445249735631641844254523690439848183028158056804309456055803868582895135651954636572072285134764927890198412458527303602078457587835948, nat_lit 322550785361676418708699516969313024927190808806831360585470560148381164781522855410993506087826679461864312655308302152790879047141472555135828246722356033164991087987079599349675767777002684207280128602534304971190646144199937251592575193753073384306857781621145940388223925800258510791716, nat_lit 88051778441481670653396006991140182371776852389214380222489205882543593247699784271408900522000480394889099791335642228091973148077504527416242145854717366141539215803134614522711861977532083601747910371340514373560648573014616901400898798781922227195536335913437594986850573308122086777876, nat_lit 185888281969923326436561991097689206264987718313849131694611217629162666965173926994674460378498747765688184986053709481042531409108459217477425261705055696091729164511581207950797077530251874120624564817159382887236910829869959343650752593655581146581057555173712819763936092288500693214236, nat_lit 185887087709468708598124680674106006947591403699486995058447940700305271185466584687229966364703905971953138941237457909517957590578857079297187934018729661128936258837455888446773689042578159879461396705008044289359795891025289733370651423155400047292389724812143046636000622230413021815836, nat_lit 264155335105899282614355074559834991814163551869665252337147490112593798610329777515263449018765894359814863573352232997944916150705691905959082752015955239929964030591484830078331952194934794638337546333858074455290216862617317237284493393964951921460258411902184717618282518592030021264420, nat_lit 107923385986518960898821776603301085249495214705069854195671487725051841483215536302293311730886093917343615271022957655313454184252876688576094091796928124008926980492040169856564266050184507817784005506980983264415582134753982165918369369729318473467452392772736470056071079371779165922324, nat_lit 176103556764493890813555450833867706692833758344161992118872393276291077751986256990929709970470582321390678659307268833539057856556860079733696150344997842411774884278593490219539207125607831368561783504767968247312022545426419503309250554576390326775271582754442589708385052297966558913564, nat_lit 234842959240853180422323560839733195644381947934254602202710065702432101992250475568676273493041190972752265787214937886206756880847581320907583661633447043015425970893962685314084021414182278624592425378580430004685768807825174168058220484378375562972737299784436411020395102178873412690980, nat_lit 234804742325430425212623600173293045746258022610371705690072531465916680566968074902770490704120149949690244726899242101321882097215457166597251455142859060342929165674466275800516268470136111306108621683141144158846311027739387088037715638599614277156721942951164485246390442899848535221284, nat_lit 107620029833652171550568821626545813445828855747298347603305719145366303475889928665992228760704541879274767638950730057258143790667951777258729461596695790078756252350342723441211459353199595833530504600819011254102933136067731422527222230598026168619459209106072118822965237804141637280788, nat_lit 166320025855992533409358020039320383251928844150547052245563375599174006337781736544391958015177766950664180872690402446075873166971077788309618160114694880678234263592632451703067280575737169323367456503713929558972021377305840644126086605270700049707675784319307594429118925705362321712156] ++
  [nat_lit 264155335124050754824197817403796963298123000654122904384391012324330405394173954999871561141454931704068870234426915528885669360878066877361036601726128458005764034000925045983662387039586449737083932516254385341343906130241829383496288272045187369578857721151193829614836065983404340159524, nat_lit 264156524737577537054874412102876480918090262572016540971167829363164565100515028412699253955252284566115217541501674668877017687632928416108793018874695875495194529188597030586980526021838685653184705219616867666389345475019151822099086323577820746729804737573768300006420781110370571136036, nat_lit 263467445687924120251258246384180485564594088862567702237292909098399682774107838353329517770324377469904966580578103716270721842802435333849497008076916977645449024053925285237225338960171911065795216656228973189509401031512464299458812452354574379602315475832786453236096147625172355785748, nat_lit 342423582538641977044472168243090355182854143010751521789933862887352377148792780800211476720392205908042081342264577802042799584201061830354026387914061433888308328613371611505292104773181362409475853722749289664888446882828998817491038955293811830664457740691204359236625687524203673431084, nat_lit 420691829953152840882325454005885377781233055389458846916160013202347468259682649566246063249674814029946803981508089569773390629473744924896600147326102927397601129285840768781916839410548779219685956723809557206864130234539244205937230875150417407320077892851048958692856098911550356859956, nat_lit 185848876022000209340873435706623681032967251205870483689207065627126082869298054099405349198051872899399502265590014583315769297199034642895941484636036879631631772494978039331735045474326677114643842522659669966235740714031486351901937532930732917912965210277865535216902452653328635800604, nat_lit 185888277323066393939416639557045207635514503562880831064464626936759871167968358104630041932049294382519704534534674052844497774542380471052333217587747520149270298526330929204211798184023300615573340301227344071081954446440515387517506570158888646021170142506255858006945869266801160104988, nat_lit 342423582538641977044472176304225170479866999094176791863391138114434464077338712415109664126841793728826036436930155377555435589055971789893202804705435197225409841952875354569292055847051323415330501566556131767122987168445341268697644318948014289209541357698939217088778720725903293033516, nat_lit 244588273270405900821090190912107732053580355961941874222400790656369682856991609168606960823346840197714592343450475175768135173443680972092536929841556386050248217749980521532376133078921650103627551754441408831829223346681290690678580885321754561683207139416113802651005894453404783881252, nat_lit 185848875981068812462310278672893317362232857298628581004133640862050511714282956023252803995157469425383020866997716092362443684559672752479471961583561610227714356808163918579458816048937002565569382991239613775905609985482837686079062857747000196509633267404057462939128796502671261707292, nat_lit 156536494910849348411241357786483326410307059412819413421005658398185661947617904016528824855163914376971774709646183957949412923526366491026457964652720694787533528793034588228691517720531866856684904145980682374642357660383581035546049724749101318244019462658852721891190106484252426382364, nat_lit 234804742325430426294570703835293865950178751169864569377818414396101375698934749864959800975318561479435143943275130185443345475074773745537329874091663750802861739123393523458517600507456860572897968348682406656241960246256685967169016074720709924590658935409074682001454320743189330537508, nat_lit 234803548064975802370180394095491782786848638324790497030727047681447229380893304119602206212742288842989938840323269868257907791616110158732619047785031425355298216581600420725347775103110797075414861286206442016174398225210261437785321711325698692780689955424114550638863363337340485643292, nat_lit 157263794835494273487523185924042634145866962387098607832974704356769162085640738739112938649463034388226555678164965403324724279816492743065276138024326547645384121723157777914795603733468620486398753562120932210824375053037017697017141760383199277481173054746910840734496928891028347036700, nat_lit 264155335124131114288566026353503800281864333358308274318636490143108174442241445128924090788977667241908982140974017937144688834542065471982354259426003149596459448479810306604717164711533086985491136958092105239459915397179180709655791887387634586539957338892668368548406686831311474404388, nat_lit 166320025855992534491305067493799164181660013656843007641372055023898310923145194153345662001450874891244939413098540630977579375452955674327796424798779844488347916765311525683555212550968982826126782323276136447477626374720858182954700719859630158970561177141028189422108663008896338895900, nat_lit 264155335105898694035078329391342726480421576055962318897258613432917643629485478589102139527025285478739281680108595733080051643697328714878685965852914208027527140286474311110846741444777269817283835389460229507917200857892441924442534457584343189902241661935001290564909218889045253563428, nat_lit 342423582538632803214165353665045441287892152792063602489498693945281675423437041017486760954365524784196971232059320173399276034838061403099878140094461378812056892124922264970038028809538411425251153985783321467664696684469007040406475005617153258613946235085374093516515948192482573167660, nat_lit 264155335105898691735940529887812377767889307289821848342380078019331415272036997883861983171972793628306621733158872364200041288008119140215203782354550550406258010590779954423705771551100143646559244526113749652759544843916300855812459900554617744956055113007009058947805525437931906673700, nat_lit 342423582538641978126419376070067593183901482187975315647239894161073018836611505212829717468426969139408804008655925694454231483609085298903952165772951964217763140637927510439319510566335989560029982526545993535926015656114403927580925759449648783629552749103397399144539782358916277218348, nat_lit 254371804179164571236180605140818536790705630156569742007777468993567212246978768330185672346055710970469927925693214940723756689362124716335689862678453212213844900224440751291755137720577361569153315043199072868881025139350510030910817391789159543808708238563021783967264101681660253973540, nat_lit 342423582520489916255352688575170204492516715643468978571646802304307049565300251520403374241313688817680893796550821338881586430590532619241906921388399629479365823653331280689872054215949310146625781587088264446559106493089297196726220786400858394031779235883691768062926056130887958146092, nat_lit 195938283985271967009380185965365698996560534421839861861247601624306289495333555395015924856075545523774152692986885085069169787161819548021908979168828290245272672088323210288057109869454935990196200750719611969336756447752364943242433246755931535374422493811568259580194388762484738894884, nat_lit 332335505901955049410264643437380458466154653179760482238853466383985026657207687811408945721623081302497263288067263924369395811687396910299786645285706718828700270461002650505312374000020747889214015031838025080375392258773078103019721366139977565565597028158148442854398704805403156556836, nat_lit 332640051611810047300662827725500726851745787724041061436449557760790301938286797833557389983702529048025026576658647684803891656343392119937172152064805596752575757490651765520948285035325249090649122359474566529102979913356559317672289703670522105948351879351211368076647401538466559044652, nat_lit 254371804197227998910695275341855309448425990553761454160681205451766774414760879030573839342354708972228192206903561052402601192714013442477389098818766557569257515173559136333881665505035768948412035423092435005086154428563064032726284305951206790679887130669222529140755955253570158472228, nat_lit 234920580915461730773837408309038856725739977741263466067818650572648562321915496922091177108223132504249206340626853944547239066323515837428711061219356039112810078483808910890953534502239585008906991592631696689746310890405615596841288880171996755927738864276383397629897124664740988333092, nat_lit 157263794880963097254576269448360217019760854276555940656595888340778109994667647427926776809289754228572684224495180132031252432132064294803628322232487062363497916536297632115171308063263608024621891862497937608298923617362144448525118680449092153591501731514213807710463922588090219897884, nat_lit 263467445749197130831539923183369859551280563872487170542682703679951492847130741621124829720345712435098759355098879203846390415773406182918191591395004154932580072247910496621681266128693186223136723483807382651763789875170827198532394228177438233893523723652742517829485354851497132434452, nat_lit 185887092338396026494520658134529472122994616236885785085804913097661575352991878354566930137347252050868157829000924238719056432137925869366609373016322018707795345031639220731175658241678607568512221783904398804035782364416504605016130988326226252802261155485195042782785600416118753469468, nat_lit 107620029890484106968311195142823698398696411270232976882173062502755126291769298569886143984717293211751182079041753090058604148829453816259357514339721730320391241495654644496275781265172000957920800240514251071246002999174194120483837993712635209847949506647389811951852721238119980737556]

def gOrbitNat : List Nat :=
  [nat_lit 74040, nat_lit 55806, nat_lit 60168, nat_lit 59736, nat_lit 61566, nat_lit 60140, nat_lit 59428, nat_lit 116060, nat_lit 39832, nat_lit 55298, nat_lit 63412, nat_lit 52968, nat_lit 60692, nat_lit 60134, nat_lit 60780, nat_lit 60558, nat_lit 61296, nat_lit 62792, nat_lit 61460, nat_lit 60136, nat_lit 61152, nat_lit 60650, nat_lit 62392, nat_lit 61552, nat_lit 51364, nat_lit 59074, nat_lit 58804, nat_lit 60130, nat_lit 62648, nat_lit 60524, nat_lit 59184, nat_lit 59764, nat_lit 60830, nat_lit 60732, nat_lit 62262, nat_lit 51536, nat_lit 59010, nat_lit 60526, nat_lit 60000, nat_lit 59612, nat_lit 60388, nat_lit 55736, nat_lit 60000, nat_lit 57666, nat_lit 60546] ++
  [nat_lit 59504, nat_lit 59454, nat_lit 60000, nat_lit 59474, nat_lit 61610, nat_lit 60136, nat_lit 60000, nat_lit 60874, nat_lit 60406, nat_lit 59916, nat_lit 60380, nat_lit 59576, nat_lit 59374, nat_lit 59900, nat_lit 59890, nat_lit 60000, nat_lit 60384, nat_lit 60040, nat_lit 60056, nat_lit 59644, nat_lit 59856, nat_lit 59702, nat_lit 59822, nat_lit 60292, nat_lit 60000, nat_lit 59616, nat_lit 60026, nat_lit 59879, nat_lit 60080, nat_lit 60210, nat_lit 59524, nat_lit 60116, nat_lit 60000, nat_lit 60306, nat_lit 60000, nat_lit 59604, nat_lit 60204, nat_lit 60000, nat_lit 60516, nat_lit 60000, nat_lit 62084, nat_lit 59656, nat_lit 59594, nat_lit 60364, nat_lit 59796] ++
  [nat_lit 59370, nat_lit 59506, nat_lit 59694, nat_lit 60396, nat_lit 59862, nat_lit 60000, nat_lit 60434, nat_lit 60244, nat_lit 60000, nat_lit 60090, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 59996, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60434, nat_lit 60000, nat_lit 66498, nat_lit 61318, nat_lit 60178, nat_lit 57650, nat_lit 60330, nat_lit 60664, nat_lit 60582, nat_lit 59654, nat_lit 61840, nat_lit 58640, nat_lit 61796, nat_lit 59626, nat_lit 63234, nat_lit 59320, nat_lit 60580, nat_lit 60000, nat_lit 60356, nat_lit 60072, nat_lit 59944, nat_lit 60320] ++
  [nat_lit 60300, nat_lit 59348, nat_lit 59664, nat_lit 60000, nat_lit 58920, nat_lit 59774, nat_lit 60000, nat_lit 60000, nat_lit 60324, nat_lit 60332, nat_lit 60110, nat_lit 58504, nat_lit 58746, nat_lit 58468, nat_lit 60000, nat_lit 59132, nat_lit 59892, nat_lit 60000, nat_lit 62004, nat_lit 60138, nat_lit 59742, nat_lit 59910, nat_lit 67668, nat_lit 60972, nat_lit 60000, nat_lit 59354, nat_lit 58368, nat_lit 60446, nat_lit 60112, nat_lit 59628, nat_lit 59792, nat_lit 60000, nat_lit 58102, nat_lit 60662, nat_lit 60476, nat_lit 59250, nat_lit 55648, nat_lit 60962, nat_lit 59916, nat_lit 60000, nat_lit 59850, nat_lit 60000, nat_lit 59864, nat_lit 59580, nat_lit 60000] ++
  [nat_lit 60000, nat_lit 59948, nat_lit 59838, nat_lit 60000, nat_lit 60000, nat_lit 59708, nat_lit 59920, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 60000, nat_lit 63730, nat_lit 60226, nat_lit 60242, nat_lit 60000, nat_lit 59492, nat_lit 60652, nat_lit 60236, nat_lit 59722, nat_lit 60000, nat_lit 59676, nat_lit 60880, nat_lit 60084, nat_lit 60000, nat_lit 60000, nat_lit 59768, nat_lit 60000]

def rOrbitNat : List Nat :=
  [nat_lit 628656, nat_lit 406942, nat_lit 456370, nat_lit 447536, nat_lit 462869, nat_lit 450398, nat_lit 446934, nat_lit 879151, nat_lit 350549, nat_lit 418393, nat_lit 451944, nat_lit 420214, nat_lit 452369, nat_lit 451786, nat_lit 457449, nat_lit 454831, nat_lit 455897, nat_lit 465473, nat_lit 454755, nat_lit 452072, nat_lit 458363, nat_lit 455931, nat_lit 462677, nat_lit 455486, nat_lit 391769, nat_lit 448152, nat_lit 441478, nat_lit 453891, nat_lit 464923, nat_lit 456044, nat_lit 446505, nat_lit 450652, nat_lit 451490, nat_lit 457267, nat_lit 459632, nat_lit 391332, nat_lit 445055, nat_lit 450304, nat_lit 453802, nat_lit 444152, nat_lit 453670, nat_lit 412706, nat_lit 447125, nat_lit 427430, nat_lit 449672] ++
  [nat_lit 442047, nat_lit 447841, nat_lit 449416, nat_lit 448347, nat_lit 499677, nat_lit 453380, nat_lit 447494, nat_lit 466256, nat_lit 445328, nat_lit 448930, nat_lit 447783, nat_lit 431227, nat_lit 442453, nat_lit 448057, nat_lit 449394, nat_lit 450439, nat_lit 459107, nat_lit 455772, nat_lit 451840, nat_lit 444377, nat_lit 448470, nat_lit 445697, nat_lit 447301, nat_lit 451850, nat_lit 446178, nat_lit 443111, nat_lit 448818, nat_lit 448411, nat_lit 454327, nat_lit 452392, nat_lit 444744, nat_lit 449241, nat_lit 448921, nat_lit 454267, nat_lit 456508, nat_lit 445605, nat_lit 454803, nat_lit 446586, nat_lit 460942, nat_lit 452369, nat_lit 513160, nat_lit 434418, nat_lit 440545, nat_lit 453108, nat_lit 444881] ++
  [nat_lit 439351, nat_lit 436578, nat_lit 446692, nat_lit 456467, nat_lit 449771, nat_lit 449379, nat_lit 457406, nat_lit 458595, nat_lit 448509, nat_lit 454153, nat_lit 444764, nat_lit 450136, nat_lit 451409, nat_lit 450949, nat_lit 450938, nat_lit 449067, nat_lit 450789, nat_lit 449729, nat_lit 450804, nat_lit 452483, nat_lit 451415, nat_lit 448099, nat_lit 451194, nat_lit 460498, nat_lit 448762, nat_lit 551962, nat_lit 456426, nat_lit 451081, nat_lit 427288, nat_lit 441790, nat_lit 460543, nat_lit 454736, nat_lit 450198, nat_lit 471628, nat_lit 440013, nat_lit 458939, nat_lit 444842, nat_lit 483507, nat_lit 449755, nat_lit 455999, nat_lit 442264, nat_lit 454883, nat_lit 453315, nat_lit 448732, nat_lit 454632] ++
  [nat_lit 451039, nat_lit 441805, nat_lit 447473, nat_lit 450265, nat_lit 440057, nat_lit 446525, nat_lit 450602, nat_lit 453386, nat_lit 450442, nat_lit 450836, nat_lit 457448, nat_lit 430253, nat_lit 441092, nat_lit 434518, nat_lit 450169, nat_lit 443443, nat_lit 447522, nat_lit 449217, nat_lit 472745, nat_lit 453834, nat_lit 444278, nat_lit 449738, nat_lit 578863, nat_lit 469462, nat_lit 452245, nat_lit 443505, nat_lit 430404, nat_lit 439067, nat_lit 451217, nat_lit 452808, nat_lit 446263, nat_lit 453491, nat_lit 418585, nat_lit 456185, nat_lit 457897, nat_lit 448093, nat_lit 393785, nat_lit 462630, nat_lit 443800, nat_lit 450587, nat_lit 449630, nat_lit 448552, nat_lit 445885, nat_lit 440656, nat_lit 450063] ++
  [nat_lit 453921, nat_lit 450475, nat_lit 445613, nat_lit 455841, nat_lit 451150, nat_lit 446233, nat_lit 446513, nat_lit 450519, nat_lit 450175, nat_lit 451733, nat_lit 452830, nat_lit 449042, nat_lit 456435, nat_lit 484618, nat_lit 450037, nat_lit 449026, nat_lit 449558, nat_lit 441333, nat_lit 457991, nat_lit 455819, nat_lit 439045, nat_lit 448417, nat_lit 443917, nat_lit 483714, nat_lit 451599, nat_lit 449027, nat_lit 450128, nat_lit 445804, nat_lit 449511]

theorem autPermsPacked_length : autPermsPacked.length = 4 := by decide +kernel
theorem orbitRowsPacked_length : orbitRowsPacked.length = 121 := by decide +kernel
theorem stepDistRowsPacked_length : stepDistRowsPacked.length = 121 := by decide +kernel
theorem orbitRepsPacked_length : orbitRepsPacked.length = 209 := by decide +kernel
theorem gOrbitNat_length : gOrbitNat.length = 209 := by decide +kernel
theorem rOrbitNat_length : rOrbitNat.length = 209 := by decide +kernel
theorem b2RhsShifted_length : b2RhsShifted.length = 121 := by decide +kernel

theorem checkAutPerm13Rows_true :
    checkAutPerm13Rows autPerm13Low autPermsPacked = true := by decide +kernel

theorem verifyB2Structure_true :
    verifyB2StructureOn b1Packed b1InvIdx b2Packed b2InvPacked b2FactorCode
      b2SortedKeys b2SortedIdx autPermsPacked = true := by decide +kernel

theorem verifyOrbitsAndGramPSD_true :
    verifyOrbitsAndGramPSDOn orbitRowsPacked stepDistRowsPacked
      autPermsPacked orbitRepsPacked gOrbitNat rOrbitNat = true := by decide +kernel

theorem verifyConvolution_true :
    verifyConvolutionOn b1Packed b2Packed b2InvPacked b2SortedKeys b2SortedIdx
      b2RhsShifted orbitRowsPacked gOrbitNat orbitRepsPacked = true := by decide +kernel

theorem verifyAutPreservesOrbits_true :
    verifyAutPreservesOrbitsOn orbitRowsPacked autPermsPacked = true := by decide +kernel

end TruthMines.Core.GroupTheory.SL3Kazhdan.Cert
end
