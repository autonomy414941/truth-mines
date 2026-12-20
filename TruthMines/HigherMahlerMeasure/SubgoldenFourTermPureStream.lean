/-!
# Zero-Import Pure-Kernel K-d Tree Stream Verifier (`SubgoldenFourTermPureStream`)

Standalone `Init`-only K-d tree shard verifier with **zero Mathlib imports** and strict GMP literal
forcing (`sNat` / `sInt`), keeping kernel heap memory under `1.5 GiB` during `decide +kernel`
reduction of sharded 5D K-d tree streams. Bridged to `SpineProofSigma` and
`checkPackedStreamSigma` in `SubgoldenFourTermPureBridge.lean`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure.PureStream

def sNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  if Nat.ble n 0 then k n else k n

def sInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => if Nat.ble n 0 then k (Int.ofNat n) else k (Int.ofNat n)
  | Int.negSucc n => if Nat.ble n 0 then k (Int.negSucc n) else k (Int.negSucc n)

structure PureBox5 where
  m_lo : Int
  m_hi : Int
  e_lo : Int
  e_hi : Int
  h_lo : Int
  h_hi : Int
  p_lo : Int
  p_hi : Int
  s_lo : Int
  s_hi : Int
  deriving DecidableEq

structure PureAux where
  e_bud_hi : Int
  m2_lo : Int
  m2_hi : Int
  H_max : Int
  W_max : Int

structure PureCertEntry where
  a_i : Int
  b_i : Int
  pk0_u : Int
  ca0_u : Int
  cb0_u : Int
  C2_u : Int
  lam_u : Int
  c_invM1 : Int
  c_invM2 : Int
  c_invM3 : Int
  c_invM4 : Int
  c_invM6 : Int
  c_hka : Int
  c_hkb : Int
  c_Phik : Int
  c_sch_lb : Int
  c_sch_ub : Int
  c_sch_rad_tot : Int
  c_sch_shift_tot : Int
  mx : Option Int
  rhsList : List (Option Int)
  deriving DecidableEq

def listLookup {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listLookup xs n

def i0 : Int := Int.ofNat 0
def i1 : Int := Int.ofNat 1
def i2 : Int := Int.ofNat 2
def i4 : Int := Int.ofNat 4
def i5 : Int := Int.ofNat 5
def i6 : Int := Int.ofNat 6
def i999 : Int := Int.ofNat 999
def i1k : Int := Int.ofNat 1000
def i999999 : Int := Int.ofNat 999999
def iD : Int := Int.ofNat 1000000
def i1e9 : Int := Int.ofNat 1000000000
def iD2 : Int := Int.ofNat 1000000000000
def iD2m1 : Int := Int.ofNat 999999999999

def intNonnegD : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLeD (x y : Int) : Bool := intNonnegD (Int.sub y x)
def intLtD (x y : Int) : Bool := intNonnegD (Int.sub (Int.sub y x) i1)
def intMinD (x y : Int) : Int := if intLeD x y then x else y
def intMaxD (x y : Int) : Int := if intLeD x y then y else x

def sqMinD (l u : Int) : Int :=
  if intLtD u i0 then Int.ediv (Int.mul u u) iD
  else if intLtD i0 l then Int.ediv (Int.mul l l) iD
  else i0

def mulIvD (al ah bl bh : Int) : Int × Int :=
  sInt (Int.mul al bl) fun p1 =>
  sInt (Int.mul al bh) fun p2 =>
  sInt (Int.mul ah bl) fun p3 =>
  sInt (Int.mul ah bh) fun p4 =>
  sInt (Int.ediv (intMinD (intMinD p1 p2) (intMinD p3 p4)) iD) fun lo =>
  sInt (Int.ediv (Int.sub (Int.add (intMaxD (intMaxD p1 p2) (intMaxD p3 p4)) iD) i1) iD) fun hi =>
  (lo, hi)

def hTanD (b : PureBox5) (u_m rho_m : Int) : Int :=
  sInt (Int.sub iD (Int.mul u_m u_m)) fun om =>
  let s_end := if intNonnegD u_m then b.s_lo else b.s_hi
  let t_sig := Int.ediv (Int.mul u_m s_end) i1k
  let dh_end := if intNonnegD rho_m then Int.sub b.p_lo b.h_hi else Int.sub b.p_hi b.h_lo
  let t_dh := Int.ediv (Int.mul (Int.mul (Int.mul i2 rho_m) om) dh_end) i1e9
  let t_e := Int.ediv (Int.sub (Int.add (Int.mul (Int.mul (Int.mul rho_m rho_m) om) b.e_hi) iD2) i1) iD2
  Int.sub (Int.add t_sig t_dh) t_e

def boxAuxD (b : PureBox5) (a_i b_i : Int) : Sum Nat PureAux :=
  let m := b.m_lo
  sInt (Int.mul m m) fun m2 =>
  sInt (Int.mul m2 m) fun m3 =>
  sInt (Int.mul m3 m) fun m4 =>
  sInt (Int.mul (Int.mul i5 (Int.sub m2 iD2))
    (Int.add (Int.add (Int.mul i5 m2) (Int.mul (Int.mul (Int.ofNat 32) iD) m)) (Int.mul i5 iD2))) fun num =>
  sInt (Int.mul i6 (Int.add (Int.add (Int.add (Int.add m4
    (Int.mul (Int.mul (Int.ofNat 16) iD) m3))
    (Int.mul (Int.mul (Int.ofNat 36) iD2) m2))
    (Int.mul (Int.mul (Int.ofNat 16) (Int.mul (Int.mul iD iD) iD)) m))
    (Int.mul (Int.mul (Int.mul iD iD) iD) iD))) fun den =>
  sInt (Int.ediv (Int.mul (Int.mul iD num) num) (Int.mul den den)) fun pade_sq_lo =>
  sInt (Int.mul i2 (Int.sub (Int.ofNat 307370) pade_sq_lo)) fun e_bud_hi =>
  if intLtD e_bud_hi (Int.add b.e_lo (sqMinD b.p_lo b.p_hi)) then
    Sum.inl 0
  else
    sInt (Int.ediv m2 iD) fun m2_lo =>
    sInt (Int.ediv (Int.sub (Int.add (Int.mul b.m_hi b.m_hi) iD) i1) iD) fun m2_hi =>
    sInt (Int.sub m2_hi iD) fun denom1 =>
    if intLeD denom1 i0 then
      Sum.inl 1
    else
      sInt (Int.mul a_i iD) fun aD =>
      sInt (Int.mul b_i iD) fun bD =>
      let H_max_a := Int.sub denom1 (Int.ediv (Int.mul m2_lo (sqMinD (Int.add b.h_lo aD) (Int.add b.h_hi aD))) denom1)
      let H_max_b := Int.sub denom1 (Int.ediv (Int.mul m2_lo (sqMinD (Int.add b.h_lo bD) (Int.add b.h_hi bD))) denom1)
      sInt (intMinD H_max_a H_max_b) fun H_max =>
      if intLtD H_max i0 then
        Sum.inl 1
      else
        sInt (Int.ediv (Int.mul m2_lo m2_lo) iD) fun m4_lo =>
        sInt (Int.ediv (Int.sub (Int.add (Int.mul m2_hi m2_hi) iD) i1) iD) fun m4_hi =>
        sInt (Int.sub m4_hi iD) fun denom2 =>
        if intLeD denom2 i0 then
          Sum.inl 2
        else
          sInt (Int.mul (Int.add a_i b_i) iD) fun ab_s =>
          sInt (Int.mul (Int.sub a_i b_i) iD) fun ab_d =>
          sInt (Int.add (Int.add (Int.mul i2 b.h_lo) ab_s) b.s_lo) fun u_lo =>
          sInt (Int.add (Int.add (Int.mul i2 b.h_hi) ab_s) b.s_hi) fun u_hi =>
          let W_max_p := Int.sub denom2 (Int.ediv (Int.mul m4_lo (sqMinD (Int.add u_lo ab_d) (Int.add u_hi ab_d))) denom2)
          let W_max_m := Int.sub denom2 (Int.ediv (Int.mul m4_lo (sqMinD (Int.sub u_lo ab_d) (Int.sub u_hi ab_d))) denom2)
          sInt (intMinD W_max_p W_max_m) fun W_max =>
          if intLtD W_max i0 then
            Sum.inl 2
          else
            let wk_lo := Int.add (Int.mul i2 (Int.sub b.h_lo b.p_hi)) b.s_lo
            let wk_hi := Int.add (Int.mul i2 (Int.sub b.h_hi b.p_lo)) b.s_hi
            if intLtD (Int.mul (Int.mul i4 b.e_hi) W_max) (Int.mul (sqMinD wk_lo wk_hi) iD) then
              Sum.inl 3
            else
              Sum.inr ⟨e_bud_hi, m2_lo, m2_hi, H_max, W_max⟩

def evalCoreD (gc : PureCertEntry) (rhs_base : Int) (b : PureBox5)
    (aux : PureAux) (hLb tc ts : Int) : Int :=
  sInt (Int.mul gc.a_i iD) fun a_u =>
  sInt (Int.mul gc.b_i iD) fun b_u =>
  sInt (Int.sub gc.c_sch_lb gc.c_sch_ub) fun c_diff =>
  sInt (Int.add gc.c_hka gc.c_hkb) fun c1_h =>
  let n1_const := Int.add (Int.add (Int.mul gc.c_invM1 iD) (Int.mul a_u gc.c_hka)) (Int.mul b_u gc.c_hkb)
  let n1_h_lo := Int.add n1_const (Int.mul c1_h (if intNonnegD c1_h then b.h_lo else b.h_hi))
  sInt (Int.add (Int.add b.h_lo a_u) gc.ca0_u) fun al_p =>
  sInt (Int.add (Int.add b.h_hi a_u) gc.ca0_u) fun ah_p =>
  sInt (Int.add (Int.add b.h_lo b_u) gc.cb0_u) fun bl_p =>
  sInt (Int.add (Int.add b.h_hi b_u) gc.cb0_u) fun bh_p =>
  let one_p_ca2_hi := Int.add iD (Int.ediv (Int.sub (Int.add (Int.mul gc.ca0_u gc.ca0_u) iD) i1) iD)
  let one_p_cb2_hi := Int.add iD (Int.ediv (Int.sub (Int.add (Int.mul gc.cb0_u gc.cb0_u) iD) i1) iD)
  sInt (intMaxD i0 (Int.sub (Int.sub (Int.sub (Int.ediv (Int.sub (Int.add (Int.mul one_p_ca2_hi aux.m2_hi) iD) i1) iD) iD) hLb) (sqMinD al_p ah_p))) fun d1_sq_hi =>
  sInt (intMaxD i0 (Int.sub (Int.sub (Int.sub (Int.ediv (Int.sub (Int.add (Int.mul one_p_cb2_hi aux.m2_hi) iD) i1) iD) iD) hLb) (sqMinD bl_p bh_p))) fun d2_sq_hi =>
  let err_cross_num_hi := Int.ediv (Int.add (Int.add (Int.ediv (Int.add (Int.mul tc d1_sq_hi) i999) i1k) (Int.ediv (Int.sub (Int.add (Int.mul i1k d2_sq_hi) tc) i1) tc)) i1) i2
  let err_sh_num_hi := Int.ediv (Int.add (Int.add (Int.ediv (Int.add (Int.mul ts d1_sq_hi) i999) i1k) (Int.ediv (Int.sub (Int.add (Int.mul i1k iD) ts) i1) ts)) i1) i2
  sInt (Int.sub n1_h_lo (Int.mul gc.c_sch_shift_tot err_sh_num_hi)) fun num1_lo =>
  let (ab_prod_lo, ab_prod_hi) := mulIvD al_p ah_p bl_p bh_p
  let h_for_phik := if intNonnegD gc.c_Phik then b.h_lo else b.h_hi
  let s_for_phik := if intNonnegD gc.c_Phik then b.s_lo else b.s_hi
  let phik_num_lo := Int.mul gc.c_Phik (Int.add (Int.add (Int.mul i2 h_for_phik) (Int.mul (Int.add gc.a_i gc.b_i) iD)) s_for_phik)
  let ab_end := if intNonnegD c_diff then ab_prod_lo else ab_prod_hi
  let cen_num_lo := Int.mul c_diff (Int.add (Int.add iD hLb) ab_end)
  sInt (Int.sub (Int.add (Int.add (Int.mul gc.c_invM2 iD) phik_num_lo) cen_num_lo) (Int.mul gc.c_sch_rad_tot err_cross_num_hi)) fun num2_lo =>
  sInt (Int.ediv iD2 b.m_hi) fun inv1_lo =>
  sInt (Int.ediv (Int.sub (Int.add iD2 b.m_lo) i1) b.m_lo) fun inv1_hi =>
  sInt (Int.ediv (Int.mul inv1_lo inv1_lo) iD) fun inv2_lo =>
  sInt (Int.ediv (Int.sub (Int.add (Int.mul inv1_hi inv1_hi) iD) i1) iD) fun inv2_hi =>
  sInt (Int.ediv (Int.mul inv2_lo inv1_lo) iD) fun inv3_lo =>
  sInt (Int.ediv (Int.sub (Int.add (Int.mul inv2_hi inv1_hi) iD) i1) iD) fun inv3_hi =>
  sInt (Int.ediv (Int.mul inv3_lo inv1_lo) iD) fun inv4_lo =>
  sInt (Int.ediv (Int.sub (Int.add (Int.mul inv3_hi inv1_hi) iD) i1) iD) fun inv4_hi =>
  sInt (Int.ediv (Int.mul inv4_lo inv1_lo) iD) fun inv5_lo =>
  sInt (Int.ediv (Int.sub (Int.add (Int.mul inv4_hi inv1_hi) iD) i1) iD) fun inv5_hi =>
  sInt (Int.ediv (Int.mul inv5_lo inv1_lo) iD) fun inv6_lo =>
  sInt (Int.ediv (Int.sub (Int.add (Int.mul inv5_hi inv1_hi) iD) i1) iD) fun inv6_hi =>
  let lhs1 := Int.ediv (Int.mul num1_lo (if intNonnegD num1_lo then inv1_lo else inv1_hi)) iD
  let lhs2 := Int.ediv (Int.mul num2_lo (if intNonnegD num2_lo then inv2_lo else inv2_hi)) iD
  let lhs3 := Int.mul gc.c_invM3 (if intNonnegD gc.c_invM3 then inv3_lo else inv3_hi)
  let lhs4 := Int.mul gc.c_invM4 (if intNonnegD gc.c_invM4 then inv4_lo else inv4_hi)
  let lhs6 := Int.mul gc.c_invM6 (if intNonnegD gc.c_invM6 then inv6_lo else inv6_hi)
  let lhs_d2 := Int.add (Int.add (Int.add (Int.add lhs1 lhs2) lhs3) lhs4) lhs6
  let pk0_sq_hi := Int.ediv (Int.sub (Int.add (Int.mul gc.pk0_u gc.pk0_u) iD) i1) iD
  let p_end := if intNonnegD gc.pk0_u then b.p_lo else b.p_hi
  let neg2_pk_psi_hi := Int.ediv (Int.sub (Int.add (Int.mul (Int.mul (Int.neg i2) gc.pk0_u) p_end) iD) i1) iD
  let var_d2_hi := Int.sub (Int.mul (Int.mul i2 (Int.add gc.C2_u gc.lam_u)) (Int.add (Int.add aux.e_bud_hi pk0_sq_hi) neg2_pk_psi_hi))
    (Int.mul (Int.mul i2 gc.lam_u) b.e_lo)
  Int.sub lhs_d2 (Int.add rhs_base var_d2_hi)

def evalModeD (gc : PureCertEntry) (mode_m : Nat) (b : PureBox5)
    (aux : PureAux) (hLb tc ts : Int) : Int :=
  match listLookup gc.rhsList mode_m with
  | none => Int.negSucc 0
  | some none => Int.negSucc 0
  | some (some rhs_base) =>
      if intLeD tc i0 || intLeD ts i0 then Int.negSucc 0
      else evalCoreD gc rhs_base b aux hLb tc ts

def boxUpLD (b : PureBox5) (coord : Nat) (mid : Int) : Option PureBox5 :=
  match coord with
  | 0 => if intLeD b.m_lo mid && intLeD mid b.m_hi then some { b with m_hi := mid } else none
  | 1 => if intLeD b.e_lo mid && intLeD mid b.e_hi then some { b with e_hi := mid } else none
  | 2 => if intLeD b.h_lo mid && intLeD mid b.h_hi then some { b with h_hi := mid } else none
  | 3 => if intLeD b.p_lo mid && intLeD mid b.p_hi then some { b with p_hi := mid } else none
  | 4 => if intLeD b.s_lo mid && intLeD mid b.s_hi then some { b with s_hi := mid } else none
  | _ => none

def boxUpRD (b : PureBox5) (coord : Nat) (mid : Int) : Option PureBox5 :=
  match coord with
  | 0 => if intLeD b.m_lo mid && intLeD mid b.m_hi then some { b with m_lo := mid } else none
  | 1 => if intLeD b.e_lo mid && intLeD mid b.e_hi then some { b with e_lo := mid } else none
  | 2 => if intLeD b.h_lo mid && intLeD mid b.h_hi then some { b with h_lo := mid } else none
  | 3 => if intLeD b.p_lo mid && intLeD mid b.p_hi then some { b with p_lo := mid } else none
  | 4 => if intLeD b.s_lo mid && intLeD mid b.s_hi then some { b with s_lo := mid } else none
  | _ => none

def unpackModeW (mw : Nat) : Nat × Int × Int :=
  sNat (Nat.mod mw 1024) fun c_idx =>
  sNat (Nat.div mw 1024) fun mw10 =>
  sInt (Int.ofNat (Nat.mod mw10 1048576)) fun tc =>
  sInt (Int.ofNat (Nat.div mw10 1048576)) fun ts =>
  (c_idx, tc, ts)

def unpackSplitW (w : Nat) : Nat × Int :=
  sNat (Nat.div w 8) fun w3 =>
  sNat (Nat.mod w3 8) fun coord =>
  sInt (Int.sub (Int.ofNat (Nat.div w3 8)) (Int.ofNat 16777216)) fun mid =>
  (coord, mid)

def unpackTanW (w : Nat) : Int × Int :=
  sNat (Nat.div w 8) fun w3 =>
  sInt (Int.sub (Int.ofNat (Nat.mod w3 8192)) (Int.ofNat 4096)) fun u_m =>
  sInt (Int.sub (Int.ofNat (Nat.mod (Nat.div w3 8192) 16777216)) (Int.ofNat 8388608)) fun rho_m =>
  (u_m, rho_m)

def unpackUniformW (w : Nat) : Nat × Int × Int :=
  sNat (Nat.div w 1099511627776) fun w40 =>
  sNat (Nat.mod w40 1024) fun c_idx =>
  sNat (Nat.div w40 1024) fun w50 =>
  sInt (Int.ofNat (Nat.mod w50 1048576)) fun tc =>
  sInt (Int.ofNat (Nat.div w50 1048576)) fun ts =>
  (c_idx, tc, ts)

def checkModesPure (tbl : List PureCertEntry) (b : PureBox5) (aux : PureAux)
    (hLb : Int) : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, ws => some ws
  | _, _ + 1, [] => none
  | idx, rem + 1, mw :: rest =>
      let (c_idx, tc, ts) := unpackModeW mw
      match listLookup tbl c_idx with
      | none => none
      | some gc =>
          if intLtD i0 (evalModeD gc idx b aux hLb tc ts) then
            sNat (Nat.add idx 1) fun idx1 =>
            checkModesPure tbl b aux hLb idx1 rem rest
          else none

def checkPureStream (tbl : List PureCertEntry) (a_i b_i : Int) :
    Nat → PureBox5 → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, b, w :: rest =>
      sNat (Nat.mod w 8) fun tag =>
      if Nat.beq tag 0 then
        let (coord, mid) := unpackSplitW w
        match boxUpLD b coord mid, boxUpRD b coord mid with
        | some bl, some br =>
            match checkPureStream tbl a_i b_i fuel bl rest with
            | none => none
            | some rest1 => checkPureStream tbl a_i b_i fuel br rest1
        | _, _ => none
      else if Nat.beq tag 1 then
        let reason : Nat := Nat.div w 8
        match boxAuxD b a_i b_i with
        | Sum.inl r_act => if Nat.beq r_act reason then some rest else none
        | Sum.inr _ => none
      else if Nat.beq tag 2 then
        let (u_m, rho_m) := unpackTanW w
        if !(Nat.ble u_m.natAbs 1000) then none
        else
          match boxAuxD b a_i b_i with
          | Sum.inl _ => none
          | Sum.inr aux =>
              if intLtD aux.H_max (hTanD b u_m rho_m) then some rest else none
      else if Nat.beq tag 3 then
        let (u_m, rho_m) := unpackTanW w
        let (c_idx, tc, ts) := unpackUniformW w
        if !(Nat.ble u_m.natAbs 1000) || intLeD tc i0 || intLeD ts i0 then none
        else
          match listLookup tbl c_idx with
          | some gc =>
              match gc.mx with
              | some mx =>
                  match boxAuxD b a_i b_i with
                  | Sum.inl _ => none
                  | Sum.inr aux =>
                      sInt (intMaxD i0 (hTanD b u_m rho_m)) fun hLb =>
                      if intLtD i0 (evalCoreD gc mx b aux hLb tc ts) then
                        some rest
                      else none
              | none => none
          | none => none
      else if Nat.beq tag 4 then
        let (u_m, rho_m) := unpackTanW w
        if !(Nat.ble u_m.natAbs 1000) then none
        else
          match boxAuxD b a_i b_i with
          | Sum.inl _ => none
          | Sum.inr aux =>
              sInt (intMaxD i0 (hTanD b u_m rho_m)) fun hLb =>
              checkModesPure tbl b aux hLb 0 41 rest
      else none

def uDivLin : Nat → Nat → List Nat
  | 0, _ => []
  | Nat.succ n, cur =>
      sNat (Nat.mod cur 79228162514264337593543950336) fun lo =>
      sNat (Nat.div cur 79228162514264337593543950336) fun hi =>
      lo :: uDivLin n hi

def uDivTree : Nat → Nat → Nat → List Nat
  | 0, n, cur => uDivLin n cur
  | Nat.succ depth, n, cur =>
      if Nat.ble n 1 then uDivLin n cur
      else
        sNat (Nat.div n 2) fun h =>
        sNat (Nat.pow 79228162514264337593543950336 h) fun base =>
        sNat (Nat.mod cur base) fun lo =>
        sNat (Nat.div cur base) fun hi =>
        sNat (Nat.sub n h) fun nh =>
        uDivTree depth h lo ++ uDivTree depth nh hi

def uDivBlobs : List (Nat × Nat) → List Nat
  | [] => []
  | (cnt, blob) :: rest => uDivTree 10 cnt blob ++ uDivBlobs rest

inductive PureSpineProof (tbl : List PureCertEntry) (a_i b_i : Int) : PureBox5 → Prop where
  | split {b bl br : PureBox5} (coord : Nat) (mid : Int)
      (hL : boxUpLD b coord mid = some bl)
      (hR : boxUpRD b coord mid = some br)
      (pL : PureSpineProof tbl a_i b_i bl)
      (pR : PureSpineProof tbl a_i b_i br) :
      PureSpineProof tbl a_i b_i b
  | shard {b : PureBox5} (fuel : Nat) (ws : List Nat)
      (hok : checkPureStream tbl a_i b_i fuel b ws = some []) :
      PureSpineProof tbl a_i b_i b

end TruthMines.HigherMahlerMeasure.PureStream
