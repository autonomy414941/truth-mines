import TruthMines.UnconditionalPrimeGaps.Witness49BgCert

/-!
# GMP-Primitive Kernel Evaluators and Certified `43..49`-Fold Background Tubes

Provides sign-magnitude `Nat`-primitive evaluators (`SInt`, `sBuildRectMatRaw`, `fastPackCols`,
`fastApplyRectConv`) proven equal to `buildRectMat` and `applyRectConv`, avoiding Peano
`Nat.succ` wrapping and `Int` WHNF cache overhead during kernel reduction, and certifies `48`-mode
`S_R = 88` polynomial tubes (`radius < 10⁻¹²`) for `conv0Pow (siteJ1 g49 φ49 0 0) (42 + i)` (`i < 7`).
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: `Nat.beq`-Forced Combinators and Sign-Magnitude `SInt` Primitives -/

def forceNatB (n : ℕ) : Option ℕ :=
  if n == 0 then some 0 else some n

@[simp] lemma forceNatB_eq (n : ℕ) : forceNatB n = some n := by
  unfold forceNatB
  split_ifs with h
  · exact congrArg some (beq_iff_eq.mp h).symm
  · rfl

def forceNatBList : List ℕ → Option (List ℕ)
  | [] => some []
  | n :: ns =>
      optBind (forceNatB n) none fun vn =>
      optBind (forceNatBList ns) none fun vns =>
      some (vn :: vns)

@[simp] lemma forceNatBList_eq (ns : List ℕ) : forceNatBList ns = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [forceNatBList, ih]

def forceOptNatBList (x : Option (List ℕ)) : Option (Option (List ℕ)) :=
  match x with
  | none => some none
  | some ns => optBind (forceNatBList ns) none fun v => some (some v)

@[simp] lemma forceOptNatBList_eq (x : Option (List ℕ)) : forceOptNatBList x = some x := by
  cases x <;> simp [forceOptNatBList]

def forceIntB (z : ℤ) : Option ℤ :=
  if z == 0 then some 0 else some z

@[simp] lemma forceIntB_eq (z : ℤ) : forceIntB z = some z := by
  unfold forceIntB
  split_ifs with h
  · exact congrArg some (beq_iff_eq.mp h).symm
  · rfl

def forceIntBList : List ℤ → Option (List ℤ)
  | [] => some []
  | z :: zs =>
      optBind (forceIntB z) none fun vz =>
      optBind (forceIntBList zs) none fun vzs =>
      some (vz :: vzs)

@[simp] lemma forceIntBList_eq (zs : List ℤ) : forceIntBList zs = some zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [forceIntBList, ih]

def forceColBListOpt : List (List ℤ) → Option (List (List ℤ))
  | [] => some []
  | c :: cs =>
      optBind (forceIntBList c) none fun vc =>
      optBind (forceColBListOpt cs) none fun vcs =>
      some (vc :: vcs)

@[simp] lemma forceColBListOpt_eq (cs : List (List ℤ)) : forceColBListOpt cs = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [forceColBListOpt, ih]

inductive SInt : Type
  | pos : ℕ → SInt
  | neg : ℕ → SInt

@[inline] def normNeg (m : ℕ) : SInt :=
  if m == 0 then SInt.pos 0 else SInt.neg m

def normS : SInt → SInt
  | .pos a => if a == 0 then .pos 0 else .pos a
  | .neg a => if a == 0 then .pos 0 else .neg a

def forceSInt (x : SInt) : Option SInt :=
  match x with
  | .pos a => if a == 0 then some (.pos 0) else some (.pos a)
  | .neg a => if a == 0 then some (.pos 0) else some (.neg a)

@[simp] lemma forceSInt_eq (x : SInt) : forceSInt x = some (normS x) := by
  cases x <;> dsimp [forceSInt, normS] <;> split_ifs <;> rfl

def forceSList : List SInt → Option (List SInt)
  | [] => some []
  | x :: xs =>
      optBind (forceSInt x) none fun vx =>
      optBind (forceSList xs) none fun vxs =>
      some (vx :: vxs)

@[simp] lemma forceSList_eq (xs : List SInt) : forceSList xs = some (xs.map normS) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [forceSList, ih]

def ofIntS : ℤ → SInt
  | .ofNat n => SInt.pos n
  | .negSucc n => SInt.neg (n + 1)

def toIntS : SInt → ℤ
  | .pos n => Int.ofNat n
  | .neg n => -Int.ofNat n

@[simp] lemma toIntS_ofIntS (z : ℤ) : toIntS (ofIntS z) = z := by
  cases z <;> rfl

@[simp] lemma toIntS_normNeg (m : ℕ) : toIntS (normNeg m) = -(m : ℤ) := by
  unfold normNeg
  split_ifs with h
  · have hm : m = 0 := beq_iff_eq.mp h
    subst hm; rfl
  · rfl

@[simp] lemma toIntS_normS (x : SInt) : toIntS (normS x) = toIntS x := by
  cases x with
  | pos a =>
      dsimp [normS, toIntS]
      split_ifs with h
      · have ha : a = 0 := beq_iff_eq.mp h; subst ha; rfl
      · rfl
  | neg a =>
      dsimp [normS, toIntS]
      split_ifs with h
      · have ha : a = 0 := beq_iff_eq.mp h; subst ha; rfl
      · rfl

def sMag : SInt → ℕ
  | .pos n => n
  | .neg n => n

@[simp] lemma sMag_normS (x : SInt) : sMag (normS x) = sMag x := by
  cases x with
  | pos a =>
      dsimp [normS, sMag]
      split_ifs with h
      · exact (beq_iff_eq.mp h).symm
      · rfl
  | neg a =>
      dsimp [normS, sMag]
      split_ifs with h
      · exact (beq_iff_eq.mp h).symm
      · rfl

lemma sMag_eq_natAbs (x : SInt) : sMag x = (toIntS x).natAbs := by
  cases x with
  | pos a => simp [sMag, toIntS]
  | neg a =>
      change a = (-(a : ℤ)).natAbs
      rw [Int.natAbs_neg, Int.natAbs_natCast]

def sNeg : SInt → SInt
  | .pos n => normNeg n
  | .neg n => SInt.pos n

@[simp] lemma toIntS_sNeg (x : SInt) : toIntS (sNeg x) = -toIntS x := by
  cases x with
  | pos n => dsimp [sNeg]; rw [toIntS_normNeg]; rfl
  | neg n => dsimp [sNeg, toIntS]; simp

def sAdd : SInt → SInt → SInt
  | .pos a, .pos b => SInt.pos (a + b)
  | .neg a, .neg b => normNeg (a + b)
  | .pos a, .neg b => if Nat.ble b a then SInt.pos (a - b) else SInt.neg (b - a)
  | .neg a, .pos b => if Nat.ble a b then SInt.pos (b - a) else SInt.neg (a - b)

@[simp] lemma toIntS_sAdd (x y : SInt) : toIntS (sAdd x y) = toIntS x + toIntS y := by
  cases x with
  | pos a =>
      cases y with
      | pos b => simp [sAdd, toIntS]
      | neg b =>
          dsimp [sAdd]
          split_ifs with h
          · have hle : b ≤ a := Nat.ble_eq.mp h
            dsimp [toIntS]; change ((a - b : ℕ) : ℤ) = (a : ℤ) + -(b : ℤ); omega
          · have hlt : a < b := not_le.mp (fun hle => h (Nat.ble_eq.mpr hle))
            dsimp [toIntS]; change -((b - a : ℕ) : ℤ) = (a : ℤ) + -(b : ℤ); omega
  | neg a =>
      cases y with
      | pos b =>
          dsimp [sAdd]
          split_ifs with h
          · have hle : a ≤ b := Nat.ble_eq.mp h
            dsimp [toIntS]; change ((b - a : ℕ) : ℤ) = -(a : ℤ) + (b : ℤ); omega
          · have hlt : b < a := not_le.mp (fun hle => h (Nat.ble_eq.mpr hle))
            dsimp [toIntS]; change -((a - b : ℕ) : ℤ) = -(a : ℤ) + (b : ℤ); omega
      | neg b =>
          dsimp [sAdd]; rw [toIntS_normNeg]; dsimp [toIntS]
          change -((a + b : ℕ) : ℤ) = -(a : ℤ) + -(b : ℤ); omega

def sSub (x y : SInt) : SInt := sAdd x (sNeg y)

@[simp] lemma toIntS_sSub (x y : SInt) : toIntS (sSub x y) = toIntS x - toIntS y := by
  unfold sSub; rw [toIntS_sAdd, toIntS_sNeg]; ring

def sMul : SInt → SInt → SInt
  | .pos a, .pos b => SInt.pos (a * b)
  | .neg a, .neg b => SInt.pos (a * b)
  | .pos a, .neg b => normNeg (a * b)
  | .neg a, .pos b => normNeg (a * b)

@[simp] lemma toIntS_sMul (x y : SInt) : toIntS (sMul x y) = toIntS x * toIntS y := by
  cases x with
  | pos a =>
      cases y with
      | pos b => simp [sMul, toIntS]
      | neg b => dsimp [sMul]; rw [toIntS_normNeg]; dsimp [toIntS]; simp
  | neg a =>
      cases y with
      | pos b => dsimp [sMul]; rw [toIntS_normNeg]; dsimp [toIntS]; simp
      | neg b => simp [sMul, toIntS]

def sEdivNat (x : SInt) (d : ℕ) : SInt :=
  match x with
  | .pos a => SInt.pos (a / d)
  | .neg a => if a == 0 then SInt.pos 0 else SInt.neg ((a + d - 1) / d)

lemma toIntS_sEdivNat (x : SInt) {d : ℕ} (hd : 0 < d) :
    toIntS (sEdivNat x d) = toIntS x / (d : ℤ) := by
  cases x with
  | pos _ => rfl
  | neg a =>
      dsimp [sEdivNat]
      split_ifs with ha0
      · have ha : a = 0 := beq_iff_eq.mp ha0
        subst ha; simp [toIntS]
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h => ha0 (beq_iff_eq.mpr h))
        change -(((a + d - 1) / d : ℕ) : ℤ) = -(a : ℤ) / (d : ℤ)
        set q := (a - 1) / d
        set r := (a - 1) % d
        have hdm : d * q + r = a - 1 := Nat.div_add_mod (a - 1) d
        have hr_lt : r < d := Nat.mod_lt (a - 1) hd
        have hq_eq : (a + d - 1) / d = q + 1 := by
          have hrew : a + d - 1 = r + d * (q + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hrew, Nat.add_mul_div_left r (q + 1) hd, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
        rw [hq_eq]
        have hdZ_ne : (d : ℤ) ≠ 0 := (Int.natCast_pos.mpr hd).ne'
        have hdecomp : -(a : ℤ) = ((d - 1 - r : ℕ) : ℤ) + (d : ℤ) * (-((q + 1 : ℕ) : ℤ)) := by
          have hdmZ : ((d * q : ℕ) : ℤ) + (r : ℤ) = ((a - 1 : ℕ) : ℤ) := by exact_mod_cast hdm
          rw [Nat.cast_mul] at hdmZ
          have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Int.ofNat_sub ha_pos
          have hdr1 : ((d - 1 - r : ℕ) : ℤ) = (d : ℤ) - 1 - (r : ℤ) := by omega
          rw [ha1] at hdmZ
          rw [hdr1]
          push_cast
          linarith
        rw [hdecomp, Int.add_mul_ediv_left _ _ hdZ_ne]
        have h0 : ((d - 1 - r : ℕ) : ℤ) / (d : ℤ) = 0 :=
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : d - 1 - r < d))
        rw [h0, zero_add]

/-! ## Section 2: `SInt` Vector Operations, `sPolyInt`, and `sBuildRectMat` Equivalence -/

def sVecAdd : List SInt → List SInt → List SInt
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => sAdd a b :: sVecAdd as bs

def sVecScale (c : SInt) : List SInt → List SInt
  | [] => []
  | a :: as => sMul c a :: sVecScale c as

def sVecSub (as bs : List SInt) : List SInt :=
  sVecAdd as (bs.map sNeg)

def sL1Nat : List SInt → ℕ
  | [] => 0
  | a :: as => sMag a + sL1Nat as

def sShiftDownErr (eHi sh : ℕ) (cHi cLo : List SInt) : ℕ :=
  ceilDivNat (eHi + sL1Nat (sVecSub cHi (sVecScale (.pos (fastPow2 sh)) cLo))) (fastPow2 sh)

def sPadTake : ℕ → List SInt → List SInt
  | 0, _ => []
  | m + 1, [] => .pos 0 :: sPadTake m []
  | m + 1, x :: xs => x :: sPadTake m xs

@[simp] lemma map_toIntS_normS (xs : List SInt) :
    (xs.map normS).map toIntS = xs.map toIntS := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma map_toIntS_sVecAdd :
    ∀ (as bs : List SInt), (sVecAdd as bs).map toIntS = chebAddZ (as.map toIntS) (bs.map toIntS)
  | [], bs => by simp [sVecAdd, chebAddZ]
  | a :: as, [] => by simp [sVecAdd, chebAddZ]
  | a :: as, b :: bs => by simp [sVecAdd, chebAddZ, map_toIntS_sVecAdd as bs]

lemma map_toIntS_sVecScale (c : SInt) :
    ∀ (as : List SInt), (sVecScale c as).map toIntS = chebScaleZ (toIntS c) (as.map toIntS)
  | [] => rfl
  | a :: as => by simp [sVecScale, chebScaleZ, map_toIntS_sVecScale c as]

lemma map_toIntS_sNeg :
    ∀ (as : List SInt), (as.map sNeg).map toIntS = chebScaleZ (-1) (as.map toIntS)
  | [] => rfl
  | a :: as => by
      simp only [List.map_cons, chebScaleZ, toIntS_sNeg, map_toIntS_sNeg as]
      congr 1; ring

lemma sL1Nat_eq : ∀ (as : List SInt), sL1Nat as = chebL1Nat (as.map toIntS)
  | [] => rfl
  | a :: as => by simp [sL1Nat, chebL1Nat, sMag_eq_natAbs, sL1Nat_eq as]

lemma sShiftDownErr_eq (eHi sh : ℕ) (cHi cLo : List SInt) :
    sShiftDownErr eHi sh cHi cLo = shiftDownErr eHi sh (cHi.map toIntS) (cLo.map toIntS) := by
  unfold sShiftDownErr shiftDownErr sVecSub chebSubZ
  rw [sL1Nat_eq, map_toIntS_sVecAdd, map_toIntS_sNeg, map_toIntS_sVecScale]
  rfl

lemma map_toIntS_sPadTake :
    ∀ (n : ℕ) (cs : List SInt), (sPadTake n cs).map toIntS = padTakeZ n (cs.map toIntS)
  | 0, _ => rfl
  | m + 1, [] => by simp [sPadTake, padTakeZ, toIntS, map_toIntS_sPadTake m []]
  | m + 1, x :: xs => by simp [sPadTake, padTakeZ, map_toIntS_sPadTake m xs]

def sFinishPolyInt (c0 : SInt) (rev_hi : List SInt) : List SInt :=
  match rev_hi.reverse with
  | [] => [c0]
  | a0 :: rest => sAdd a0 c0 :: rest

lemma map_toIntS_sFinishPolyInt (c0 : SInt) (rev_hi : List SInt) :
    (sFinishPolyInt c0 rev_hi).map toIntS = finishPolyInt (toIntS c0) (rev_hi.map toIntS) := by
  unfold sFinishPolyInt finishPolyInt
  rw [← List.map_reverse]
  cases rev_hi.reverse with
  | nil => rfl
  | cons a0 rest => simp

def sPolyIntStep (num : SInt) (den : ℕ) : ℕ → List SInt → SInt → List SInt → List SInt
  | _, [], c0, rev_hi => sFinishPolyInt c0 rev_hi
  | 0, c :: cs, c0, rev_hi =>
      optBind (forceSInt (sEdivNat (sMul num c) den)) [] fun vq =>
      optBind (forceSInt (sAdd c0 vq)) [] fun vc0 =>
      sPolyIntStep num den 1 cs vc0 (vq :: rev_hi)
  | 1, c :: cs, c0, rev_hi =>
      optBind (forceSInt (sEdivNat (sMul num c) (4 * den))) [] fun vq =>
      optBind (forceSInt (sSub c0 vq)) [] fun vc0 =>
      sPolyIntStep num den 2 cs vc0 (vq :: rev_hi)
  | m + 2, c :: cs, c0, rev_hi =>
      let nc := sMul num c
      let q_hi := sEdivNat nc (2 * (m + 3) * den)
      let q_lo := sEdivNat nc (2 * (m + 1) * den)
      let nc_sgn := if (m + 2) % 2 == 0 then nc else sNeg nc
      let q_0 := sEdivNat nc_sgn ((m + 1) * (m + 3) * den)
      match rev_hi with
      | top1 :: top2 :: rest =>
          optBind (forceSInt q_hi) [] fun vq_hi =>
          optBind (forceSInt (sSub top2 q_lo)) [] fun vtop2 =>
          optBind (forceSInt (sSub c0 q_0)) [] fun vc0 =>
          sPolyIntStep num den (m + 3) cs vc0 (vq_hi :: top1 :: vtop2 :: rest)
      | _ => sFinishPolyInt c0 rev_hi

def sPolyInt (num : SInt) (den : ℕ) (cs : List SInt) : List SInt :=
  sPolyIntStep num den 0 cs (.pos 0) [.pos 0]

private lemma map_toIntS_sPolyIntStep (num : SInt) {den : ℕ} (hden : 0 < den) :
    ∀ (cs : List SInt) (k : ℕ) (c0 : SInt) (rev_hi : List SInt),
      (sPolyIntStep num den k cs c0 rev_hi).map toIntS =
        let res := polyIntStep (toIntS num) den k (cs.map toIntS) (toIntS c0) (rev_hi.map toIntS)
        finishPolyInt res.1 res.2
  | [], _, c0, rev_hi => by
      simp only [sPolyIntStep, polyIntStep, List.map_nil]
      exact map_toIntS_sFinishPolyInt c0 rev_hi
  | c :: cs, 0, c0, rev_hi => by
      simp only [sPolyIntStep, polyIntStep, List.map_cons, forceSInt_eq, optBind_some]
      rw [map_toIntS_sPolyIntStep num hden cs 1]
      simp [toIntS_sEdivNat _ hden]
  | c :: cs, 1, c0, rev_hi => by
      simp only [sPolyIntStep, polyIntStep, List.map_cons, forceSInt_eq, optBind_some]
      rw [map_toIntS_sPolyIntStep num hden cs 2]
      have h4 : 0 < 4 * den := by omega
      simp [toIntS_sEdivNat _ h4]
  | c :: cs, m + 2, c0, rev_hi => by
      rcases rev_hi with _ | ⟨top1, _ | ⟨top2, rest⟩⟩
      · simp only [sPolyIntStep, polyIntStep, List.map_cons, List.map_nil]
        exact map_toIntS_sFinishPolyInt c0 []
      · simp only [sPolyIntStep, polyIntStep, List.map_cons, List.map_nil]
        exact map_toIntS_sFinishPolyInt c0 [top1]
      · simp only [sPolyIntStep, polyIntStep, List.map_cons, forceSInt_eq, optBind_some]
        rw [map_toIntS_sPolyIntStep num hden cs (m + 3)]
        have hhi : 0 < 2 * (m + 3) * den := Nat.mul_pos (by omega) hden
        have hlo : 0 < 2 * (m + 1) * den := Nat.mul_pos (by omega) hden
        have h0 : 0 < (m + 1) * (m + 3) * den := Nat.mul_pos (by positivity) hden
        simp only [List.map_cons, toIntS_normS, toIntS_sSub,
          toIntS_sEdivNat _ hhi, toIntS_sEdivNat _ hlo, toIntS_sEdivNat _ h0, toIntS_sMul]
        have hsgn : toIntS (if (m + 2) % 2 == 0 then sMul num c else sNeg (sMul num c)) =
            toIntS num * (if (m + 2) % 2 == 0 then (1 : ℤ) else -1) * toIntS c := by
          split_ifs <;> simp
        rw [hsgn]

lemma map_toIntS_sPolyInt (num : SInt) {den : ℕ} (hden : 0 < den) (cs : List SInt) :
    (sPolyInt num den cs).map toIntS = polyIntZ (toIntS num) den (cs.map toIntS) := by
  unfold sPolyInt polyIntZ
  rw [forceIntListPairOpt_eq]
  simpa [toIntS] using map_toIntS_sPolyIntStep num hden cs 0 (.pos 0) [.pos 0]

inductive SMat : Type
  | mk : List (List SInt) → List ℕ → SMat
  | nil : SMat

def sBuildColsTail (sh : ℕ) (padSh nRows : ℕ) :
    ℕ → ℕ → List SInt → ℕ → List SInt → ℕ → List SInt → ℕ →
      List (List SInt) → List ℕ → SMat
  | 0, _, _, _, _, _, _, _, revC, revE => SMat.mk revC.reverse revE.reverse
  | fuel + 1, k, col0, e0, p2, ep2, p1, ep1, revC, revE =>
      let ti := sPolyInt (.pos (2 * (k + 3))) 1 p1
      let ri := 4 * (k + 3) * ep1 + 3 * p1.length
      let sgn := if (k + 2) % 2 == 0 then SInt.pos 2 else SInt.neg 2
      let t_a := p2.map (fun a => sEdivNat (sMul (.pos (k + 3)) a) (k + 1))
      let t_b := col0.map (fun b => sEdivNat (sMul sgn b) (k + 1))
      let ecur := ceilDivNat ((k + 3) * ep2) (k + 1) + p2.length +
        ceilDivNat (2 * e0) (k + 1) + col0.length + ri
      optBind (forceSList (sVecAdd (sVecAdd t_a t_b) ti)) SMat.nil fun cur =>
      optBind (forceNatB ecur) SMat.nil fun vecur =>
      optBind (forceSList ((sPadTake nRows cur).map (fun x => sEdivNat x sh))) SMat.nil fun cLo =>
      optBind (forceNatB (sShiftDownErr vecur padSh cur cLo)) SMat.nil fun veLo =>
      sBuildColsTail sh padSh nRows fuel (k + 1) col0 e0 p1 ep1 cur vecur (cLo :: revC) (veLo :: revE)

private lemma sBuildColsTail_spec {sh : ℕ} (hsh : 0 < sh) (padSh nRows : ℕ) :
    ∀ (fuel k : ℕ) (col0 : List SInt) (e0 : ℕ) (p2 : List SInt) (ep2 : ℕ)
      (p1 : List SInt) (ep1 : ℕ) (revC : List (List SInt)) (revE : List ℕ),
      let recZ := buildColsRec (sh : ℤ) padSh nRows fuel k
        (col0.map toIntS, e0) (p2.map toIntS, ep2) (p1.map toIntS, ep1)
      ∃ cols es,
        sBuildColsTail sh padSh nRows fuel k col0 e0 p2 ep2 p1 ep1 revC revE = SMat.mk cols es ∧
        cols.map (fun c => c.map toIntS) = (revC.reverse.map (fun c => c.map toIntS)) ++ recZ.1 ∧
        es = revE.reverse ++ recZ.2
  | 0, _, _, _, _, _, _, _, revC, revE =>
      ⟨revC.reverse, revE.reverse, rfl, by simp [buildColsRec], by simp [buildColsRec]⟩
  | fuel + 1, k, col0, e0, p2, ep2, p1, ep1, revC, revE => by
      simp only [sBuildColsTail, buildColsRec, forceSList_eq, forceNatB_eq, optBind_some,
        forceListOpt_eq, forceNatOpt_eq, forceMatOpt_eq]
      set ti := sPolyInt (.pos (2 * (k + 3))) 1 p1
      set sgn := if (k + 2) % 2 == 0 then SInt.pos 2 else SInt.neg 2
      set t_a := p2.map (fun a => sEdivNat (sMul (.pos (k + 3)) a) (k + 1))
      set t_b := col0.map (fun b => sEdivNat (sMul sgn b) (k + 1))
      set curRaw := sVecAdd (sVecAdd t_a t_b) ti
      set cur := curRaw.map normS
      set ecur := ceilDivNat ((k + 3) * ep2) (k + 1) + p2.length +
        ceilDivNat (2 * e0) (k + 1) + col0.length + (4 * (k + 3) * ep1 + 3 * p1.length)
      set cLoRaw := (sPadTake nRows cur).map (fun x => sEdivNat x sh)
      set cLo := cLoRaw.map normS
      set eLo := sShiftDownErr ecur padSh cur cLo
      obtain ⟨cols, es, hmk, hcols, hes⟩ :=
        sBuildColsTail_spec hsh padSh nRows fuel (k + 1) col0 e0 p1 ep1 cur ecur (cLo :: revC) (eLo :: revE)
      have hk1 : 0 < k + 1 := by omega
      have hti : ti.map toIntS = polyIntZ (2 * ((k : ℤ) + 3)) 1 (p1.map toIntS) := by
        dsimp [ti]
        rw [map_toIntS_sPolyInt _ zero_lt_one]
        change polyIntZ ((2 * (k + 3) : ℕ) : ℤ) 1 (p1.map toIntS) = _
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      have hta : t_a.map toIntS = (p2.map toIntS).map (fun a => ((((k : ℤ) + 3) * a) / ((k : ℤ) + 1))) := by
        dsimp [t_a]; simp only [List.map_map, Function.comp_def]
        refine List.map_congr_left (fun a _ => ?_)
        rw [toIntS_sEdivNat _ hk1, toIntS_sMul]
        change (((k + 3 : ℕ) : ℤ) * toIntS a) / ((k + 1 : ℕ) : ℤ) = _
        simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      have hsgn : toIntS sgn = (if ((k + 2) % 2 == 0) = true then (2 : ℤ) else -2) := by
        dsimp [sgn]; split_ifs <;> rfl
      have htb : t_b.map toIntS = (col0.map toIntS).map (fun b => (((if ((k + 2) % 2 == 0) = true then (2 : ℤ) else -2) * b) / ((k : ℤ) + 1))) := by
        dsimp [t_b]; simp only [List.map_map, Function.comp_def]
        refine List.map_congr_left (fun b _ => ?_)
        rw [toIntS_sEdivNat _ hk1, toIntS_sMul, hsgn]
        simp only [Nat.cast_add, Nat.cast_one]
      have hcur : cur.map toIntS =
          chebAddZ (chebAddZ ((p2.map toIntS).map (fun a => ((((k : ℤ) + 3) * a) / ((k : ℤ) + 1))))
            ((col0.map toIntS).map (fun b => (((if ((k + 2) % 2 == 0) = true then (2 : ℤ) else -2) * b) / ((k : ℤ) + 1)))))
            (polyIntZ (2 * ((k : ℤ) + 3)) 1 (p1.map toIntS)) := by
        dsimp [cur, curRaw]
        rw [map_toIntS_normS, map_toIntS_sVecAdd, map_toIntS_sVecAdd, hta, htb, hti]
      have hecur : ecur = ceilDivNat ((k + 3) * ep2) (k + 1) + (p2.map toIntS).length +
          ceilDivNat (2 * e0) (k + 1) + (col0.map toIntS).length +
          (4 * (k + 3) * ep1 + 3 * (p1.map toIntS).length) := by
        dsimp [ecur]; simp
      have hcLo : cLo.map toIntS = (padTakeZ nRows (cur.map toIntS)).map (· / (sh : ℤ)) := by
        dsimp [cLo, cLoRaw]
        rw [map_toIntS_normS, List.map_map, ← map_toIntS_sPadTake, List.map_map]
        refine List.map_congr_left (fun x _ => ?_)
        exact toIntS_sEdivNat x hsh
      have heLo : eLo = shiftDownErr ecur padSh (cur.map toIntS) (cLo.map toIntS) :=
        sShiftDownErr_eq ecur padSh cur cLo
      refine ⟨cols, es, hmk, ?_, ?_⟩
      · rw [hcols]
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append]
        rw [hcLo, hcur, hecur]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      · rw [hes]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [heLo, hcLo, hcur, hecur]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

def sBuildRectMatRaw (j88 : List ℤ) (nCols nRows padSh : ℕ) : SMat :=
  let sh := fastPow2 padSh
  let jS := j88.map ofIntS
  optBind (forceSList (sVecScale (.pos sh) jS)) SMat.nil fun jPad =>
  optBind (forceSList (sPolyInt (.pos 66) 125 jPad)) SMat.nil fun col0 =>
  let e0 := 3 * jPad.length
  let t1 := sPolyInt (.pos 1) 1 col0
  let r1 := 2 * e0 + 3 * col0.length
  optBind (forceSList (sVecAdd (col0.map sNeg) t1)) SMat.nil fun col1 =>
  let e1 := e0 + r1
  let t2 := sPolyInt (.pos 4) 1 col1
  let r2 := 8 * e1 + 3 * col1.length
  optBind (forceSList (sVecAdd col0 t2)) SMat.nil fun col2 =>
  let e2 := e0 + r2
  optBind (forceSList ((sPadTake nRows col0).map (fun x => sEdivNat x sh))) SMat.nil fun c0Lo =>
  optBind (forceSList ((sPadTake nRows col1).map (fun x => sEdivNat x sh))) SMat.nil fun c1Lo =>
  optBind (forceSList ((sPadTake nRows col2).map (fun x => sEdivNat x sh))) SMat.nil fun c2Lo =>
  optBind (forceNatB e0) SMat.nil fun ef0 =>
  optBind (forceNatB e1) SMat.nil fun ef1 =>
  optBind (forceNatB e2) SMat.nil fun ef2 =>
  optBind (forceNatB (sShiftDownErr ef0 padSh col0 c0Lo)) SMat.nil fun e0Lo =>
  optBind (forceNatB (sShiftDownErr ef1 padSh col1 c1Lo)) SMat.nil fun e1Lo =>
  optBind (forceNatB (sShiftDownErr ef2 padSh col2 c2Lo)) SMat.nil fun e2Lo =>
  match sBuildColsTail sh padSh nRows (nCols - 3) 0 col0 ef0 col1 ef1 col2 ef2
      [c2Lo, c1Lo, c0Lo] [e2Lo, e1Lo, e0Lo] with
  | SMat.mk cols es => SMat.mk (cols.take nCols) (es.take nCols)
  | SMat.nil => SMat.nil

theorem sBuildRectMatRaw_spec (j88 : List ℤ) (nCols nRows padSh : ℕ) :
    ∃ cols es,
      sBuildRectMatRaw j88 nCols nRows padSh = SMat.mk cols es ∧
      (cols.map (fun col => col.map toIntS), es) = buildRectMat j88 nCols nRows padSh := by
  have hsh : 0 < fastPow2 padSh := by rw [fastPow2_eq]; exact pow_pos (by norm_num) padSh
  unfold sBuildRectMatRaw buildRectMat
  simp only [forceSList_eq, forceNatB_eq, optBind_some,
    forceIntOpt_eq, forceListOpt_eq, forceNatOpt_eq, forceMatOpt_eq]
  set sh := fastPow2 padSh
  have hshZ : (sh : ℤ) = twoPowZ padSh := by unfold twoPowZ; rfl
  set jS := j88.map ofIntS
  set jPad := (sVecScale (.pos sh) jS).map normS
  set col0 := (sPolyInt (.pos 66) 125 jPad).map normS
  set e0 := 3 * jPad.length
  set col1 := (sVecAdd (col0.map sNeg) (sPolyInt (.pos 1) 1 col0)).map normS
  set e1 := e0 + (2 * e0 + 3 * col0.length)
  set col2 := (sVecAdd col0 (sPolyInt (.pos 4) 1 col1)).map normS
  set e2 := e0 + (8 * e1 + 3 * col1.length)
  set c0Lo := ((sPadTake nRows col0).map (fun x => sEdivNat x sh)).map normS
  set c1Lo := ((sPadTake nRows col1).map (fun x => sEdivNat x sh)).map normS
  set c2Lo := ((sPadTake nRows col2).map (fun x => sEdivNat x sh)).map normS
  set e0Lo := sShiftDownErr e0 padSh col0 c0Lo
  set e1Lo := sShiftDownErr e1 padSh col1 c1Lo
  set e2Lo := sShiftDownErr e2 padSh col2 c2Lo
  obtain ⟨cols, es, hmk, hcols, hes⟩ := sBuildColsTail_spec hsh padSh nRows (nCols - 3) 0
    col0 e0 col1 e1 col2 e2 [c2Lo, c1Lo, c0Lo] [e2Lo, e1Lo, e0Lo]
  rw [hmk]
  refine ⟨cols.take nCols, es.take nCols, rfl, ?_⟩
  have hjS : jS.map toIntS = j88 := by simp [jS, List.map_map, Function.comp_def]
  have hjPad : jPad.map toIntS = chebScaleZ (twoPowZ padSh) j88 := by
    dsimp [jPad]; rw [map_toIntS_normS, map_toIntS_sVecScale, hjS]; rfl
  have hcol0 : col0.map toIntS = polyIntZ 66 125 (chebScaleZ (twoPowZ padSh) j88) := by
    dsimp [col0]; rw [map_toIntS_normS, map_toIntS_sPolyInt _ (by norm_num), hjPad]; rfl
  have he0 : e0 = 3 * (chebScaleZ (twoPowZ padSh) j88).length := by
    rw [← hjPad]; dsimp [e0]; simp
  have hcol1 : col1.map toIntS = chebAddZ (chebScaleZ (-1) (col0.map toIntS)) (polyIntZ 1 1 (col0.map toIntS)) := by
    dsimp [col1]; rw [map_toIntS_normS, map_toIntS_sVecAdd, map_toIntS_sNeg, map_toIntS_sPolyInt _ zero_lt_one]; rfl
  have he1 : e1 = e0 + (2 * e0 + 3 * (col0.map toIntS).length) := by dsimp [e1]; simp
  have hcol2 : col2.map toIntS = chebAddZ (col0.map toIntS) (polyIntZ 4 1 (col1.map toIntS)) := by
    dsimp [col2]; rw [map_toIntS_normS, map_toIntS_sVecAdd, map_toIntS_sPolyInt _ zero_lt_one]; rfl
  have he2 : e2 = e0 + (8 * e1 + 3 * (col1.map toIntS).length) := by dsimp [e2]; simp
  have hc0Lo : c0Lo.map toIntS = (padTakeZ nRows (col0.map toIntS)).map (· / twoPowZ padSh) := by
    dsimp [c0Lo]; rw [map_toIntS_normS, List.map_map, ← map_toIntS_sPadTake, List.map_map, ← hshZ]
    exact List.map_congr_left (fun x _ => toIntS_sEdivNat x hsh)
  have hc1Lo : c1Lo.map toIntS = (padTakeZ nRows (col1.map toIntS)).map (· / twoPowZ padSh) := by
    dsimp [c1Lo]; rw [map_toIntS_normS, List.map_map, ← map_toIntS_sPadTake, List.map_map, ← hshZ]
    exact List.map_congr_left (fun x _ => toIntS_sEdivNat x hsh)
  have hc2Lo : c2Lo.map toIntS = (padTakeZ nRows (col2.map toIntS)).map (· / twoPowZ padSh) := by
    dsimp [c2Lo]; rw [map_toIntS_normS, List.map_map, ← map_toIntS_sPadTake, List.map_map, ← hshZ]
    exact List.map_congr_left (fun x _ => toIntS_sEdivNat x hsh)
  have he0Lo : e0Lo = shiftDownErr e0 padSh (col0.map toIntS) (c0Lo.map toIntS) := sShiftDownErr_eq _ _ _ _
  have he1Lo : e1Lo = shiftDownErr e1 padSh (col1.map toIntS) (c1Lo.map toIntS) := sShiftDownErr_eq _ _ _ _
  have he2Lo : e2Lo = shiftDownErr e2 padSh (col2.map toIntS) (c2Lo.map toIntS) := sShiftDownErr_eq _ _ _ _
  rw [List.map_take, hcols, hes]
  simp only [List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append]
  rw [hshZ, he0Lo, he1Lo, he2Lo, hc0Lo, hc1Lo, hc2Lo, hcol2, he2, hcol1, he1, hcol0, he0]

/-! ## Section 3: `Nat.beq`-Forced Packed Matrix-Vector Multiply (`fastApplyRectConv`) -/

def fastPackCols (O B R : ℕ) : List (List ℤ) → Option (List ℕ)
  | [] => some []
  | col :: cols =>
      if col.length == R then
        optBind (shiftColNat O col) none fun us =>
        optBind (fastPackCols O B R cols) none fun rest =>
        optBind (forceNatB (packNatVec B us)) none fun p =>
        some (p :: rest)
      else none

lemma fastPackCols_eq (O B R : ℕ) :
    ∀ (cols : List (List ℤ)), fastPackCols O B R cols = packColsAux O B R cols
  | [] => rfl
  | col :: cols => by
      unfold fastPackCols packColsAux
      split_ifs with h
      · rw [fastPackCols_eq O B R cols]
        cases shiftColNat O col <;> cases packColsAux O B R cols <;> simp [optBind]
      · rfl

inductive DotAccZ : Type
  | mk : ℕ → ℕ → ℤ → DotAccZ
  | err : DotAccZ

def fastDotTail : List ℤ → List ℕ → ℕ → ℕ → ℤ → DotAccZ
  | [], _, sp, sn, cs => DotAccZ.mk sp sn cs
  | _, [], sp, sn, cs => DotAccZ.mk sp sn cs
  | c :: restC, p :: restP, sp, sn, cs =>
      let cp : ℕ := if 0 ≤ c then c.toNat else 0
      let cn : ℕ := if c < 0 then (-c).toNat else 0
      optBind (forceNatB (cp * p + sp)) DotAccZ.err fun sp' =>
      optBind (forceNatB (cn * p + sn)) DotAccZ.err fun sn' =>
      optBind (forceIntB (c + cs)) DotAccZ.err fun cs' =>
      fastDotTail restC restP sp' sn' cs'

private lemma fastDotTail_eq_dotPackedPosNeg :
    ∀ (cP : List ℤ) (pcols : List ℕ) (sp sn : ℕ) (cs : ℤ),
      fastDotTail cP pcols sp sn cs =
        DotAccZ.mk (sp + (dotPackedPosNeg cP pcols).1)
          (sn + (dotPackedPosNeg cP pcols).2.1)
          (cs + (dotPackedPosNeg cP pcols).2.2)
  | [], _, sp, sn, cs => by simp [fastDotTail, dotPackedPosNeg]
  | _ :: _, [], sp, sn, cs => by simp [fastDotTail, dotPackedPosNeg]
  | c :: restC, p :: restP, sp, sn, cs => by
      simp only [fastDotTail, dotPackedPosNeg, forceNatB_eq, forceIntB_eq,
        forceAccOpt_eq, forceNatOpt_eq, forceIntOpt_eq, optBind_some,
        fastDotTail_eq_dotPackedPosNeg restC restP]
      congr 1 <;> omega

def fastUnpackSub (cSum : ℤ) (O B : ℕ) : ℕ → ℕ → ℕ → List ℤ
  | 0, _, _ => []
  | r + 1, sp, sn =>
      optBind (forceIntB (((sp % B : ℕ) : ℤ) - ((sn % B : ℕ) : ℤ) - cSum * (O : ℤ))) [] fun v =>
      optBind (forceNatB (sp / B)) [] fun qp =>
      optBind (forceNatB (sn / B)) [] fun qn =>
      v :: fastUnpackSub cSum O B r qp qn

private lemma fastUnpackSub_eq (cSum : ℤ) (O B : ℕ) :
    ∀ (r sp sn : ℕ), fastUnpackSub cSum O B r sp sn = unpackSub cSum O B r sp sn
  | 0, _, _ => rfl
  | r + 1, sp, sn => by
      simp [fastUnpackSub, unpackSub, fastUnpackSub_eq cSum O B r]

def fastLinCombCols (O B R : ℕ) (pcolsOpt : Option (List ℕ))
    (cols : List (List ℤ)) (cP : List ℤ) : List ℤ :=
  match cP with
  | [] => []
  | _ :: _ =>
      match pcolsOpt with
      | some pcols =>
          if 0 < O ∧ cP.length ≤ cols.length ∧ (chebL1Nat cP + 1) * (2 * O) ≤ B then
            match fastDotTail cP pcols 0 0 0 with
            | DotAccZ.mk sp sn cs => fastUnpackSub cs O B R sp sn
            | DotAccZ.err => linCombCols cP cols
          else linCombCols cP cols
      | none => linCombCols cP cols

lemma fastLinCombCols_eq (O B R : ℕ) (cols : List (List ℤ)) (cP : List ℤ) :
    fastLinCombCols O B R (fastPackCols O B R cols) cols cP = linCombCols cP cols := by
  rw [fastPackCols_eq, ← linCombColsFast_eq O B R cols cP]
  cases cP with
  | nil => rfl
  | cons _ _ =>
      dsimp only [fastLinCombCols, linCombColsFast]
      cases packColsAux O B R cols with
      | none => rfl
      | some pcols =>
          dsimp only
          split_ifs
          · rw [fastDotTail_eq_dotPackedPosNeg, forceAccOpt_eq]
            simp only [zero_add, fastUnpackSub_eq]
          · rfl

def fastApplyRectConv (nRows eJ l1J : ℕ) (mat : List (List ℤ) × List ℕ)
    (pcolsOpt : Option (List ℕ)) (cPFull : List ℤ) (ePFull : ℕ) : List ℤ × ℕ :=
  let nCols := mat.1.length
  optBind (forceIntBList (cPFull.take nCols)) ([], 0) fun cP =>
  optBind (forceIntB (twoPowZ 88)) ([], 0) fun sh88 =>
  optBind (forceNatB (fastPow2 88)) ([], 0) fun p88 =>
  optBind (forceNatB (shiftDownErr ePFull 0 cPFull cP)) ([], 0) fun eP =>
  let supP := chebL1Nat cP + eP
  let errJ := ceilDivNat (132 * eJ * supP) (125 * p88)
  let l1Jp := l1J + ceilDivNat (132 * eJ) 125
  let errPt := ceilDivNat (eP * l1Jp) p88
  optBind (forceIntBList (fastLinCombCols (fastPow2 100) (fastPow2 240) nRows pcolsOpt mat.1 cP)) ([], 0) fun combHi =>
  optBind (forceNatB (linCombErr cP mat.2)) ([], 0) fun ecombHi =>
  optBind (forceIntBList (combHi.map (· / sh88))) ([], 0) fun cOut =>
  optBind (forceNatB (errJ + errPt + shiftDownErr ecombHi 88 combHi cOut)) ([], 0) fun eOut =>
  (cOut, eOut)

lemma fastApplyRectConv_eq (nRows eJ l1J : ℕ) (mat : List (List ℤ) × List ℕ)
    (cPFull : List ℤ) (ePFull : ℕ) :
    fastApplyRectConv nRows eJ l1J mat
      (fastPackCols (fastPow2 100) (fastPow2 240) nRows mat.1) cPFull ePFull =
      applyRectConv eJ l1J mat cPFull ePFull := by
  delta fastApplyRectConv applyRectConv
  simp only [forceIntBList_eq, forceIntB_eq, forceNatB_eq, optBind_some, fastLinCombCols_eq]

/-! ## Section 4: Certified `W_{43..49}` Background Power Checkpoint -/

inductive TubeB : Type
  | mk : List ℤ → ℕ → TubeB

def fastStepW00N (nRows : ℕ) (mat00 : List (List ℤ) × List ℕ) (pcolsOpt : Option (List ℕ))
    (eJ00 l1J00 : ℕ) : ℕ → TubeB → TubeB
  | 0, cur => cur
  | n + 1, TubeB.mk c e =>
      match fastApplyRectConv nRows eJ00 l1J00 mat00 pcolsOpt c e with
      | (c', e') => fastStepW00N nRows mat00 pcolsOpt eJ00 l1J00 n (TubeB.mk c' e')

def fastIterW00 (nRows : ℕ) (mat00 : List (List ℤ) × List ℕ) (pcolsOpt : Option (List ℕ))
    (eJ00 l1J00 : ℕ) : ℕ → TubeB → List (List ℤ × ℕ)
  | 0, _ => []
  | fuel + 1, TubeB.mk c e =>
      optBind (forceIntBList (c.take 48)) [] fun c48 =>
      optBind (forceNatB (shiftDownErr e 0 c c48)) [] fun e48 =>
      match fastApplyRectConv nRows eJ00 l1J00 mat00 pcolsOpt c e with
      | (c', e') => (c48, e48) :: fastIterW00 nRows mat00 pcolsOpt eJ00 l1J00 fuel (TubeB.mk c' e')

def fastComputeW (c00In : List ℤ) (e00In l1In nCols nRows padSh nSkip nKeep : ℕ) :
    List (List ℤ × ℕ) :=
  optBind (forceIntBList c00In) [] fun c00 =>
  optBind (forceNatB e00In) [] fun e00 =>
  optBind (forceNatB l1In) [] fun l1_00 =>
  match sBuildRectMatRaw c00 nCols nRows padSh with
  | SMat.mk colsS es =>
      optBind (forceColBListOpt (colsS.map (fun col => col.map toIntS))) [] fun colsZ =>
      optBind (forceNatBList es) [] fun esN =>
      optBind (forceOptNatBList (fastPackCols (fastPow2 100) (fastPow2 240) nRows colsZ)) [] fun pcols00 =>
      let wStart := fastStepW00N nRows (colsZ, esN) pcols00 e00 l1_00 nSkip (TubeB.mk c00 e00)
      fastIterW00 nRows (colsZ, esN) pcols00 e00 l1_00 nKeep wStart
  | SMat.nil => []

def fastComputeW43_49 : List (List ℤ × ℕ) :=
  fastComputeW (cJ88_49 0 0) (eJ88_49 0 0) (l1Site88_49 0 0) 115 115 920 42 7

def W43_49_list : List (List ℤ × ℕ) :=
  [
    (
      [
        6652841777928627882262858, 10267520977570291441548760, 4270811925606030430515875, 378678253521883744748552, -328354237456669217525503, 20950808452073558227573,
        66276354504194707422581, -22891561146097070485743, -9834036920787761838294, 9633574678920519732221, -988643214813468487420, -2373053542231730415357,
        1375996294618542995892, 53305426382915541543, -453314345389663137211, 227213428759261071173, 16865891924419318667, -83196963493355924367,
        44785520212064636008, -557312847158167572, -14523074621878922771, 9785337075588773984, -1683828279442473090, -2131321878358400698,
        2081008603271237514, -800983542861069577, -174941874324345839, 401424357301597230, -203955358984500669, 53425090746939613,
        18173987877401539, -68259890834511617, 43721641860858301, 9845064840054559, -17388366043847435, 617592093040159,
        2701278893016523, 2052221228983940, -2196683495635463, -602762696707587, 1636270207549194, -753266250986658,
        -229852228694158, 473913005721852, -232195255031555, -26977002003425, 105845441051263, -59306672516685 ],
      305312715623991),
    (
      [
        5710509160926067750773575, 8897525771710934490052183, 3849194964777797132142642, 449110728826802501632313, -275472588873322690307500, -5063513567418817466987,
        59053910534816434621955, -13542972379497343084936, -10829720053934370714361, 7154386391455602816161, 345058747777218984225, -2172831533618048812319,
        844854584183247496214, 255915298302527643604, -383094045703754563592, 119362129229062608751, 55456868033190173033, -69213294687601246484,
        22686576163678560114, 8712129792280003162, -12862916178263602220, 5373716628033686506, 759988548638825101, -2287238105580681409,
        1329546734353881343, -171492865612912092, -359886407139510479, 303717085725375117, -85691287123966186, -12246936971027896,
        42847030542980820, -49212853117667637, 13434509211257722, 16667674535604497, -10466194930770319, -1821257773314469,
        1529914862134129, 1473755040055382, -609910443853208, -1000644975652059, 936196302735065, -76291073251946,
        -376457160264562, 284461793057447, -39243549071399, -85176328992804, 71403819901909, -15141275355219 ],
      306764338362245),
    (
      [
        4886594409648913440594643, 7682694366997562703289625, 3446637642634816906471717, 493332236501196046093505, -224693095405401655807677, -23460609206786177156608,
        50496768956506185410972, -6257003479564626025818, -10640127556337960102841, 4912877144856926634573, 1160569774478577231909, -1813743561529471980189,
        419754477033183510696, 345257935936586974723, -288683613037752422834, 38892491692164425512, 68756691272139423702, -49632732016443645864,
        6356973549576383273, 12116892951526972838, -9385191412661657341, 1899953966012277231, 1866351085384873100, -1834364868873145783,
        623154661948996876, 185863981272875566, -355537695462492854, 173173725517362898, -2809436420492417, -39503548588783334,
        39480543773512854, -25551041552068887, -3761249819745170, 14877726773415417, -4254579841165044, -2737319398125279,
        773538462566668, 859366425687925, 110289400794001, -785851969291719, 343161499076512, 204741903463833,
        -290284868705308, 102819420945436, 50269916275317, -73904750327813, 29403038495561, 8215180369589 ],
      294534679253693),
    (
      [
        4168701121739776374607656, 6610193243703542180847186, 3067235847065251745598752, 515928776237536756010511, -177629342064525142441629, -35487373673557659060637,
        41546476391473400971629, -877369695448399091738, -9686358959324819438066, 3026754213899311270114, 1567696713583125925737, -1395874189605426987994,
        109999767967927207443, 355459058855363334413, -193336156700547035879, -13699515057181182074, 65591189864703899995, -30286562989596514994,
        -3840261014673229518, 11699507907525879929, -5647063620518265975, -340348742127017754, 2034564742645535933, -1178081262201203625,
        113508429187846865, 317260370666879504, -260390584666183990, 62546383276361576, 38819054649063595, -40248039778352834,
        25068049131860172, -7372332225156660, -10035845039374072, 9711888015553795, -131049095712101, -2549470511634979,
        240983590213361, 450206114782379, 297185669825906, -435289088152123, 5814761572585, 233916264745340,
        -149107120421863, -5575980423600, 65017500224139, -40425566520471, 1436118912360, 13963794012676 ],
      281669168247436),
    (
      [
        3545335054709977745160394, 5667414734121441036636595, 2713689700218914768822530, 521110610125498187246462, -135288923934555675260716, -42365126164393214194407,
        32871934227043162733541, 2839340835589004234402, -8305934497259880859399, 1538271742229478585362, 1676718769629181566317, -987106605085882525918,
        -92887977112762141888, 317111873975592862418, -110668163746293322727, -42383238257203789688, 53589152503572420104, -14349247958307887250,
        -8834916969974202821, 9293693463343333385, -2520856590086248272, -1460064377849176015, 1680416066178227612, -570561546902282710,
        -173089175552236646, 303671904971444493, -146078774113097772, -8388404860667215, 48503294462898898, -28321467742108373,
        10490405595846225, 2741827106744513, -9672231826812232, 4559683444434643, 1824871322058330, -1802269023984420,
        -110735652941139, 226281328816192, 252849267278972, -164195755159234, -116713770219890, 159262321615573,
        -40625982085105, -44539073615030, 45516222589173, -11733894226521, -9893464627372, 10569997028397 ],
      274780644926163),
    (
      [
        3005901934139047040783794, 4842152906372318519825371, 2387541296052696054509647, 512655479156291407034371, -98196786292580563532020, -45229476301578007676324,
        24913604853263975209719, 5175965621767744921337, -6753925489142326956979, 438033976286787439983, 1586746299290674185437, -628059382575551700940,
        -206920845703248325315, 254646171174617865936, -46801502871241500763, -53034189353137010998, 38458290061132511924, -2989708808535205575,
        -10078280315232806418, 6263225567693680105, -342260592216239133, -1756718048055359896, 1133337305024130475, -127599499339926244,
        -278319979437363246, 221755923815210745, -52193452503600933, -40994597444965866, 39928561526173857, -14058501156057572,
        525488593392455, 6220638400734246, -6555983634915387, 942116481405042, 2203276027664533, -956967189551744,
        -289657346597489, 109272449418502, 155972877279826, -17169726685608, -118280486300057, 74069743386016,
        14888639490762, -42415782093409, 20606583542229, 3800756951062, -10318119355184, 5030823853797 ],
      270945830144976),
    (
      [
        2540692776546879884235312, 4122738120639913992148283, 2089390276177847796779367, 493882626707622474798534, -66506110434249757760555, -45093582547439277736375,
        17928437606671851913150, 6420486027640038240019, -5210759072250321639113, -315154753970348892257, 1379761416942684933997, -338204126685454278662,
        -253584224236390411298, 185642505209579267947, -2674389804821655852, -51707047540808084097, 23907615528765952412, 3922256512898152598,
        -9035706471012400843, 3458315961730173379, 901552875844376833, -1558677723955787870, 604861980815946012, 130382104745216398,
        -266969248312977401, 126347930319624613, 7494907212921057, -46299554610903311, 24856422128573616, -2979015480574711,
        -4204243707825286, 5754977121099726, -3207120685022476, -921632705417747, 1742714479938935, -289357437424533,
        -324037873063817, 42182763406263, 79072961220429, 36173849774243, -76698334210505, 16353734867879,
        29977771360539, -25674006219314, 3294560402486, 8231923200936, -6413332575579, 901306358397 ],
      270497442259203)
  ]

theorem fastComputeW43_49_eq : fastComputeW43_49 = W43_49_list := by decide +kernel

private lemma inChebTube_fastStepW00N (nRows : ℕ) (mat00 : List (List ℤ) × List ℕ)
    (hmat : AllColsValid 88 (evalChebScaled 88 α49 (cJ88_49 0 0)) 0 mat00.1 mat00.2) :
    ∀ (n k : ℕ) (c : List ℤ) (e : ℕ),
      InChebTube 88 α49 c e (conv0Pow (siteJ1 g49 φ49 0 0) k) →
      match fastStepW00N nRows mat00
          (fastPackCols (fastPow2 100) (fastPow2 240) nRows mat00.1)
          (eJ88_49 0 0) (l1Site88_49 0 0) n (TubeB.mk c e) with
      | TubeB.mk cOut eOut =>
          InChebTube 88 α49 cOut eOut (conv0Pow (siteJ1 g49 φ49 0 0) (k + n))
  | 0, _, _, _, hcur => by simpa [fastStepW00N] using hcur
  | n + 1, k, c, e, hcur => by
      dsimp only [fastStepW00N]
      rw [fastApplyRectConv_eq]
      have hnext := inChebTube_applyRectConv (inChebTube_siteJ1_49 0 0) (l1_siteJ1_49_bound 0 0) hmat hcur
      have hpow : conv0 (siteJ1 g49 φ49 0 0) (conv0Pow (siteJ1 g49 φ49 0 0) k) =
          conv0Pow (siteJ1 g49 φ49 0 0) (k + 1) := rfl
      rw [hpow] at hnext
      have hih := inChebTube_fastStepW00N nRows mat00 hmat n (k + 1)
        (applyRectConv (eJ88_49 0 0) (l1Site88_49 0 0) mat00 c e).1
        (applyRectConv (eJ88_49 0 0) (l1Site88_49 0 0) mat00 c e).2 hnext
      have hidx : k + 1 + n = k + (n + 1) := by omega
      rwa [hidx] at hih

private lemma inChebTube_fastIterW00 (nRows : ℕ) (mat00 : List (List ℤ) × List ℕ)
    (hmat : AllColsValid 88 (evalChebScaled 88 α49 (cJ88_49 0 0)) 0 mat00.1 mat00.2) :
    ∀ (fuel k : ℕ) (t : TubeB),
      (match t with | TubeB.mk c e => InChebTube 88 α49 c e (conv0Pow (siteJ1 g49 φ49 0 0) k)) →
      ∀ (i : ℕ) (_hi : i < fuel),
        let item := (fastIterW00 nRows mat00
          (fastPackCols (fastPow2 100) (fastPow2 240) nRows mat00.1)
          (eJ88_49 0 0) (l1Site88_49 0 0) fuel t).getD i ([], 0)
        InChebTube 88 α49 item.1 item.2 (conv0Pow (siteJ1 g49 φ49 0 0) (k + i))
  | 0, _, _, _, _, hi => nomatch hi
  | fuel + 1, k, TubeB.mk c e, hcur, 0, _ => by
      dsimp only [fastIterW00]
      rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some, fastApplyRectConv_eq]
      try simp only [List.getD_cons_zero, Nat.add_zero]
      exact hcur.shiftDown α49_pos 88 0 (c.take 48)
  | fuel + 1, k, TubeB.mk c e, hcur, i + 1, hi => by
      dsimp only [fastIterW00]
      rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some, fastApplyRectConv_eq]
      try simp only [List.getD_cons_succ]
      have hnext := inChebTube_applyRectConv (inChebTube_siteJ1_49 0 0) (l1_siteJ1_49_bound 0 0) hmat hcur
      have hpow : conv0 (siteJ1 g49 φ49 0 0) (conv0Pow (siteJ1 g49 φ49 0 0) k) =
          conv0Pow (siteJ1 g49 φ49 0 0) (k + 1) := rfl
      rw [hpow] at hnext
      have hih := inChebTube_fastIterW00 nRows mat00 hmat fuel (k + 1)
        (TubeB.mk (applyRectConv (eJ88_49 0 0) (l1Site88_49 0 0) mat00 c e).1
                  (applyRectConv (eJ88_49 0 0) (l1Site88_49 0 0) mat00 c e).2)
        hnext i (by omega)
      have hidx : k + 1 + i = k + (i + 1) := by omega
      rwa [hidx] at hih

def W43_49_data (i : Fin 7) : List ℤ × ℕ :=
  W43_49_list.getD i.1 ([], 0)

private lemma inChebTube_fastComputeW (nCols nRows padSh nSkip nKeep : ℕ)
    (i : ℕ) (hi : i < nKeep) :
    let item := (fastComputeW (cJ88_49 0 0) (eJ88_49 0 0) (l1Site88_49 0 0)
      nCols nRows padSh nSkip nKeep).getD i ([], 0)
    InChebTube 88 α49 item.1 item.2 (conv0Pow (siteJ1 g49 φ49 0 0) (nSkip + i)) := by
  dsimp only [fastComputeW]
  rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some, forceNatB_eq, optBind_some]
  obtain ⟨colsS, es, hmk, hmat_eq⟩ := sBuildRectMatRaw_spec (cJ88_49 0 0) nCols nRows padSh
  rw [hmk]
  dsimp only
  rw [forceColBListOpt_eq, optBind_some, forceNatBList_eq, optBind_some, forceOptNatBList_eq, optBind_some]
  have hmat : AllColsValid 88 (evalChebScaled 88 α49 (cJ88_49 0 0)) 0
      (colsS.map (fun col => col.map toIntS)) es := by
    have h := inChebTube_buildRectMat (cJ88_49 0 0) nCols nRows padSh
    rw [← hmat_eq] at h
    exact h
  have hw0 : InChebTube 88 α49 (cJ88_49 0 0) (eJ88_49 0 0)
      (conv0Pow (siteJ1 g49 φ49 0 0) 0) := inChebTube_siteJ1_49 0 0
  have hwS := inChebTube_fastStepW00N nRows (colsS.map (fun col => col.map toIntS), es)
    hmat nSkip 0 (cJ88_49 0 0) (eJ88_49 0 0) hw0
  simp only [Nat.zero_add] at hwS
  exact inChebTube_fastIterW00 nRows (colsS.map (fun col => col.map toIntS), es)
    hmat nKeep nSkip _ hwS i hi

lemma inChebTube_of_pair_eq {S : ℕ} {α : ℝ} {p1 p2 : List ℤ × ℕ} {f : ℝ → ℝ}
    (hp : p1 = p2) (h : InChebTube S α p1.1 p1.2 f) : InChebTube S α p2.1 p2.2 f :=
  hp ▸ h

theorem inChebTube_W43_49 (i : Fin 7) :
    InChebTube 88 α49 (W43_49_data i).1 (W43_49_data i).2
      (conv0Pow (siteJ1 g49 φ49 0 0) (42 + i.1)) :=
  inChebTube_of_pair_eq
    (congrArg (fun l => l.getD i.1 ([], 0)) fastComputeW43_49_eq)
    (inChebTube_fastComputeW 115 115 920 42 7 i.1 i.2)

end TruthMines.UnconditionalPrimeGaps
