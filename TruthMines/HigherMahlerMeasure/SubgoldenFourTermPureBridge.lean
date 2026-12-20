import TruthMines.HigherMahlerMeasure.SubgoldenFourTermFastKron
import TruthMines.HigherMahlerMeasure.SubgoldenFourTermPureStream

/-!
# Soundness Bridge from Zero-Import `PureStream` to `SpineProofSigma`

Proves exact equivalence between the zero-Mathlib `Init`-only `PureStream.checkPureStream` /
`PureStream.PureSpineProof` verifier and `checkPackedStreamSigma` / `SpineProofSigma`, plus
`compile_cert_of_fast` bypassing `rw` / `kabstract` on SOS literal blobs.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open PureStream

/-- Direct `compileFullCert` wrapper bypassing `rw` / `kabstract` on large SOS literal blobs. -/
theorem compile_cert_of_fast (fc : FullCertData) (gc : GroupedCertSigma)
    (hfast : compileFullCertFast fc = some gc) :
    compileFullCert fc = some gc :=
  (compileFullCertFast_eq fc).symm.trans hfast

/-- Convert `Box5Sigma` to `PureBox5`. -/
def toPureBox (b : Box5Sigma) : PureBox5 :=
  ⟨b.m_lo, b.m_hi, b.e_lo, b.e_hi, b.h_lo, b.h_hi, b.p_lo, b.p_hi, b.s_lo, b.s_hi⟩

/-- Convert `PureBox5` back to `Box5Sigma`. -/
def ofPureBox (b : PureBox5) : Box5Sigma :=
  ⟨b.m_lo, b.m_hi, b.e_lo, b.e_hi, b.h_lo, b.h_hi, b.p_lo, b.p_hi, b.s_lo, b.s_hi⟩

@[simp] private lemma ofPureBox_toPureBox (b : Box5Sigma) : ofPureBox (toPureBox b) = b := by
  cases b; rfl

@[simp] private lemma toPureBox_ofPureBox (b : PureBox5) : toPureBox (ofPureBox b) = b := by
  cases b; rfl

/-- Convert `BoxAuxSigma` to `PureAux`. -/
def toPureAux (a : BoxAuxSigma) : PureAux :=
  ⟨a.e_bud_hi, a.m2_lo, a.m2_hi, a.H_max, a.W_max⟩

/-- Convert `(gc, mx)` into a `PureCertEntry`. -/
def toPureCertEntry (gc : GroupedCertSigma) (mx : Option ℤ) : PureCertEntry :=
  { a_i := gc.a_i, b_i := gc.b_i,
    pk0_u := gc.pk0_u, ca0_u := gc.ca0_u, cb0_u := gc.cb0_u,
    C2_u := gc.C2_u, lam_u := gc.lam_u,
    c_invM1 := gc.c_invM1, c_invM2 := gc.c_invM2,
    c_invM3 := gc.c_invM3, c_invM4 := gc.c_invM4, c_invM6 := gc.c_invM6,
    c_hka := gc.c_hka, c_hkb := gc.c_hkb, c_Phik := gc.c_Phik,
    c_sch_lb := gc.c_sch_lb, c_sch_ub := gc.c_sch_ub,
    c_sch_rad_tot := gc.c_sch_rad_tot, c_sch_shift_tot := gc.c_sch_shift_tot,
    mx := mx, rhsList := gc.rhs_41_d2.toList }

/-- Convert paired certificate + `rhsMax` lists into `List PureCertEntry`. -/
def buildPureTbl : List GroupedCertSigma → List (Option ℤ) → List PureCertEntry
  | [], [] => []
  | gc :: gcs, mx :: mxs => toPureCertEntry gc mx :: buildPureTbl gcs mxs
  | _, _ => []

private lemma listLookup_eq_getElem? {α : Type} :
    ∀ (xs : List α) (i : Nat), listLookup xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => listLookup_eq_getElem? xs n

private lemma listLookup_array_toList {α : Type} (a : Array α) (i : Nat) :
    listLookup a.toList i = a[i]? := by
  rw [listLookup_eq_getElem?, Array.getElem?_toList]

private lemma listLookup_buildPureTbl :
    ∀ (gcs : List GroupedCertSigma) (mxs : List (Option ℤ)) (i : Nat),
      gcs.length = mxs.length →
      listLookup (buildPureTbl gcs mxs) i =
        match listLookup gcs i, listLookup mxs i with
        | some gc, some mx => some (toPureCertEntry gc mx)
        | _, _ => none
  | [], [], i, _ => by cases i <;> rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: gcs, _ :: mxs, n + 1, h => listLookup_buildPureTbl gcs mxs n (Nat.succ.inj h)

private lemma intNonnegD_eq (z : ℤ) : intNonnegD z = decide (0 ≤ z) := by
  cases z <;> rfl

private lemma intAdd_eq (a b : ℤ) : Int.add a b = a + b := rfl
private lemma intSub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
private lemma intMul_eq (a b : ℤ) : Int.mul a b = a * b := rfl
private lemma intEdiv_eq (a b : ℤ) : Int.ediv a b = a / b := rfl
private lemma intNeg_eq (a : ℤ) : Int.neg a = -a := rfl

private lemma intLeD_eq (x y : ℤ) : intLeD x y = decide (x ≤ y) := by
  unfold intLeD
  rw [intSub_eq, intNonnegD_eq]
  by_cases h : x ≤ y
  · rw [decide_eq_true h, decide_eq_true (by omega : 0 ≤ y - x)]
  · rw [decide_eq_false h, decide_eq_false (by omega : ¬(0 ≤ y - x))]

private lemma intLtD_eq (x y : ℤ) : intLtD x y = decide (x < y) := by
  unfold intLtD
  rw [intSub_eq, intSub_eq, intNonnegD_eq]
  change decide (0 ≤ y - x - 1) = decide (x < y)
  by_cases h : x < y
  · rw [decide_eq_true h, decide_eq_true (by omega : 0 ≤ y - x - 1)]
  · rw [decide_eq_false h, decide_eq_false (by omega : ¬(0 ≤ y - x - 1))]

private lemma intMinD_eq (x y : ℤ) : intMinD x y = min x y := by
  unfold intMinD
  rw [intLeD_eq]
  by_cases h : x ≤ y
  · rw [decide_eq_true h, min_eq_left h]; rfl
  · rw [decide_eq_false h, min_eq_right (by omega : y ≤ x)]; rfl

private lemma intMaxD_eq (x y : ℤ) : intMaxD x y = max x y := by
  unfold intMaxD
  rw [intLeD_eq]
  by_cases h : x ≤ y
  · rw [decide_eq_true h, max_eq_right h]; rfl
  · rw [decide_eq_false h, max_eq_left (by omega : y ≤ x)]; rfl

private lemma sNat_eq {α : Type} (n : Nat) (k : Nat → α) : sNat n k = k n := by
  unfold sNat; cases Nat.ble n 0 <;> rfl

private lemma sInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : sInt z k = k z := by
  cases z with
  | ofNat n => dsimp only [sInt]; cases Nat.ble n 0 <;> rfl
  | negSucc n => dsimp only [sInt]; cases Nat.ble n 0 <;> rfl

private lemma nat_and_pow (x k m : ℕ) (hm : 2 ^ k = m) :
    Nat.mod x m = x &&& (m - 1) := by
  subst hm
  exact (Nat.and_two_pow_sub_one_eq_mod x k).symm

private lemma nat_shr_pow (x k m : ℕ) (hm : 2 ^ k = m) :
    Nat.div x m = x >>> k := by
  subst hm
  exact (Nat.shiftRight_eq_div_pow x k).symm

private lemma nat_div_div (x a b : ℕ) :
    Nat.div (Nat.div x a) b = Nat.div x (a * b) :=
  Nat.div_div_eq_div_mul x a b

private lemma unpackModeW_eq (mw : Nat) : unpackModeW mw = unpackModeWord mw := by
  unfold unpackModeW unpackModeWord
  simp only [sNat_eq, sInt_eq, nat_div_div]
  rw [nat_and_pow mw 10 1024 (by norm_num),
    nat_and_pow (Nat.div mw 1024) 20 1048576 (by norm_num),
    nat_shr_pow mw 10 1024 (by norm_num),
    nat_shr_pow mw 30 (1024 * 1048576) (by norm_num)]
  rfl

private lemma unpackSplitW_eq (w : Nat) : unpackSplitW w = unpackSplitWord w := by
  unfold unpackSplitW unpackSplitWord
  simp only [sNat_eq, sInt_eq, nat_div_div]
  rw [nat_and_pow (Nat.div w 8) 3 8 (by norm_num),
    nat_shr_pow w 3 8 (by norm_num),
    nat_shr_pow w 6 (8 * 8) (by norm_num)]
  rfl

private lemma unpackTanW_eq (w : Nat) : unpackTanW w = unpackTanWord w := by
  unfold unpackTanW unpackTanWord
  simp only [sNat_eq, sInt_eq, nat_div_div]
  rw [nat_and_pow (Nat.div w 8) 13 8192 (by norm_num),
    nat_and_pow (Nat.div w (8 * 8192)) 24 16777216 (by norm_num),
    nat_shr_pow w 3 8 (by norm_num),
    nat_shr_pow w 16 (8 * 8192) (by norm_num)]
  rfl

private lemma unpackUniformW_eq (w : Nat) : unpackUniformW w = unpackUniformCertWord w := by
  unfold unpackUniformW unpackUniformCertWord
  simp only [sNat_eq, sInt_eq, nat_div_div]
  rw [nat_and_pow (Nat.div w 1099511627776) 10 1024 (by norm_num),
    nat_and_pow (Nat.div w (1099511627776 * 1024)) 20 1048576 (by norm_num),
    nat_shr_pow w 40 1099511627776 (by norm_num),
    nat_shr_pow w 50 (1099511627776 * 1024) (by norm_num),
    nat_shr_pow w 70 (1099511627776 * 1024 * 1048576) (by norm_num)]
  rfl

private lemma sqMinD_eq (l u : ℤ) : sqMinD l u = sqMinInt l u := by
  unfold sqMinD sqMinInt
  rw [intLtD_eq, intLtD_eq]
  simp only [intMul_eq, intEdiv_eq, i0, iD, boxScaleD]
  change (if decide (u < 0) = true then (u * u) / 1000000
          else if decide (0 < l) = true then (l * l) / 1000000 else 0) = _
  by_cases hu : u < 0
  · simp [hu]
  · by_cases hl : 0 < l <;> simp [hu, hl]

private lemma mulIvD_eq (al ah bl bh : ℤ) : mulIvD al ah bl bh = mulIvInt al ah bl bh := by
  unfold mulIvD mulIvInt
  simp only [sInt_eq, intMul_eq, intAdd_eq, intSub_eq, intEdiv_eq, intMinD_eq, intMaxD_eq, iD, i1, boxScaleD]
  rfl

private lemma hTanD_eq (b : Box5Sigma) (u_m rho_m : ℤ) :
    hTanD (toPureBox b) u_m rho_m = hTanBoxInt b u_m rho_m := by
  unfold hTanD hTanBoxInt toPureBox
  simp only [sInt_eq, intNonnegD_eq, intMul_eq, intAdd_eq, intSub_eq, intEdiv_eq, iD, i1k, i2, i1e9, iD2, i1]
  by_cases hu : 0 ≤ u_m <;> by_cases hr : 0 ≤ rho_m <;> simp [hu, hr]

private lemma boxAux_num_eq (m : ℤ) :
    Int.ofNat 5 * (m * m - Int.ofNat 1000000000000) *
      (Int.ofNat 5 * (m * m) + Int.ofNat 32 * Int.ofNat 1000000 * m +
        Int.ofNat 5 * Int.ofNat 1000000000000) =
    5 * (m * m - boxScaleD2) * (5 * m * m + 32 * boxScaleD * m + 5 * boxScaleD2) := by
  change (5 : ℤ) * (m * m - 1000000000000) * (5 * (m * m) + 32 * 1000000 * m + 5 * 1000000000000) =
    5 * (m * m - 1000000000000) * (5 * m * m + 32 * 1000000 * m + 5 * 1000000000000)
  ring

private lemma boxAux_den_eq (m : ℤ) :
    Int.ofNat 6 * (m * m * m * m + Int.ofNat 16 * Int.ofNat 1000000 * (m * m * m) +
      Int.ofNat 36 * Int.ofNat 1000000000000 * (m * m) +
      Int.ofNat 16 * (Int.ofNat 1000000 * Int.ofNat 1000000 * Int.ofNat 1000000) * m +
      Int.ofNat 1000000 * Int.ofNat 1000000 * Int.ofNat 1000000 * Int.ofNat 1000000) =
    6 * (m ^ 4 + 16 * boxScaleD * m ^ 3 + 36 * boxScaleD2 * m ^ 2 +
      16 * boxScaleD ^ 3 * m + boxScaleD ^ 4) := by
  change (6 : ℤ) * (m * m * m * m + 16 * 1000000 * (m * m * m) +
      36 * 1000000000000 * (m * m) +
      16 * (1000000 * 1000000 * 1000000) * m +
      1000000 * 1000000 * 1000000 * 1000000) =
    6 * (m ^ 4 + 16 * 1000000 * m ^ 3 + 36 * 1000000000000 * m ^ 2 +
      16 * 1000000 ^ 3 * m + 1000000 ^ 4)
  ring

private lemma boxAuxD_eq (b : Box5Sigma) (a_i b_i : ℤ) :
    boxAuxD (toPureBox b) a_i b_i = (boxAuxSigma b a_i b_i).map id toPureAux := by
  unfold boxAuxD boxAuxSigma toPureBox
  dsimp only [i5, i6, iD, iD2]
  simp only [sInt_eq, intMul_eq, intAdd_eq, intSub_eq, intEdiv_eq, sqMinD_eq, intLtD_eq, intLeD_eq, intMinD_eq]
  rw [boxAux_num_eq, boxAux_den_eq]
  have h307 : Int.ofNat 307370 = (307370 : ℤ) := rfl
  have hi0 : i0 = (0 : ℤ) := rfl
  have hi1 : i1 = (1 : ℤ) := rfl
  have hi2 : i2 = (2 : ℤ) := rfl
  have hi4 : i4 = (4 : ℤ) := rfl
  have hd : Int.ofNat 1000000 = boxScaleD := rfl
  rw [h307, hi0, hi1, hi2, hi4, hd]
  split_ifs <;> rfl

private lemma evalCoreD_eq (gc : GroupedCertSigma) (mx_opt : Option ℤ) (rhs_base : ℤ)
    (b : Box5Sigma) (aux : BoxAuxSigma) (hLb tc ts : ℤ) :
    evalCoreD (toPureCertEntry gc mx_opt) rhs_base (toPureBox b) (toPureAux aux) hLb tc ts =
      evalCertSigmaMarginCoreD2 gc rhs_base b aux hLb tc ts := by
  unfold evalCoreD evalCertSigmaMarginCoreD2 toPureCertEntry toPureBox toPureAux
  simp only [sInt_eq, intNonnegD_eq, intMaxD_eq, sqMinD_eq, mulIvD_eq,
    intMul_eq, intAdd_eq, intSub_eq, intEdiv_eq, intNeg_eq,
    i0, i1, i2, i999, i1k, iD, iD2, boxScaleD, boxScaleD2]
  rfl

private lemma evalModeD_eq (gc : GroupedCertSigma) (mx_opt : Option ℤ) (mode_m : Nat)
    (b : Box5Sigma) (aux : BoxAuxSigma) (hLb tc ts : ℤ) :
    evalModeD (toPureCertEntry gc mx_opt) mode_m (toPureBox b) (toPureAux aux) hLb tc ts =
      evalCertSigmaMarginD2 gc mode_m b aux hLb tc ts := by
  unfold evalModeD evalCertSigmaMarginD2
  have hlk : listLookup (toPureCertEntry gc mx_opt).rhsList mode_m = gc.rhs_41_d2[mode_m]? :=
    listLookup_array_toList gc.rhs_41_d2 mode_m
  rw [hlk]
  cases gc.rhs_41_d2[mode_m]? with
  | none => rfl
  | some opt =>
      cases opt with
      | none => rfl
      | some rhs_base =>
          dsimp only
          rw [intLeD_eq, intLeD_eq, evalCoreD_eq]
          rfl

private lemma boxUpLD_eq (b : Box5Sigma) (coord : Nat) (mid : ℤ) :
    boxUpLD (toPureBox b) coord mid = (boxUpdateLeftSigma b coord mid).map toPureBox := by
  unfold boxUpLD boxUpdateLeftSigma toPureBox
  match coord with
  | 0 => simp only [intLeD_eq]; by_cases h1 : b.m_lo ≤ mid <;> by_cases h2 : mid ≤ b.m_hi <;> simp [h1, h2]
  | 1 => simp only [intLeD_eq]; by_cases h1 : b.e_lo ≤ mid <;> by_cases h2 : mid ≤ b.e_hi <;> simp [h1, h2]
  | 2 => simp only [intLeD_eq]; by_cases h1 : b.h_lo ≤ mid <;> by_cases h2 : mid ≤ b.h_hi <;> simp [h1, h2]
  | 3 => simp only [intLeD_eq]; by_cases h1 : b.p_lo ≤ mid <;> by_cases h2 : mid ≤ b.p_hi <;> simp [h1, h2]
  | 4 => simp only [intLeD_eq]; by_cases h1 : b.s_lo ≤ mid <;> by_cases h2 : mid ≤ b.s_hi <;> simp [h1, h2]
  | _ + 5 => rfl

private lemma boxUpRD_eq (b : Box5Sigma) (coord : Nat) (mid : ℤ) :
    boxUpRD (toPureBox b) coord mid = (boxUpdateRightSigma b coord mid).map toPureBox := by
  unfold boxUpRD boxUpdateRightSigma toPureBox
  match coord with
  | 0 => simp only [intLeD_eq]; by_cases h1 : b.m_lo ≤ mid <;> by_cases h2 : mid ≤ b.m_hi <;> simp [h1, h2]
  | 1 => simp only [intLeD_eq]; by_cases h1 : b.e_lo ≤ mid <;> by_cases h2 : mid ≤ b.e_hi <;> simp [h1, h2]
  | 2 => simp only [intLeD_eq]; by_cases h1 : b.h_lo ≤ mid <;> by_cases h2 : mid ≤ b.h_hi <;> simp [h1, h2]
  | 3 => simp only [intLeD_eq]; by_cases h1 : b.p_lo ≤ mid <;> by_cases h2 : mid ≤ b.p_hi <;> simp [h1, h2]
  | 4 => simp only [intLeD_eq]; by_cases h1 : b.s_lo ≤ mid <;> by_cases h2 : mid ≤ b.s_hi <;> simp [h1, h2]
  | _ + 5 => rfl

private lemma checkModesPure_eq (certs : Array GroupedCertSigma) (rhsMax : Array (Option ℤ))
    (hsz : certs.toList.length = rhsMax.toList.length)
    (b : Box5Sigma) (aux : BoxAuxSigma) (hLb : ℤ) :
    ∀ (rem idx : Nat) (ws : List ℕ),
      checkModesPure (buildPureTbl certs.toList rhsMax.toList) (toPureBox b) (toPureAux aux) hLb idx rem ws =
        checkPackedModesSigma certs b aux hLb idx rem ws := by
  intro rem
  induction rem with
  | zero => intro idx ws; rfl
  | succ rem ih =>
      intro idx ws
      cases ws with
      | nil => rfl
      | cons mw rest =>
          dsimp only [checkModesPure, checkPackedModesSigma]
          rw [unpackModeW_eq mw]
          rcases unpackModeWord mw with ⟨c_idx, tc, ts⟩
          dsimp only
          rw [listLookup_buildPureTbl certs.toList rhsMax.toList c_idx hsz,
            listLookup_array_toList certs c_idx, listLookup_array_toList rhsMax c_idx]
          cases hgc : certs[c_idx]? with
          | none => rfl
          | some gc =>
              cases hmx : rhsMax[c_idx]? with
              | none =>
                  have hlt : c_idx < certs.size := (Array.getElem?_eq_some_iff.mp hgc).1
                  have hge : rhsMax.size ≤ c_idx := Array.getElem?_eq_none_iff.mp hmx
                  have hlen : certs.size = rhsMax.size := hsz
                  omega
              | some mx_opt =>
                  dsimp only
                  rw [intLtD_eq, evalModeD_eq]
                  change (if decide (0 < evalCertSigmaMarginD2 gc idx b aux hLb tc ts) = true then _ else _) = _
                  by_cases hpos : 0 < evalCertSigmaMarginD2 gc idx b aux hLb tc ts
                  · simp only [decide_eq_true hpos, ↓reduceIte, sNat_eq]
                    exact ih (idx + 1) rest
                  · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]

theorem checkPureStream_eq (certs : Array GroupedCertSigma) (rhsMax : Array (Option ℤ))
    (hsz : certs.toList.length = rhsMax.toList.length)
    (a_i b_i : ℤ) :
    ∀ (fuel : Nat) (b : Box5Sigma) (ws : List ℕ),
      checkPureStream (buildPureTbl certs.toList rhsMax.toList) a_i b_i fuel (toPureBox b) ws =
        checkPackedStreamSigma certs rhsMax a_i b_i fuel b ws := by
  intro fuel
  induction fuel with
  | zero => intro b ws; rfl
  | succ fuel ih =>
      intro b ws
      cases ws with
      | nil => rfl
      | cons w rest =>
          dsimp only [checkPureStream, checkPackedStreamSigma]
          rw [sNat_eq, nat_and_pow w 3 8 (by norm_num)]
          have hbeq : ∀ a b : Nat, Nat.beq a b = (a == b) := fun _ _ ↦ rfl
          simp only [hbeq]
          set tag : Nat := w &&& 7
          by_cases ht0 : (tag == 0) = true
          · simp only [ht0, ↓reduceIte]
            rw [unpackSplitW_eq w]
            rcases unpackSplitWord w with ⟨coord, mid⟩
            dsimp only
            rw [boxUpLD_eq, boxUpRD_eq]
            cases boxUpdateLeftSigma b coord mid with
            | none => rfl
            | some bl =>
                cases boxUpdateRightSigma b coord mid with
                | none => rfl
                | some br =>
                    dsimp only [Option.map]
                    rw [ih bl rest]
                    cases checkPackedStreamSigma certs rhsMax a_i b_i fuel bl rest with
                    | none => rfl
                    | some rest1 => exact ih br rest1
          · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
            by_cases ht1 : (tag == 1) = true
            · simp only [ht1, ↓reduceIte]
              rw [nat_shr_pow w 3 8 (by norm_num), boxAuxD_eq]
              cases boxAuxSigma b a_i b_i <;> rfl
            · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
              by_cases ht2 : (tag == 2) = true
              · simp only [ht2, ↓reduceIte]
                rw [unpackTanW_eq w]
                rcases unpackTanWord w with ⟨u_m, rho_m⟩
                dsimp only
                by_cases hcond : (!(Nat.ble u_m.natAbs 1000)) = true
                · simp only [hcond, ↓reduceIte]
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                  rw [boxAuxD_eq]
                  cases boxAuxSigma b a_i b_i with
                  | inl _ => rfl
                  | inr aux =>
                      dsimp only [Sum.map, Sum.elim, Function.comp, id, toPureAux]
                      rw [intLtD_eq, hTanD_eq]
              · simp only [ht2, Bool.false_eq_true, ↓reduceIte]
                by_cases ht3 : (tag == 3) = true
                · simp only [ht3, ↓reduceIte]
                  rw [unpackTanW_eq w, unpackUniformW_eq w]
                  rcases unpackTanWord w with ⟨u_m, rho_m⟩
                  rcases unpackUniformCertWord w with ⟨c_idx, tc, ts⟩
                  dsimp only
                  rw [intLeD_eq, intLeD_eq]
                  change (if (!(Nat.ble u_m.natAbs 1000) || decide (tc ≤ 0) || decide (ts ≤ 0)) = true then none else _) = _
                  by_cases hcond : (!(Nat.ble u_m.natAbs 1000) || decide (tc ≤ 0) || decide (ts ≤ 0)) = true
                  · simp only [hcond, ↓reduceIte]
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                    rw [listLookup_buildPureTbl certs.toList rhsMax.toList c_idx hsz,
                      listLookup_array_toList certs c_idx, listLookup_array_toList rhsMax c_idx]
                    cases certs[c_idx]? with
                    | none => rfl
                    | some gc =>
                        cases rhsMax[c_idx]? with
                        | none => rfl
                        | some mx_opt =>
                            cases mx_opt with
                            | none => rfl
                            | some mx =>
                                have hmx_eq : (toPureCertEntry gc (some mx)).mx = some mx := rfl
                                dsimp only
                                rw [hmx_eq]
                                dsimp only
                                rw [boxAuxD_eq]
                                cases boxAuxSigma b a_i b_i with
                                | inl _ => rfl
                                | inr aux =>
                                    dsimp only [Sum.map, Sum.elim, Function.comp, id]
                                    have hi0 : i0 = (0 : ℤ) := rfl
                                    rw [sInt_eq, intMaxD_eq, hTanD_eq, intLtD_eq, hi0, evalCoreD_eq]
                · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
                  by_cases ht4 : (tag == 4) = true
                  · simp only [ht4, ↓reduceIte]
                    rw [unpackTanW_eq w]
                    rcases unpackTanWord w with ⟨u_m, rho_m⟩
                    dsimp only
                    by_cases hcond : (!(Nat.ble u_m.natAbs 1000)) = true
                    · simp only [hcond, ↓reduceIte]
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                      rw [boxAuxD_eq]
                      cases boxAuxSigma b a_i b_i with
                      | inl _ => rfl
                      | inr aux =>
                          dsimp only [Sum.map, Sum.elim, Function.comp, id]
                          rw [sInt_eq, intMaxD_eq, hTanD_eq]
                          change checkModesPure _ _ _ (max 0 (hTanBoxInt b u_m rho_m)) 0 41 rest = _
                          exact checkModesPure_eq certs rhsMax hsz b aux _ 41 0 rest
                  · simp only [ht4, Bool.false_eq_true, ↓reduceIte]

private lemma boxUpdateLeft_ofPureBox {pb pbl : PureBox5} {coord : Nat} {mid : ℤ}
    (h : boxUpLD pb coord mid = some pbl) :
    boxUpdateLeftSigma (ofPureBox pb) coord mid = some (ofPureBox pbl) := by
  have h1 := boxUpLD_eq (ofPureBox pb) coord mid
  rw [toPureBox_ofPureBox, h] at h1
  cases h2 : boxUpdateLeftSigma (ofPureBox pb) coord mid with
  | none => rw [h2] at h1; cases h1
  | some bl =>
      rw [h2] at h1
      dsimp only [Option.map] at h1
      injection h1 with heq
      rw [heq, ofPureBox_toPureBox]

private lemma boxUpdateRight_ofPureBox {pb pbr : PureBox5} {coord : Nat} {mid : ℤ}
    (h : boxUpRD pb coord mid = some pbr) :
    boxUpdateRightSigma (ofPureBox pb) coord mid = some (ofPureBox pbr) := by
  have h1 := boxUpRD_eq (ofPureBox pb) coord mid
  rw [toPureBox_ofPureBox, h] at h1
  cases h2 : boxUpdateRightSigma (ofPureBox pb) coord mid with
  | none => rw [h2] at h1; cases h1
  | some br =>
      rw [h2] at h1
      dsimp only [Option.map] at h1
      injection h1 with heq
      rw [heq, ofPureBox_toPureBox]

/-- Lift a zero-import `PureSpineProof` directly to `SpineProofSigma`. -/
theorem spineProofSigma_of_pure
    (certs : Array GroupedCertSigma) (rhsMax : Array (Option ℤ))
    (pTbl : List PureCertEntry) (a_i b_i : ℤ)
    (hsz : certs.toList.length = rhsMax.toList.length)
    (htbl : pTbl = buildPureTbl certs.toList rhsMax.toList)
    (hrhs : rhsMax = certs.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2))
    {pb : PureBox5} (hp : PureSpineProof pTbl a_i b_i pb) :
    SpineProofSigma certs (certs.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) a_i b_i (ofPureBox pb) := by
  rw [← hrhs]
  induction hp with
  | split coord mid hL hR _ _ ihL ihR =>
      exact SpineProofSigma.split coord mid
        (boxUpdateLeft_ofPureBox hL) (boxUpdateRight_ofPureBox hR) ihL ihR
  | @shard b fuel ws hok =>
      subst htbl
      have heq := checkPureStream_eq certs rhsMax hsz a_i b_i fuel (ofPureBox b) ws
      rw [toPureBox_ofPureBox] at heq
      exact SpineProofSigma.shard fuel ws (heq.symm.trans hok)

end TruthMines.HigherMahlerMeasure
