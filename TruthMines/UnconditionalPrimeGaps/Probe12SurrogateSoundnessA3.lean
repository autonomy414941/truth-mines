import TruthMines.UnconditionalPrimeGaps.Probe12SurrogateSoundnessA2

/-!
# Soundness Part A3: Fast 1D Affine Clenshaw & Batch Prepacking (`BSAffFastCtx`)
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

open MeasureTheory Set

noncomputable section

attribute [local irreducible] bsMixSeed bsNextSalt bsP2_44 bsP2_64 bsP2_88 bsP2_89 bsP2_112 bsP2_208


/-! ## Section 4C: Fast 1D Affine Clenshaw (`bsAffineTubeDirect`, `BSAffFastCtx`, `bsApplyAffFast`) -/

lemma bsPickDeltaMod4_le (a b : Nat) : bsPickDeltaMod4 a b ≤ 3 := by
  unfold bsPickDeltaMod4
  dsimp only
  split_ifs <;> omega

lemma PackedVecSum.congr_getD {B : ℕ} {zs1 zs2 : List ℤ} {P N sP sN : ℕ}
    (h : PackedVecSum B zs1 P N sP sN) (heq : ∀ i : ℕ, zs1.getD i 0 = zs2.getD i 0) :
    PackedVecSum B zs2 P N sP sN := by
  rcases h with ⟨dsP, dsN, hP, hN, hsP, hsN, hdiff⟩
  exact ⟨dsP, dsN, hP, hN, hsP, hsN, fun i => by rw [hdiff i, heq i]⟩

lemma PackedVec.congr_getD {B : ℕ} {zs1 zs2 : List ℤ} {P N sP sN : ℕ}
    (h : PackedVec B zs1 P N sP sN) (heq : ∀ i : ℕ, zs1.getD i 0 = zs2.getD i 0) :
    PackedVec B zs2 P N sP sN := by
  rcases h with ⟨dsP, dsN, hP, hN, hsP, hsN, hdiff⟩
  exact ⟨dsP, dsN, hP, hN, hsP, hsN, fun i => by rw [hdiff i, heq i]⟩

lemma padTakeZ_congr_getD (k : ℕ) {zs1 zs2 : List ℤ}
    (heq : ∀ i : ℕ, zs1.getD i 0 = zs2.getD i 0) :
    padTakeZ k zs1 = padTakeZ k zs2 := by
  rw [← range_map_getD_eq_padTakeZ, ← range_map_getD_eq_padTakeZ]
  exact List.map_congr_left fun i _ => heq i

lemma evalChebZ_congr_getD {zs1 zs2 : List ℤ}
    (heq : ∀ i : ℕ, zs1.getD i 0 = zs2.getD i 0) (z : ℝ) :
    evalChebZ zs1 z = evalChebZ zs2 z := by
  set L := max zs1.length zs2.length
  have h1 : evalChebZ (padTakeZ L zs1) z = evalChebZ zs1 z := by
    rw [evalChebZ_padTakeZ, List.take_of_length_le (Nat.le_max_left _ _)]
  have h2 : evalChebZ (padTakeZ L zs2) z = evalChebZ zs2 z := by
    rw [evalChebZ_padTakeZ, List.take_of_length_le (Nat.le_max_right _ _)]
  rw [← h1, ← h2, padTakeZ_congr_getD L heq]

/-- Monomial/Chebyshev linear combination of integer column vectors `∑_k cs[k] * cols[k]`. -/
def linCombVecZ : List ℤ → List (List ℤ) → List ℤ
  | [], _ => []
  | _, [] => []
  | z :: zs, col :: cols => chebAddZ (chebScaleZ z col) (linCombVecZ zs cols)

lemma getD_linCombVecZ :
    ∀ (zs : List ℤ) (cols : List (List ℤ)) (i : ℕ),
      (linCombVecZ zs cols).getD i 0 =
        ∑ k ∈ Finset.range (min zs.length cols.length), zs.getD k 0 * (cols.getD k []).getD i 0
  | [], _, i => by simp [linCombVecZ]
  | zs, [], i => by cases zs <;> simp [linCombVecZ]
  | z :: zs, col :: cols, i => by
      dsimp [linCombVecZ]
      rw [getD_chebAddZ_pub, getD_chebScaleZ_pub, getD_linCombVecZ zs cols i]
      have hmin : min (zs.length + 1) (cols.length + 1) = min zs.length cols.length + 1 := by omega
      rw [hmin, Finset.sum_range_succ']
      simp [List.getD, add_comm]

def accumPackedLoopGen (nextFn : Nat → Nat) :
    List BSInt → List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat →
      Nat × Nat × Nat × Nat
  | [], _, accP, accN, sP, sN, _ => (accP, accN, sP, sN)
  | _ :: _, [], accP, accN, sP, sN, _ => (accP, accN, sP, sN)
  | .pos m :: cs, (pP, pN, cSP, cSN) :: rest, accP, accN, sP, sN, salt =>
      if m = 0 then accumPackedLoopGen nextFn cs rest accP accN sP sN salt
      else accumPackedLoopGen nextFn cs rest
        (bsMulAddSalted accP m pP salt) (bsMulAddSalted accN m pN salt)
        (sP + salt + m * cSP) (sN + salt + m * cSN) (nextFn salt)
  | .neg m :: cs, (pP, pN, cSP, cSN) :: rest, accP, accN, sP, sN, salt =>
      if m = 0 then accumPackedLoopGen nextFn cs rest accP accN sP sN salt
      else accumPackedLoopGen nextFn cs rest
        (bsMulAddSalted accP m pN salt) (bsMulAddSalted accN m pP salt)
        (sP + salt + m * cSN) (sN + salt + m * cSP) (nextFn salt)

def accumPackedLoop :
    List BSInt → List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat →
      Nat × Nat × Nat × Nat :=
  accumPackedLoopGen bsNextSalt

private lemma accumPackedLoop_nil (pCols : List (Nat × Nat × Nat × Nat))
    (accP accN sP sN salt : Nat) :
    accumPackedLoop [] pCols accP accN sP sN salt = (accP, accN, sP, sN) := rfl

private lemma accumPackedLoop_cols_nil (c : BSInt) (cs : List BSInt)
    (accP accN sP sN salt : Nat) :
    accumPackedLoop (c :: cs) [] accP accN sP sN salt = (accP, accN, sP, sN) := by
  cases c <;> rfl

private lemma accumPackedLoop_pos (m : Nat) (cs : List BSInt)
    (pP pN cSP cSN : Nat) (pRest : List (Nat × Nat × Nat × Nat))
    (accP accN sP sN salt : Nat) :
    accumPackedLoop (.pos m :: cs) ((pP, pN, cSP, cSN) :: pRest) accP accN sP sN salt =
      if m = 0 then accumPackedLoop cs pRest accP accN sP sN salt
      else accumPackedLoop cs pRest
        (bsMulAddSalted accP m pP salt) (bsMulAddSalted accN m pN salt)
        (sP + salt + m * cSP) (sN + salt + m * cSN) (bsNextSalt salt) := rfl

private lemma accumPackedLoop_neg (m : Nat) (cs : List BSInt)
    (pP pN cSP cSN : Nat) (pRest : List (Nat × Nat × Nat × Nat))
    (accP accN sP sN salt : Nat) :
    accumPackedLoop (.neg m :: cs) ((pP, pN, cSP, cSN) :: pRest) accP accN sP sN salt =
      if m = 0 then accumPackedLoop cs pRest accP accN sP sN salt
      else accumPackedLoop cs pRest
        (bsMulAddSalted accP m pN salt) (bsMulAddSalted accN m pP salt)
        (sP + salt + m * cSN) (sN + salt + m * cSP) (bsNextSalt salt) := rfl

private lemma bsAccumPackedBody_eq
    (nextFn : Nat → Nat) (cs : List BSInt) (pCols : List (Nat × Nat × Nat × Nat))
    (accP accN sP sN salt : Nat) :
    bsSaltColsMod4.match_1 (fun _ => Nat × Nat × Nat × Nat)
      (@List.rec BSInt
        (fun _ => List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
        (fun _ accP accN sP sN _ => (accP, accN, sP, sN))
        (fun c _ ih pCols accP accN sP sN salt =>
          bsAccumPacked.match_1 (fun _ => Nat × Nat × Nat × Nat) pCols
            (fun _ => (accP, accN, sP, sN))
            (fun pP pN cSP cSN rest =>
              bsNorm.match_1 (fun _ => Nat × Nat × Nat × Nat) c
                (fun m =>
                  bsNormList.match_1 (fun _ => Nat × Nat × Nat × Nat) (Nat.beq m 0)
                    (fun _ => ih rest accP accN sP sN salt)
                    (fun _ =>
                      bsUnpack1DBlock16.match_1 (fun _ _ _ _ _ => Nat × Nat × Nat × Nat)
                        (bsForceNatOpt (bsMulAddSalted accP m pP salt))
                        (bsForceNatOpt (bsMulAddSalted accN m pN salt))
                        (bsForceNatOpt (Nat.add (Nat.add sP salt) (Nat.mul m cSP)))
                        (bsForceNatOpt (Nat.add (Nat.add sN salt) (Nat.mul m cSN)))
                        (bsForceNatOpt (nextFn salt))
                        (fun aP aN sp1 sn1 salt' => ih rest aP aN sp1 sn1 salt')
                        (fun _ _ _ _ _ => (0, 0, 0, 0))))
                (fun m =>
                  bsNormList.match_1 (fun _ => Nat × Nat × Nat × Nat) (Nat.beq m 0)
                    (fun _ => ih rest accP accN sP sN salt)
                    (fun _ =>
                      bsUnpack1DBlock16.match_1 (fun _ _ _ _ _ => Nat × Nat × Nat × Nat)
                        (bsForceNatOpt (bsMulAddSalted accP m pN salt))
                        (bsForceNatOpt (bsMulAddSalted accN m pP salt))
                        (bsForceNatOpt (Nat.add (Nat.add sP salt) (Nat.mul m cSN)))
                        (bsForceNatOpt (Nat.add (Nat.add sN salt) (Nat.mul m cSP)))
                        (bsForceNatOpt (nextFn salt))
                        (fun aP aN sp1 sn1 salt' => ih rest aP aN sp1 sn1 salt')
                        (fun _ _ _ _ _ => (0, 0, 0, 0))))))
        cs pCols accP accN sP sN salt)
      (fun accP accN sP sN =>
        let d := bsPickDeltaMod4 accP accN
        bsNormQuadList.match_1 (fun _ _ _ _ => Nat × Nat × Nat × Nat)
          (bsForceNatOpt (Nat.add accP d)) (bsForceNatOpt (Nat.add accN d))
          (bsForceNatOpt (Nat.add sP d)) (bsForceNatOpt (Nat.add sN d))
          (fun aPF aNF sPF sNF => (aPF, aNF, sPF, sNF))
          (fun _ _ _ _ => (0, 0, 0, 0))) =
      let r := accumPackedLoopGen nextFn cs pCols accP accN sP sN salt
      let d := bsPickDeltaMod4 r.1 r.2.1
      (r.1 + d, r.2.1 + d, r.2.2.1 + d, r.2.2.2 + d) := by
  induction cs generalizing pCols accP accN sP sN salt with
  | nil =>
      change (let d := bsPickDeltaMod4 accP accN
        bsNormQuadList.match_1 (fun _ _ _ _ => Nat × Nat × Nat × Nat)
          (bsForceNatOpt (Nat.add accP d)) (bsForceNatOpt (Nat.add accN d))
          (bsForceNatOpt (Nat.add sP d)) (bsForceNatOpt (Nat.add sN d))
          (fun aPF aNF sPF sNF => (aPF, aNF, sPF, sNF))
          (fun _ _ _ _ => (0, 0, 0, 0))) = _
      dsimp only
      rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
      rfl
  | cons c cs ih =>
      cases pCols with
      | nil =>
          cases c <;> {
            change (let d := bsPickDeltaMod4 accP accN
              bsNormQuadList.match_1 (fun _ _ _ _ => Nat × Nat × Nat × Nat)
                (bsForceNatOpt (Nat.add accP d)) (bsForceNatOpt (Nat.add accN d))
                (bsForceNatOpt (Nat.add sP d)) (bsForceNatOpt (Nat.add sN d))
                (fun aPF aNF sPF sNF => (aPF, aNF, sPF, sNF))
                (fun _ _ _ _ => (0, 0, 0, 0))) = _
            dsimp only
            rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
            rfl
          }
      | cons col rest =>
          rcases col with ⟨pP, pN, cSP, cSN⟩
          cases c with
          | pos m =>
              dsimp only [List.rec, bsAccumPacked.match_1, bsNorm.match_1, accumPackedLoopGen]
              by_cases hm : m = 0
              · subst hm; exact ih rest accP accN sP sN salt
              · have hmb : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun hc => hm (Nat.beq_eq.mp hc))
                rw [hmb]
                dsimp only [bsNormList.match_1]
                rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
                dsimp only [bsUnpack1DBlock16.match_1]
                simp only [hm, ↓reduceIte]
                exact ih rest _ _ _ _ _
          | neg m =>
              dsimp only [List.rec, bsAccumPacked.match_1, bsNorm.match_1, accumPackedLoopGen]
              by_cases hm : m = 0
              · subst hm; exact ih rest accP accN sP sN salt
              · have hmb : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun hc => hm (Nat.beq_eq.mp hc))
                rw [hmb]
                dsimp only [bsNormList.match_1]
                rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
                dsimp only [bsUnpack1DBlock16.match_1]
                simp only [hm, ↓reduceIte]
                exact ih rest _ _ _ _ _

private lemma bsAccumPacked_eq_loop (cs : List BSInt) (pCols : List (Nat × Nat × Nat × Nat))
    (accP0 accN0 sP0 sN0 : Nat) :
    bsAccumPacked cs pCols accP0 accN0 sP0 sN0 =
      let r := accumPackedLoop cs pCols accP0 accN0 sP0 sN0 (bsMixSeed cs.length (Nat.add accP0 7))
      let d := bsPickDeltaMod4 r.1 r.2.1
      (r.1 + d, r.2.1 + d, r.2.2.1 + d, r.2.2.2 + d) :=
  bsAccumPackedBody_eq bsNextSalt cs pCols accP0 accN0 sP0 sN0
    (bsMixSeed cs.length (Nat.add accP0 7))

attribute [irreducible] accumPackedLoop

lemma accumPackedLoop_spec (B cCap : ℕ) :
    ∀ (cs : List BSInt) (pCols : List (Nat × Nat × Nat × Nat)) (vCols : List (List ℤ))
      (accZ : List ℤ) (accP accN sP sN salt : ℕ),
      salt ≤ 1073741789 →
      pCols.length = vCols.length →
      (∀ k < pCols.length,
        let q := pCols.getD k (0, 0, 0, 0)
        PackedVecSum B (vCols.getD k []) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        q.2.2.1 ≤ cCap ∧ q.2.2.2 ≤ cCap) →
      PackedVecSum B accZ accP accN sP sN →
      let r := accumPackedLoop cs pCols accP accN sP sN salt
      PackedVecSum B (chebAddZ accZ (linCombVecZ (cs.map toIntBS) vCols)) r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
      r.2.2.1 ≤ sP + bsL1 cs * cCap + cs.length * 1073741789 ∧
      r.2.2.2 ≤ sN + bsL1 cs * cCap + cs.length * 1073741789
  | [], pCols, vCols, accZ, accP, accN, sP, sN, salt, _, _, _, hAcc => by
      simp only [accumPackedLoop_nil]
      refine ⟨hAcc.congr_getD fun i => ?_, by omega, by omega⟩
      dsimp [List.map, linCombVecZ]
      have h0 : ([] : List ℤ).getD i 0 = 0 := by cases i <;> rfl
      rw [getD_chebAddZ_pub, h0, add_zero]
  | c :: cs, [], vCols, accZ, accP, accN, sP, sN, salt, _, hlen, _, hAcc => by
      cases vCols with
      | nil =>
          simp only [accumPackedLoop_cols_nil]
          refine ⟨hAcc.congr_getD fun i => ?_, by omega, by omega⟩
          dsimp [List.map, linCombVecZ]
          have h0 : ([] : List ℤ).getD i 0 = 0 := by cases i <;> rfl
          rw [getD_chebAddZ_pub, h0, add_zero]
      | cons _ _ => simp at hlen
  | c :: cs, (pP, pN, cSP, cSN) :: pRest, vCols, accZ, accP, accN, sP, sN, salt,
      hsalt, hlen, hCols, hAcc => by
      cases vCols with
      | nil => simp at hlen
      | cons col vRest =>
          have h0 : PackedVecSum B col pP pN cSP cSN ∧ cSP ≤ cCap ∧ cSN ≤ cCap := by
            simpa [List.getD] using hCols 0 (by simp)
          rcases h0 with ⟨hCol0, hcSP, hcSN⟩
          have hColsRest : ∀ k < pRest.length,
              let q := pRest.getD k (0, 0, 0, 0)
              PackedVecSum B (vRest.getD k []) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
              q.2.2.1 ≤ cCap ∧ q.2.2.2 ≤ cCap :=
            fun k hk => hCols (k + 1) (by simp; omega)
          have hlenRest : pRest.length = vRest.length := by simp at hlen; exact hlen
          have hl1_cons : bsL1 (c :: cs) = bsMag c + bsL1 cs := by
            simp only [bsL1_eq, List.map_cons, chebL1Nat, natAbs_toIntBS]
          cases c with
          | pos m =>
              rw [accumPackedLoop_pos]
              by_cases hm : m = 0
              · subst hm; simp only [↓reduceIte]
                rcases accumPackedLoop_spec B cCap cs pRest vRest accZ accP accN sP sN salt
                  hsalt hlenRest hColsRest hAcc with ⟨hR, hRSP, hRSN⟩
                refine ⟨hR.congr_getD fun i => ?_, ?_, ?_⟩
                · simp only [List.map_cons, toIntBS_pos, Nat.cast_zero, linCombVecZ,
                    getD_chebAddZ_pub, getD_chebScaleZ_pub, zero_mul, zero_add]
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]; linarith
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]; linarith
              · simp only [hm, ↓reduceIte]
                have hStep : PackedVecSum B (chebAddZ accZ (chebScaleZ (m : ℤ) col))
                    (bsMulAddSalted accP m pP salt) (bsMulAddSalted accN m pN salt)
                    (sP + salt + m * cSP) (sN + salt + m * cSN) := by
                  rw [bsMulAddSalted_eq, bsMulAddSalted_eq]
                  exact (hAcc.addSalt0 salt).addMulPos hCol0 m
                rcases accumPackedLoop_spec B cCap cs pRest vRest
                  (chebAddZ accZ (chebScaleZ (m : ℤ) col))
                  (bsMulAddSalted accP m pP salt) (bsMulAddSalted accN m pN salt)
                  (sP + salt + m * cSP) (sN + salt + m * cSN) (bsNextSalt salt)
                  (bsNextSalt_le salt) hlenRest hColsRest hStep with ⟨hR, hRSP, hRSN⟩
                refine ⟨hR.congr_getD fun i => ?_, ?_, ?_⟩
                · simp only [List.map_cons, toIntBS_pos, linCombVecZ, getD_chebAddZ_pub]
                  ring
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]
                  have : m * cSP ≤ m * cCap := Nat.mul_le_mul_left m hcSP
                  linarith
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]
                  have : m * cSN ≤ m * cCap := Nat.mul_le_mul_left m hcSN
                  linarith
          | neg m =>
              rw [accumPackedLoop_neg]
              by_cases hm : m = 0
              · subst hm; simp only [↓reduceIte]
                rcases accumPackedLoop_spec B cCap cs pRest vRest accZ accP accN sP sN salt
                  hsalt hlenRest hColsRest hAcc with ⟨hR, hRSP, hRSN⟩
                refine ⟨hR.congr_getD fun i => ?_, ?_, ?_⟩
                · simp only [List.map_cons, toIntBS_neg, Nat.cast_zero, neg_zero, linCombVecZ,
                    getD_chebAddZ_pub, getD_chebScaleZ_pub, zero_mul, zero_add]
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]; linarith
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]; linarith
              · simp only [hm, ↓reduceIte]
                have hStep : PackedVecSum B (chebAddZ accZ (chebScaleZ (-(m : ℤ)) col))
                    (bsMulAddSalted accP m pN salt) (bsMulAddSalted accN m pP salt)
                    (sP + salt + m * cSN) (sN + salt + m * cSP) := by
                  rw [bsMulAddSalted_eq, bsMulAddSalted_eq]
                  refine ((hAcc.addSalt0 salt).addMulPos hCol0.neg m).congr_getD fun i => ?_
                  simp only [getD_chebAddZ_pub, getD_chebScaleZ_pub]
                  ring
                rcases accumPackedLoop_spec B cCap cs pRest vRest
                  (chebAddZ accZ (chebScaleZ (-(m : ℤ)) col))
                  (bsMulAddSalted accP m pN salt) (bsMulAddSalted accN m pP salt)
                  (sP + salt + m * cSN) (sN + salt + m * cSP) (bsNextSalt salt)
                  (bsNextSalt_le salt) hlenRest hColsRest hStep with ⟨hR, hRSP, hRSN⟩
                refine ⟨hR.congr_getD fun i => ?_, ?_, ?_⟩
                · simp only [List.map_cons, toIntBS_neg, linCombVecZ, getD_chebAddZ_pub]
                  ring
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]
                  have : m * cSN ≤ m * cCap := Nat.mul_le_mul_left m hcSN
                  linarith
                · rw [hl1_cons]; simp only [bsMag, List.length_cons]
                  have : m * cSP ≤ m * cCap := Nat.mul_le_mul_left m hcSP
                  linarith

theorem bsAccumPacked_spec (B cCap : ℕ) (cs : List BSInt)
    (pCols : List (Nat × Nat × Nat × Nat)) (vCols : List (List ℤ))
    (hlen : pCols.length = vCols.length)
    (hCols : ∀ k < pCols.length,
      let q := pCols.getD k (0, 0, 0, 0)
      PackedVecSum B (vCols.getD k []) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      q.2.2.1 ≤ cCap ∧ q.2.2.2 ≤ cCap) :
    let (aPF, aNF, sPF, sNF) := bsAccumPacked cs pCols 0 0 0 0
    PackedVecSum B (linCombVecZ (cs.map toIntBS) vCols) aPF aNF sPF sNF ∧
    sPF ≤ bsL1 cs * cCap + cs.length * 1073741789 + 3 ∧
    sNF ≤ bsL1 cs * cCap + cs.length * 1073741789 + 3 := by
  rw [bsAccumPacked_eq_loop]
  dsimp only
  rcases accumPackedLoop_spec B cCap cs pCols vCols [] 0 0 0 0
    (bsMixSeed cs.length (Nat.add 0 7)) (bsMixSeed_le _ _) hlen hCols (PackedVecSum.zero B) with
    ⟨hPV, hsP, hsN⟩
  have hd := bsPickDeltaMod4_le
    (accumPackedLoop cs pCols 0 0 0 0 (bsMixSeed cs.length (Nat.add 0 7))).1
    (accumPackedLoop cs pCols 0 0 0 0 (bsMixSeed cs.length (Nat.add 0 7))).2.1
  have hnil : chebAddZ [] (linCombVecZ (cs.map toIntBS) vCols) =
      linCombVecZ (cs.map toIntBS) vCols := rfl
  rw [hnil] at hPV
  exact ⟨hPV.addSalt0 _, by linarith, by linarith⟩

/-! ### `bsMul2Z1D` (`2 * z * evalChebZ`) & `bsMul2ZPacked` -/

def mul2ZTailZ : List ℤ → ℤ → List ℤ
  | [], prev => [prev]
  | [cur], prev => [prev, cur]
  | cur :: nxt :: rest, prev => (prev + nxt) :: mul2ZTailZ (nxt :: rest) cur

def mul2Z1DZ : List ℤ → List ℤ
  | [] => []
  | [a0] => [0, 2 * a0]
  | [a0, a1] => [a1, 2 * a0, a1]
  | a0 :: a1 :: a2 :: rest => a1 :: (2 * a0 + a2) :: mul2ZTailZ (a2 :: rest) a1

lemma bsMul2Z1DStep_map :
    ∀ (xs : List BSInt) (prev : BSInt) (acc : List BSInt),
      (bsMul2Z1DStep xs prev acc).map toIntBS =
        (acc.map toIntBS).reverse ++ mul2ZTailZ (xs.map toIntBS) (toIntBS prev)
  | [], prev, acc => by
      change (bsRevPlain (prev :: acc) []).map toIntBS = _
      simp [bsRevPlain_eq, mul2ZTailZ, List.reverse_cons]
  | [cur], prev, acc => by
      change (bsRevPlain (cur :: prev :: acc) []).map toIntBS = _
      simp [bsRevPlain_eq, mul2ZTailZ, List.reverse_cons, List.append_assoc]
  | cur :: nxt :: rest, prev, acc => by
      change (bsMul2Z1DStep (nxt :: rest) cur (bsNorm (bsAdd prev nxt) :: acc)).map toIntBS = _
      rw [bsMul2Z1DStep_map (nxt :: rest) cur (bsNorm (bsAdd prev nxt) :: acc)]
      simp [mul2ZTailZ, List.reverse_cons, List.append_assoc]

@[simp] lemma bsMul2Z1D_map (xs : List BSInt) :
    (bsMul2Z1D xs).map toIntBS = mul2Z1DZ (xs.map toIntBS) := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · rfl
  · simp [bsMul2Z1D, mul2Z1DZ]
  · simp [bsMul2Z1D, mul2Z1DZ]
  · unfold bsMul2Z1D
    rw [List.map_cons, bsMul2Z1DStep_map]
    simp [mul2Z1DZ]

lemma length_mul2ZTailZ :
    ∀ (zs : List ℤ) (prev : ℤ), (mul2ZTailZ zs prev).length = zs.length + 1
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: nxt :: rest, _ => by
      dsimp [mul2ZTailZ]
      rw [length_mul2ZTailZ (nxt :: rest)]
      rfl

lemma length_mul2Z1DZ (zs : List ℤ) : (mul2Z1DZ zs).length ≤ zs.length + 1 := by
  rcases zs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · simp [mul2Z1DZ]
  · simp [mul2Z1DZ]
  · simp [mul2Z1DZ]
  · dsimp [mul2Z1DZ]; rw [length_mul2ZTailZ]; simp

lemma evalChebAux_mul2ZTailZ (z : ℝ) :
    ∀ (zs : List ℤ) (k : ℕ) (prev : ℤ),
      evalChebAux (k + 1) (mul2ZTailZ zs prev) z =
        (prev : ℝ) * chebT (k + 1) z - (zs.headD 0 : ℝ) * chebT k z +
          2 * z * evalChebAux (k + 1) zs z
  | [], k, prev => by simp [mul2ZTailZ, evalChebAux]
  | [cur], k, prev => by
      dsimp [mul2ZTailZ, evalChebAux]
      have hrec : chebT (k + 1 + 1) z = 2 * z * chebT (k + 1) z - chebT k z := rfl
      rw [hrec]; ring
  | cur :: nxt :: rest, k, prev => by
      dsimp [mul2ZTailZ, evalChebAux]
      rw [evalChebAux_mul2ZTailZ z (nxt :: rest) (k + 1) cur]
      dsimp [List.headD]
      have hrec : chebT (k + 1 + 1) z = 2 * z * chebT (k + 1) z - chebT k z := rfl
      rw [hrec]; push_cast; ring

theorem evalChebZ_mul2Z1DZ (zs : List ℤ) (z : ℝ) :
    evalChebZ (mul2Z1DZ zs) z = 2 * z * evalChebZ zs z := by
  rcases zs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · simp [mul2Z1DZ, evalChebZ, evalChebAux]
  · simp [mul2Z1DZ, evalChebZ, evalChebAux, chebT]; ring
  · unfold mul2Z1DZ evalChebZ
    dsimp [evalChebAux]
    have h2 : chebT 2 z = 2 * z * z - 1 := by change 2 * z * chebT 1 z - chebT 0 z = _; simp [chebT]
    rw [h2]; simp [chebT]; push_cast; ring
  · unfold mul2Z1DZ evalChebZ
    dsimp only [evalChebAux]
    rw [evalChebAux_mul2ZTailZ z (a2 :: rest) 1 a1]
    dsimp [List.headD]
    have h2 : chebT 2 z = 2 * z * z - 1 := by change 2 * z * chebT 1 z - chebT 0 z = _; simp [chebT]
    rw [h2]; simp [chebT]; push_cast; ring

lemma getD_mul2ZTailZ :
    ∀ (zs : List ℤ) (prev : ℤ) (j : ℕ),
      (mul2ZTailZ zs prev).getD j 0 =
        (if j = 0 then prev else zs.getD (j - 1) 0) + zs.getD (j + 1) 0
  | [], prev, 0 => by simp [mul2ZTailZ, List.getD]
  | [], prev, j + 1 => by
      have : ([] : List ℤ).getD j 0 = 0 := by cases j <;> rfl
      have h2 : ([] : List ℤ).getD (j + 1 + 1) 0 = 0 := rfl
      simp [mul2ZTailZ, List.getD, this, h2]
  | [cur], prev, 0 => by simp [mul2ZTailZ, List.getD]
  | [cur], prev, 1 => by simp [mul2ZTailZ, List.getD]
  | [cur], prev, j + 2 => by simp [mul2ZTailZ, List.getD]
  | cur :: nxt :: rest, prev, 0 => by simp [mul2ZTailZ, List.getD]
  | cur :: nxt :: rest, prev, j + 1 => by
      change (mul2ZTailZ (nxt :: rest) cur).getD j 0 = _
      rw [getD_mul2ZTailZ (nxt :: rest) cur j]
      cases j <;> simp [List.getD]

lemma getD_mul2Z1DZ (zs : List ℤ) (i : ℕ) :
    (mul2Z1DZ zs).getD i 0 =
      (if i = 0 then 0 else if i = 1 then 2 * zs.getD 0 0 else zs.getD (i - 1) 0) +
        zs.getD (i + 1) 0 := by
  rcases zs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · rcases i with _ | _ | i <;> simp [mul2Z1DZ, List.getD]
  · rcases i with _ | _ | _ | i <;> simp [mul2Z1DZ, List.getD]
  · rcases i with _ | _ | _ | i <;> simp [mul2Z1DZ, List.getD]
  · rcases i with _ | _ | j
    · simp [mul2Z1DZ, List.getD]
    · simp [mul2Z1DZ, List.getD]
    · change (mul2ZTailZ (a2 :: rest) a1).getD j 0 = _
      rw [getD_mul2ZTailZ (a2 :: rest) a1 j]
      cases j <;> simp [List.getD]

def mul2ZNat (ds : List ℕ) : List ℕ :=
  vecAddNat (vecAddNat (0 :: ds) ds.tail) [0, ds.headD 0]

lemma packNat_mul2ZNat {B : ℕ} {ds : List ℕ} (hsum : sListSumNat ds < B) :
    packNat B (mul2ZNat ds) = bsMul2ZPacked B (packNat B ds) := by
  unfold mul2ZNat bsMul2ZPacked
  rw [packNat_vecAddNat, packNat_vecAddNat]
  cases ds with
  | nil =>
      dsimp [packNat, List.headD]
      change 0 = 0 * B + 0 / B + (0 % B) * B
      simp
  | cons d0 tl =>
      dsimp [sListSumNat] at hsum
      have hd0 : d0 < B := by omega
      have hB : 0 < B := by omega
      have hmod : (d0 + B * packNat B tl) % B = d0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
      have hdiv : (d0 + B * packNat B tl) / B = packNat B tl := by
        rw [Nat.mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_zero_iff.mpr (Or.inr hd0),
          Nat.zero_add]
      dsimp [packNat, List.tail, List.headD]
      change 0 + B * (d0 + B * packNat B tl) + packNat B tl + (0 + B * (d0 + B * 0)) =
        (d0 + B * packNat B tl) * B + (d0 + B * packNat B tl) / B + ((d0 + B * packNat B tl) % B) * B
      rw [hmod, hdiv]
      ring

lemma sListSumNat_mul2ZNat (ds : List ℕ) :
    sListSumNat (mul2ZNat ds) = 2 * sListSumNat ds := by
  unfold mul2ZNat
  rw [sListSumNat_vecAddNat, sListSumNat_vecAddNat]
  cases ds with
  | nil => simp [sListSumNat, List.headD]
  | cons d0 tl => simp [sListSumNat, List.headD]; omega

lemma getD_mul2ZNat (ds : List ℕ) (i : ℕ) :
    (mul2ZNat ds).getD i 0 =
      (if i = 0 then 0 else if i = 1 then 2 * ds.getD 0 0 else ds.getD (i - 1) 0) +
        ds.getD (i + 1) 0 := by
  unfold mul2ZNat
  rw [getD_vecAddNat, getD_vecAddNat]
  cases ds with
  | nil =>
      rcases i with _ | _ | i <;> simp [List.getD, List.headD]
  | cons d0 tl =>
      rcases i with _ | _ | j
      · simp [List.getD, List.headD]
      · simp [List.getD, List.headD]; omega
      · simp [List.getD, List.headD]

lemma PackedVecSum.mul2Z {B : ℕ} {zs : List ℤ} {P N s : ℕ}
    (h : PackedVecSum B zs P N s s) (hs : s < B) :
    PackedVecSum B (mul2Z1DZ zs) (bsMul2ZPacked B P) (bsMul2ZPacked B N) (2 * s) (2 * s) := by
  rcases h with ⟨dsP, dsN, rfl, rfl, hsP, hsN, hdiff⟩
  refine ⟨mul2ZNat dsP, mul2ZNat dsN,
    (packNat_mul2ZNat (Nat.lt_of_le_of_lt hsP hs)).symm,
    (packNat_mul2ZNat (Nat.lt_of_le_of_lt hsN hs)).symm,
    by rw [sListSumNat_mul2ZNat]; omega,
    by rw [sListSumNat_mul2ZNat]; omega,
    fun i => ?_⟩
  rw [getD_mul2ZNat, getD_mul2ZNat, getD_mul2Z1DZ]
  rcases i with _ | _ | j
  · simp only [↓reduceIte, zero_add]; push_cast; linarith [hdiff 1]
  · simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; linarith [hdiff 0, hdiff 2]
  · have h10 : j + 2 ≠ 0 := by omega
    have h11 : j + 2 ≠ 1 := by omega
    simp only [h10, h11, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; linarith [hdiff (j + 1), hdiff (j + 3)]

lemma PackedVecSum.scaleBSInt {B : ℕ} {zs : List ℤ} {P N s : ℕ}
    (h : PackedVecSum B zs P N s s) (c : BSInt) :
    let (rP, rN) := bsScaleBSIntPacked c P N
    PackedVecSum B (chebScaleZ (toIntBS c) zs) rP rN (bsMag c * s) (bsMag c * s) := by
  cases c with
  | pos m =>
      dsimp [bsScaleBSIntPacked, bsMag]
      have h1 := (PackedVecSum.zero B).addMulPos h m
      simp only [Nat.zero_add] at h1
      exact h1.congr_getD fun i => by
        rw [getD_chebAddZ_pub]; cases i <;> simp [List.getD]
  | neg m =>
      dsimp [bsScaleBSIntPacked, bsMag]
      have h1 := (PackedVecSum.zero B).addMulPos h.neg m
      simp only [Nat.zero_add] at h1
      exact h1.congr_getD fun i => by
        rw [getD_chebAddZ_pub, getD_chebScaleZ_pub, getD_chebScaleZ_pub, toIntBS_neg]
        have : ([] : List ℤ).getD i 0 = 0 := by cases i <;> rfl
        rw [this, zero_add, getD_chebScaleZ_pub]; ring

/-! ### `affBasisZ`, `bsAffineTubeDirect` & `bsApplyAffFast` -/

def affBasisZ (b a : ℤ) (q : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | 1 => [b, a]
  | k + 2 =>
      chebAddZ
        (chebAddZ (chebScaleZ (2 * b) (affBasisZ b a q (k + 1)))
                  (chebScaleZ a (mul2Z1DZ (affBasisZ b a q (k + 1)))))
        (chebScaleZ (-((q * q : ℕ) : ℤ)) (affBasisZ b a q k))

lemma length_affBasisZ (b a : ℤ) (q : ℕ) :
    ∀ k : ℕ, (affBasisZ b a q k).length ≤ k + 1 := by
  have hsc_len : ∀ (c : ℤ) (xs : List ℤ), (chebScaleZ c xs).length = xs.length := by
    intro c xs; induction xs with | nil => rfl | cons _ _ ih => simp [chebScaleZ, ih]
  have hadd_len : ∀ (u v : List ℤ), (chebAddZ u v).length = max u.length v.length := by
    intro u; induction u with
    | nil => intro v; simp [chebAddZ]
    | cons _ _ ih => intro v; cases v <;> simp [chebAddZ, ih]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | _ | k'
      · simp [affBasisZ]
      · simp [affBasisZ]
      · dsimp [affBasisZ]
        rw [hadd_len, hadd_len, hsc_len, hsc_len, hsc_len]
        have hk1 := ih (k' + 1) (by omega)
        have hk0 := ih k' (by omega)
        have hm := length_mul2Z1DZ (affBasisZ b a q (k' + 1))
        omega

lemma evalChebZ_affBasisZ (b a : ℤ) {q : ℕ} (hq : 0 < q) (z : ℝ) :
    ∀ k : ℕ,
      evalChebZ (affBasisZ b a q k) z =
        ((q : ℝ) ^ k) * chebT k (((b : ℝ) + (a : ℝ) * z) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | _ | k'
      · simp [affBasisZ, evalChebZ, evalChebAux, chebT]
      · simp [affBasisZ, evalChebZ, evalChebAux, chebT]
        field_simp [hq0]
      · dsimp [affBasisZ]
        rw [evalChebZ_chebAddZ, evalChebZ_chebAddZ, evalChebZ_chebScaleZ,
          evalChebZ_chebScaleZ, evalChebZ_chebScaleZ, evalChebZ_mul2Z1DZ,
          ih (k' + 1) (by omega), ih k' (by omega)]
        set w := ((b : ℝ) + (a : ℝ) * z) / (q : ℝ)
        have hbw : (b : ℝ) + (a : ℝ) * z = (q : ℝ) * w := by dsimp [w]; field_simp [hq0]
        have hrec : chebT (k' + 2) w = 2 * w * chebT (k' + 1) w - chebT k' w := rfl
        rw [hrec]
        push_cast
        calc (2 * (b : ℝ)) * ((q : ℝ) ^ (k' + 1) * chebT (k' + 1) w) +
              (a : ℝ) * (2 * z * ((q : ℝ) ^ (k' + 1) * chebT (k' + 1) w)) +
              -((q : ℝ) * (q : ℝ)) * ((q : ℝ) ^ k' * chebT k' w)
            = 2 * ((b : ℝ) + (a : ℝ) * z) * ((q : ℝ) ^ (k' + 1) * chebT (k' + 1) w) -
                (q : ℝ) ^ (k' + 2) * chebT k' w := by ring
          _ = 2 * ((q : ℝ) * w) * ((q : ℝ) ^ (k' + 1) * chebT (k' + 1) w) -
                (q : ℝ) ^ (k' + 2) * chebT k' w := by rw [hbw]
          _ = (q : ℝ) ^ (k' + 2) * (2 * w * chebT (k' + 1) w - chebT k' w) := by ring

lemma bsAffStep1D_map (pB pA : BSInt) (q : ℕ) {k : ℕ} (qk qkp1 : List BSInt)
    (hk : qk.map toIntBS = affBasisZ (toIntBS pB) (toIntBS pA) q k)
    (hkp1 : qkp1.map toIntBS = affBasisZ (toIntBS pB) (toIntBS pA) q (k + 1)) :
    (bsAffStep1D (bsNorm (bsMul (.pos 2) pB)) pA (bsMkNeg (q * q)) qk qkp1).map toIntBS =
      affBasisZ (toIntBS pB) (toIntBS pA) q (k + 2) := by
  unfold bsAffStep1D
  simp only [bsNormList_map_toIntBS, bsVecAdd_map, bsVecScale_map, bsMul2Z1D_map,
    toIntBS_bsNorm, toIntBS_bsMul, toIntBS_pos, toIntBS_bsMkNeg, hk, hkp1]
  rfl

lemma bsAffineTailRec_spec (pB pA : BSInt) (q : ℕ) :
    ∀ (cs : List BSInt) (k : ℕ) (qk qkp1 acc : List BSInt),
      qk.map toIntBS = affBasisZ (toIntBS pB) (toIntBS pA) q k →
      qkp1.map toIntBS = affBasisZ (toIntBS pB) (toIntBS pA) q (k + 1) →
      acc.length ≤ k + cs.length →
      let out := bsAffineTailRec (bsNorm (bsMul (.pos 2) pB)) pA (bsMkNeg (q * q)) q
        cs qk qkp1 acc
      out.length ≤ k + cs.length ∧
      ∀ i : ℕ, (out.map toIntBS).getD i 0 =
        (acc.map toIntBS).getD i 0 +
          ∑ j ∈ Finset.range cs.length,
            toIntBS (cs.getD j (.pos 0)) * ((q : ℤ) ^ (cs.length - 1 - j)) *
              (affBasisZ (toIntBS pB) (toIntBS pA) q (k + j)).getD i 0
  | [], k, _, _, acc, _, _, hlen =>
      ⟨hlen, fun i => by change (acc.map toIntBS).getD i 0 = _; simp⟩
  | c :: cs, k, qk, qkp1, acc, hqk, hqkp1, hlen => by
      have hsc_len : ∀ (m : ℤ) (xs : List ℤ), (chebScaleZ m xs).length = xs.length := by
        intro m xs; induction xs with | nil => rfl | cons _ _ ih => simp [chebScaleZ, ih]
      have hadd_len : ∀ (u v : List ℤ), (chebAddZ u v).length = max u.length v.length := by
        intro u; induction u with
        | nil => intro v; simp [chebAddZ]
        | cons _ _ ih => intro v; cases v <;> simp [chebAddZ, ih]
      set twoPB := bsNorm (bsMul (.pos 2) pB)
      set negQ2 := bsMkNeg (q * q)
      set qRem := BSInt.pos (q ^ cs.length)
      set acc' : List BSInt := match bsIsZero c with
        | true => acc
        | false => bsNormList (bsVecAdd acc (bsVecScale (bsMul c qRem) qk))
      have hacc'_len : acc'.length ≤ k + (c :: cs).length := by
        dsimp [acc']
        cases bsIsZero c with
        | true => exact hlen
        | false =>
            have h1 : (acc'.map toIntBS).length = acc'.length := List.length_map _
            have hqk_len : qk.length ≤ k + 1 := by
              rw [← List.length_map toIntBS, hqk]; exact length_affBasisZ _ _ _ k
            rw [← List.length_map toIntBS]
            simp only [bsNormList_map_toIntBS, bsVecAdd_map, bsVecScale_map, hadd_len, hsc_len,
              List.length_map]
            simp only [List.length_cons] at hlen ⊢
            omega
      have hacc'_getD : ∀ i : ℕ, (acc'.map toIntBS).getD i 0 =
          (acc.map toIntBS).getD i 0 +
            toIntBS c * ((q : ℤ) ^ cs.length) *
              (affBasisZ (toIntBS pB) (toIntBS pA) q k).getD i 0 := by
        intro i; dsimp [acc']
        cases hc : bsIsZero c with
        | true =>
            have hcz : toIntBS c = 0 := (bsIsZero_eq_true_iff c).mp hc
            simp [hcz]
        | false =>
            simp only [bsNormList_map_toIntBS, bsVecAdd_map, bsVecScale_map,
              getD_chebAddZ_pub, getD_chebScaleZ_pub, toIntBS_bsMul, toIntBS_pos, qRem, hqk]
            push_cast; ring
      cases cs with
      | nil =>
          have hout : bsAffineTailRec twoPB pA negQ2 q [c] qk qkp1 acc = acc' := rfl
          dsimp only
          rw [hout]
          refine ⟨hacc'_len, fun i => ?_⟩
          rw [hacc'_getD i]
          simp [List.getD]
      | cons c1 csTail =>
          set qkp2 := bsAffStep1D twoPB pA negQ2 qk qkp1
          have hout : bsAffineTailRec twoPB pA negQ2 q (c :: c1 :: csTail) qk qkp1 acc =
              bsAffineTailRec twoPB pA negQ2 q (c1 :: csTail) qkp1 qkp2 acc' := by
            have hsp : ∀ (u v : List BSInt),
                (match u, v with
                | [], [] => bsAffineTailRec twoPB pA negQ2 q (c1 :: csTail) qkp1 [] []
                | [], aH :: aT => bsAffineTailRec twoPB pA negQ2 q (c1 :: csTail) qkp1 [] (aH :: aT)
                | qH :: qT, [] => bsAffineTailRec twoPB pA negQ2 q (c1 :: csTail) qkp1 (qH :: qT) []
                | qH :: qT, aH :: aT =>
                    bsAffineTailRec twoPB pA negQ2 q (c1 :: csTail) qkp1 (qH :: qT) (aH :: aT)) =
                  bsAffineTailRec twoPB pA negQ2 q (c1 :: csTail) qkp1 u v := by
              intro u v; cases u <;> cases v <;> rfl
            exact hsp qkp2 acc'
          dsimp only
          rw [hout]
          have hqkp2 : qkp2.map toIntBS = affBasisZ (toIntBS pB) (toIntBS pA) q (k + 2) :=
            bsAffStep1D_map pB pA q qk qkp1 hqk hqkp1
          have hlen' : acc'.length ≤ (k + 1) + (c1 :: csTail).length := by
            simp only [List.length_cons] at hacc'_len ⊢; omega
          rcases bsAffineTailRec_spec pB pA q (c1 :: csTail) (k + 1) qkp1 qkp2 acc'
            hqkp1 hqkp2 hlen' with ⟨hout_len, hout_getD⟩
          refine ⟨by dsimp [twoPB, negQ2]; simp only [List.length_cons] at hout_len ⊢; omega, fun i => ?_⟩
          dsimp [twoPB, negQ2]
          rw [hout_getD i, hacc'_getD i]
          conv_rhs => simp only [List.length_cons]; rw [Finset.sum_range_succ']
          simp only [List.length_cons, List.getD, Nat.add_sub_cancel, Nat.sub_zero, k.add_zero]
          rw [add_assoc, add_comm (∑ _ ∈ _, _)]
          refine congrArg ((acc.map toIntBS).getD i 0 + ·)
            (congrArg (toIntBS c * (q : ℤ) ^ (csTail.length + 1) *
              (affBasisZ (toIntBS pB) (toIntBS pA) q k).getD i 0 + ·) ?_)
          refine Finset.sum_congr rfl fun j hj => ?_
          have hsub : csTail.length + 1 - (j + 1) = csTail.length - j := by omega
          have hadd : k + 1 + j = k + (j + 1) := by omega
          rw [hsub, hadd]; rfl

lemma evalChebZ_sum_range :
    ∀ (L : ℕ) (zs : List ℤ) (z : ℝ),
      zs.length ≤ L →
      evalChebZ zs z = ∑ k ∈ Finset.range L, (zs.getD k 0 : ℝ) * chebT k z := by
  have haux : ∀ (m : ℕ) (xs : List ℤ) (idx : ℕ) (z : ℝ),
      xs.length ≤ m →
      evalChebAux idx xs z = ∑ k ∈ Finset.range m, (xs.getD k 0 : ℝ) * chebT (idx + k) z := by
    intro m; induction m with
    | zero =>
        intro xs idx z h; cases xs with | nil => simp [evalChebAux] | cons _ _ => simp at h
    | succ m' ih =>
        intro xs idx z h
        rw [Finset.sum_range_succ']
        cases xs with
        | nil =>
            have h0 : ∀ j, ([] : List ℤ).getD j 0 = 0 := fun j => by cases j <;> rfl
            simp [evalChebAux, h0]
        | cons x xt =>
            dsimp only [evalChebAux]
            have h0 : (x :: xt).getD 0 0 = x := rfl
            have hs : ∀ k, (x :: xt).getD (k + 1) 0 = xt.getD k 0 := fun _ => rfl
            rw [h0, ih xt (idx + 1) z (by simp at h; omega), add_comm]
            refine congrArg (· + (x : ℝ) * chebT (idx + 0) z) (Finset.sum_congr rfl fun k _ => ?_)
            rw [hs k]
            have : idx + 1 + k = idx + (k + 1) := by omega
            rw [this]
  intro L zs z h
  unfold evalChebZ
  rw [haux L zs 0 z h]
  refine Finset.sum_congr rfl fun k _ => by simp

lemma abs_evalChebZ_ediv_sub {qPow : ℕ} (hq : 0 < qPow) (zs : List ℤ)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    |((1 : ℝ) / (qPow : ℝ)) * evalChebZ zs z -
      evalChebZ (zs.map (fun c => (1 * c) / (qPow : ℤ))) z| ≤ (zs.length : ℝ) := by
  simp only [one_mul]
  have haux : ∀ (xs : List ℤ) (idx : ℕ),
      |((1 : ℝ) / (qPow : ℝ)) * evalChebAux idx xs z -
        evalChebAux idx (xs.map (fun c => c / (qPow : ℤ))) z| ≤ (xs.length : ℝ) := by
    intro xs; induction xs with
    | nil => intro idx; simp [evalChebAux]
    | cons c ct ih =>
        intro idx
        simp only [List.map_cons, evalChebAux, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hsplit : ((1 : ℝ) / (qPow : ℝ)) * ((c : ℝ) * chebT idx z + evalChebAux (idx + 1) ct z) -
            (((c / (qPow : ℤ) : ℤ) : ℝ) * chebT idx z +
              evalChebAux (idx + 1) (ct.map (fun x => x / (qPow : ℤ))) z) =
            (((c : ℝ) / (qPow : ℝ) - ((c / (qPow : ℤ) : ℤ) : ℝ)) * chebT idx z) +
            (((1 : ℝ) / (qPow : ℝ)) * evalChebAux (idx + 1) ct z -
              evalChebAux (idx + 1) (ct.map (fun x => x / (qPow : ℤ))) z) := by ring
        rw [hsplit, add_comm (ct.length : ℝ) 1]
        refine (abs_add_le _ _).trans (add_le_add ?_ (ih (idx + 1)))
        rw [abs_mul]
        calc |(c : ℝ) / (qPow : ℝ) - ((c / (qPow : ℤ) : ℤ) : ℝ)| * |chebT idx z|
            ≤ 1 * 1 := mul_le_mul (abs_div_sub_ediv_le_one c hq)
                (abs_chebT_le_one hz1 hz2 idx) (abs_nonneg _) (by norm_num)
          _ = 1 := mul_one 1
  exact haux zs 0

theorem InBSTubeZ.affineDirect {S : ℕ} (pB pA : BSInt) {q : ℕ} (hq : 0 < q)
    (hw : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      -1 ≤ ((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ) ∧
      ((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ) ≤ 1)
    {cs : List BSInt} {eps : ℕ} {g : ℝ → ℝ} (hg : InBSTubeZ S (cs, eps) g) :
    InBSTubeZ S (bsAffineTubeDirect pB pA q cs eps)
      (fun z => g (((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ))) := by
  have hcont : Continuous (fun z : ℝ => g (((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ))) :=
    hg.1.comp ((continuous_const.add (continuous_const.mul continuous_id)).div_const (q : ℝ))
  cases cs with
  | nil =>
      unfold bsAffineTubeDirect
      refine ⟨hcont, fun z hz1 hz2 => ?_⟩
      rcases hw z hz1 hz2 with ⟨hw1, hw2⟩
      simpa [evalChebZ, evalChebAux] using hg.2 _ hw1 hw2
  | cons c0 rest =>
      unfold bsAffineTubeDirect InBSTubeZ
      refine ⟨hcont, fun z hz1 hz2 => ?_⟩
      simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd,
        Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
      rcases hw z hz1 hz2 with ⟨hw1, hw2⟩
      set w := ((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ)
      set L := rest.length + 1
      set rawOut := bsAffineTailRec (bsNorm (bsMul (.pos 2) pB)) pA (bsMkNeg (q * q)) q
        (c0 :: rest) [.pos 1] [pB, pA] []
      rcases bsAffineTailRec_spec pB pA q (c0 :: rest) 0 [.pos 1] [pB, pA] []
        rfl rfl (by simp) with ⟨hraw_len, hraw_getD⟩
      simp only [Nat.zero_add] at hraw_len hraw_getD
      set accZ := (bsPadTake L rawOut).map toIntBS
      have haccZ_len : accZ.length = L := by
        dsimp [accZ]; rw [bsPadTake_map]
        have : ∀ (m : ℕ) (xs : List ℤ), (padTakeZ m xs).length = m := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m' ih => intro xs; cases xs <;> simp [padTakeZ, ih]
        exact this L _
      have heval_acc : evalChebZ accZ z =
          ((q : ℝ) ^ rest.length) * evalChebZ ((c0 :: rest).map toIntBS) w := by
        dsimp [accZ]
        rw [bsPadTake_map, evalChebZ_padTakeZ,
          List.take_of_length_le (by rw [List.length_map]; exact hraw_len),
          evalChebZ_sum_range L (rawOut.map toIntBS) z (by rw [List.length_map]; exact hraw_len)]
        have hsum_swap :
            ∑ i ∈ Finset.range L, ((rawOut.map toIntBS).getD i 0 : ℝ) * chebT i z =
            ∑ j ∈ Finset.range L,
              (toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * ((q : ℝ) ^ (rest.length - j)) *
                evalChebZ (affBasisZ (toIntBS pB) (toIntBS pA) q j) z := by
          calc ∑ i ∈ Finset.range L, ((rawOut.map toIntBS).getD i 0 : ℝ) * chebT i z
              = ∑ i ∈ Finset.range L,
                  (∑ j ∈ Finset.range L,
                    (toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * ((q : ℝ) ^ (rest.length - j)) *
                      ((affBasisZ (toIntBS pB) (toIntBS pA) q j).getD i 0 : ℝ)) * chebT i z := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hraw_getD i]
                have hnil : (([] : List BSInt).map toIntBS).getD i 0 = 0 := by cases i <;> rfl
                rw [hnil, zero_add]
                have hlen_eq : (c0 :: rest).length = L := rfl
                rw [hlen_eq]
                push_cast
                refine congrArg (· * chebT i z) (Finset.sum_congr rfl fun j _ => ?_)
                have : L - 1 - j = rest.length - j := by omega
                rw [this]
            _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
                  (toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * ((q : ℝ) ^ (rest.length - j)) *
                    (((affBasisZ (toIntBS pB) (toIntBS pA) q j).getD i 0 : ℝ) * chebT i z) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range L,
                  (toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * ((q : ℝ) ^ (rest.length - j)) *
                    (((affBasisZ (toIntBS pB) (toIntBS pA) q j).getD i 0 : ℝ) * chebT i z) :=
                Finset.sum_comm
            _ = ∑ j ∈ Finset.range L,
                  (toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * ((q : ℝ) ^ (rest.length - j)) *
                    evalChebZ (affBasisZ (toIntBS pB) (toIntBS pA) q j) z := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [← Finset.mul_sum, evalChebZ_sum_range L _ z]
                exact (length_affBasisZ _ _ _ j).trans (by have := Finset.mem_range.mp hj; omega)
        rw [hsum_swap, evalChebZ_sum_range L ((c0 :: rest).map toIntBS) w (by simp [L]),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < L := Finset.mem_range.mp hj
        rw [evalChebZ_affBasisZ (toIntBS pB) (toIntBS pA) hq z j]
        have hget : (((c0 :: rest).map toIntBS).getD j 0 : ℝ) =
            (toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) := by
          have hlt' : j < (c0 :: rest).length := hj_lt
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hlt'), List.getD_eq_getElem _ _ hlt',
            List.getElem_map]
        rw [hget]
        have hpow : (q : ℝ) ^ (rest.length - j) * (q : ℝ) ^ j = (q : ℝ) ^ rest.length := by
          rw [← pow_add]; congr 1; omega
        calc (toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * (q : ℝ) ^ (rest.length - j) *
              ((q : ℝ) ^ j * chebT j w)
            = ((q : ℝ) ^ (rest.length - j) * (q : ℝ) ^ j) *
                ((toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * chebT j w) := by ring
          _ = (q : ℝ) ^ rest.length *
                ((toIntBS ((c0 :: rest).getD j (.pos 0)) : ℝ) * chebT j w) := by rw [hpow]
      set qPow := q ^ rest.length
      have hqPow_pos : 0 < qPow := pow_pos hq rest.length
      have hqPow_ne : (qPow : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqPow_pos).ne'
      have hw_eq : evalChebZ ((c0 :: rest).map toIntBS) w =
          ((1 : ℝ) / (qPow : ℝ)) * evalChebZ accZ z := by
        rw [heval_acc]; dsimp [qPow]; push_cast; field_simp [hqPow_ne]
      rw [bsDivList_map, toIntBS_pos]
      have hdiv_err := abs_evalChebZ_ediv_sub hqPow_pos accZ hz1 hz2
      rw [haccZ_len] at hdiv_err
      have hpt_w := hg.2 w hw1 hw2
      rw [hw_eq] at hpt_w
      have htri : |g w - ((2 : ℝ)⁻¹ ^ S) *
          evalChebZ (accZ.map (fun c => (1 * c) / (qPow : ℤ))) z| ≤
          |g w - ((2 : ℝ)⁻¹ ^ S) * (((1 : ℝ) / (qPow : ℝ)) * evalChebZ accZ z)| +
          ((2 : ℝ)⁻¹ ^ S) *
            |((1 : ℝ) / (qPow : ℝ)) * evalChebZ accZ z -
              evalChebZ (accZ.map (fun c => (1 * c) / (qPow : ℤ))) z| := by
        have : g w - ((2 : ℝ)⁻¹ ^ S) *
            evalChebZ (accZ.map (fun c => (1 * c) / (qPow : ℤ))) z =
          (g w - ((2 : ℝ)⁻¹ ^ S) * (((1 : ℝ) / (qPow : ℝ)) * evalChebZ accZ z)) +
          ((2 : ℝ)⁻¹ ^ S) *
            (((1 : ℝ) / (qPow : ℝ)) * evalChebZ accZ z -
              evalChebZ (accZ.map (fun c => (1 * c) / (qPow : ℤ))) z) := by ring
        conv_lhs => rw [this]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S)]
      rw [Nat.cast_add, add_mul]
      refine htri.trans (add_le_add hpt_w ?_)
      rw [mul_comm (L : ℝ)]
      exact mul_le_mul_of_nonneg_left hdiv_err (by positivity)

/-! ### `ValidAffCtx`, `bsMkAffFastCtxOpt` & Exact Equivalence `bsApplyAffFast = bsAffineTubeDirect` -/

def ValidAffCtx (pB pA : BSInt) (q : ℕ) (ctx : BSAffFastCtx) : Prop :=
  ctx.pB = pB ∧ ctx.pA = pA ∧ ctx.q = q ∧
  ValidSplit ctx.lim ctx.split ∧
  ctx.pCols.length = ctx.nMax ∧
  ∀ k < ctx.nMax,
    let col := ctx.pCols.getD k (0, 0, 0, 0)
    PackedVecSum ctx.lim (affBasisZ (toIntBS pB) (toIntBS pA) q k)
      col.1 col.2.1 col.2.2.1 col.2.2.2

def ValidAffCtxOpt (pB pA : BSInt) (q : ℕ) : Option BSAffFastCtx → Prop
  | none => True
  | some ctx => ValidAffCtx pB pA q ctx

lemma bsNormQuadList_eq (xs : List (Nat × Nat × Nat × Nat)) :
    bsNormQuadList xs = xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      rcases x with ⟨a, b, c, d⟩
      change bsConsStrict (a, b, c, d) (bsNormQuadList tl) = (a, b, c, d) :: tl
      rw [bsConsStrict_eq, ih]

lemma bsSaltColsMod4_spec (B : ℕ) (vCols : List (List ℤ)) :
    ∀ (cols acc : List (Nat × Nat × Nat × Nat)) (off : ℕ),
      acc.length = off →
      off + cols.length = vCols.length →
      (∀ k < off,
        let q := (acc.reverse).getD k (0, 0, 0, 0)
        PackedVecSum B (vCols.getD k []) q.1 q.2.1 q.2.2.1 q.2.2.2) →
      (∀ j < cols.length,
        let q := cols.getD j (0, 0, 0, 0)
        PackedVecSum B (vCols.getD (off + j) []) q.1 q.2.1 q.2.2.1 q.2.2.2) →
      let out := bsSaltColsMod4 cols acc
      out.length = vCols.length ∧
      ∀ k < vCols.length,
        let q := out.getD k (0, 0, 0, 0)
        PackedVecSum B (vCols.getD k []) q.1 q.2.1 q.2.2.1 q.2.2.2
  | [], acc, off, hacc_len, htot, hacc, _ => by
      have hout : bsSaltColsMod4 [] acc = acc.reverse := by
        change bsRevPlain acc [] = acc.reverse; rw [bsRevPlain_eq, List.append_nil]
      dsimp only; rw [hout]
      have hoff : off = vCols.length := by simp at htot; omega
      subst hoff
      exact ⟨by rw [List.length_reverse]; exact hacc_len, hacc⟩
  | (pP, pN, sP, sN) :: rest, acc, off, hacc_len, htot, hacc, hcols => by
      set d := bsPickDeltaMod4 pP pN
      have hout : bsSaltColsMod4 ((pP, pN, sP, sN) :: rest) acc =
          bsSaltColsMod4 rest ((pP + d, pN + d, sP + d, sN + d) :: acc) := by
        unfold bsSaltColsMod4; dsimp only
        rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
        dsimp only; rw [bsConsStrict_eq]; rfl
      dsimp only; rw [hout]
      have h0 : PackedVecSum B (vCols.getD off []) (pP + d) (pN + d) (sP + d) (sN + d) := by
        simpa [List.getD] using (hcols 0 (by simp)).addSalt0 d
      refine bsSaltColsMod4_spec B vCols rest ((pP + d, pN + d, sP + d, sN + d) :: acc)
        (off + 1) (by simp [hacc_len]) (by simp at htot ⊢; omega) ?_ ?_
      · intro k hk
        rw [List.reverse_cons]
        by_cases hk_lt : k < off
        · have hlen_r : acc.reverse.length = off := by rw [List.length_reverse, hacc_len]
          rw [List.getD_append _ _ _ k (by omega)]
          exact hacc k hk_lt
        · have hk_eq : k = off := by omega
          subst hk_eq
          have hlen_r : acc.reverse.length = k := by rw [List.length_reverse, hacc_len]
          rw [List.getD_append_right _ _ _ k (by omega)]
          simpa [hlen_r, List.getD] using h0
      · intro j hj
        have hj1 := hcols (j + 1) (by simp; omega)
        have : off + 1 + j = off + (j + 1) := by omega
        rw [this]; exact hj1

lemma bsAffBasisPackedAux_spec (B : ℕ) (pB pA : BSInt) (q : ℕ) :
    let pB2 := bsMul (.pos 2) pB
    let q2 := q * q
    let stepS := bsMag pB2 + 2 * bsMag pA
    let R := max 1 (stepS + q2)
    ∀ (rem idx : ℕ) (pkm1P pkm1N skm1 pkP pkN sk : ℕ)
      (acc : List (Nat × Nat × Nat × Nat)),
      1 ≤ idx →
      acc.length = idx + 1 →
      R ^ (idx + rem) < B →
      skm1 ≤ R ^ (idx - 1) →
      sk ≤ R ^ idx →
      PackedVecSum B (affBasisZ (toIntBS pB) (toIntBS pA) q (idx - 1)) pkm1P pkm1N skm1 skm1 →
      PackedVecSum B (affBasisZ (toIntBS pB) (toIntBS pA) q idx) pkP pkN sk sk →
      (∀ j < idx + 1,
        let col := (acc.reverse).getD j (0, 0, 0, 0)
        PackedVecSum B (affBasisZ (toIntBS pB) (toIntBS pA) q j)
          col.1 col.2.1 col.2.2.1 col.2.2.2) →
      let out := bsAffBasisPackedAux B pB2 pA q2 stepS rem pkm1P pkm1N skm1 pkP pkN sk acc
      out.length = idx + 1 + rem ∧
      ∀ j < idx + 1 + rem,
        let col := out.getD j (0, 0, 0, 0)
        PackedVecSum B (affBasisZ (toIntBS pB) (toIntBS pA) q j)
          col.1 col.2.1 col.2.2.1 col.2.2.2 := by
  intro pB2 q2 stepS R rem
  induction rem with
  | zero =>
      intro idx pkm1P pkm1N skm1 pkP pkN sk acc _ hacc_len _ _ _ _ _ hacc
      have hout : bsAffBasisPackedAux B pB2 pA q2 stepS 0 pkm1P pkm1N skm1 pkP pkN sk acc =
          acc.reverse := by
        change bsRevPlain acc [] = acc.reverse; rw [bsRevPlain_eq, List.append_nil]
      dsimp only; rw [hout, Nat.add_zero]
      exact ⟨by rw [List.length_reverse]; exact hacc_len, hacc⟩
  | succ rem' ih =>
      intro idx pkm1P pkm1N skm1 pkP pkN sk acc hidx1 hacc_len hRB hskm1 hsk hpv0 hpv1 hacc
      have hR1 : 1 ≤ R := Nat.le_max_left 1 _
      have hsk_lt_B : sk < B := by
        calc sk ≤ R ^ idx := hsk
          _ ≤ R ^ (idx + (rem' + 1)) := Nat.pow_le_pow_right hR1 (by omega)
          _ < B := hRB
      have hB2 := hpv1.scaleBSInt pB2
      have hZ := (hpv1.mul2Z hsk_lt_B).scaleBSInt pA
      rcases hEqB : bsScaleBSIntPacked pB2 pkP pkN with ⟨tBP, tBN⟩
      rcases hEqA : bsScaleBSIntPacked pA (bsMul2ZPacked B pkP) (bsMul2ZPacked B pkN) with ⟨tAP, tAN⟩
      rw [hEqB] at hB2; rw [hEqA] at hZ
      dsimp only at hB2 hZ
      have hBA := hB2.addMulPos hZ 1
      simp only [Nat.one_mul, Nat.cast_one] at hBA
      have h1scale : ∀ xs : List ℤ, chebScaleZ 1 xs = xs := by
        intro xs; induction xs with | nil => rfl | cons x xt ihx => simp [chebScaleZ, ihx]
      rw [h1scale] at hBA
      have hNxt := hBA.addMulPos hpv0.neg q2
      have hidx_eq : (idx - 1) + 2 = idx + 1 ∧ (idx - 1) + 1 = idx := by omega
      have hNxt_basis : PackedVecSum B (affBasisZ (toIntBS pB) (toIntBS pA) q (idx + 1))
          (tBP + tAP + q2 * pkm1N) (tBN + tAN + q2 * pkm1P)
          (stepS * sk + q2 * skm1) (stepS * sk + q2 * skm1) := by
        have hstep_eq : bsMag pB2 * sk + bsMag pA * (2 * sk) + q2 * skm1 =
            stepS * sk + q2 * skm1 := by dsimp [stepS]; ring
        rw [hstep_eq] at hNxt
        refine hNxt.congr_getD fun i => ?_
        conv_rhs => rw [← hidx_eq.1]
        dsimp [affBasisZ, pB2, q2]
        rw [hidx_eq.2]
        simp only [getD_chebAddZ_pub, getD_chebScaleZ_pub, toIntBS_bsMul, toIntBS_pos]
        push_cast; ring
      have hsnxt_le : stepS * sk + q2 * skm1 ≤ R ^ (idx + 1) := by
        have hle0 : skm1 ≤ R ^ idx := hskm1.trans (Nat.pow_le_pow_right hR1 (by omega))
        have hstep_R : stepS + q2 ≤ R := Nat.le_max_right 1 _
        calc stepS * sk + q2 * skm1
            ≤ stepS * R ^ idx + q2 * R ^ idx :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hsk) (Nat.mul_le_mul_left _ hle0)
          _ = (stepS + q2) * R ^ idx := by ring
          _ ≤ R * R ^ idx := Nat.mul_le_mul_right _ hstep_R
          _ = R ^ (idx + 1) := by rw [pow_succ']
      have hstep_unfold : bsAffBasisPackedAux B pB2 pA q2 stepS (rem' + 1)
          pkm1P pkm1N skm1 pkP pkN sk acc =
          bsAffBasisPackedAux B pB2 pA q2 stepS rem' pkP pkN sk
            (tBP + tAP + q2 * pkm1N) (tBN + tAN + q2 * pkm1P) (stepS * sk + q2 * skm1)
            ((tBP + tAP + q2 * pkm1N, tBN + tAN + q2 * pkm1P,
              stepS * sk + q2 * skm1, stepS * sk + q2 * skm1) :: acc) := by
        unfold bsAffBasisPackedAux
        dsimp only
        rw [hEqB]
        dsimp only
        change (match bsScaleBSIntPacked pA (bsMul2ZPacked B pkP) (bsMul2ZPacked B pkN) with
          | (tAP', tAN') =>
              match bsForceNatOpt (Nat.add (Nat.add tBP tAP') (Nat.mul q2 pkm1N)),
                    bsForceNatOpt (Nat.add (Nat.add tBN tAN') (Nat.mul q2 pkm1P)),
                    bsForceNatOpt (Nat.add (Nat.mul stepS sk) (Nat.mul q2 skm1)) with
              | some nxtP, some nxtN, some snxt =>
                  bsAffBasisPackedAux B pB2 pA q2 stepS rem' pkP pkN sk nxtP nxtN snxt
                    ((nxtP, nxtN, snxt, snxt) :: acc)
              | _, _, _ => []) = _
        rw [hEqA]
        dsimp only
        rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
        rfl
      dsimp only; rw [hstep_unfold]
      have hRB' : R ^ ((idx + 1) + rem') < B := by
        have : (idx + 1) + rem' = idx + (rem' + 1) := by omega
        rw [this]; exact hRB
      rcases ih (idx + 1) pkP pkN sk (tBP + tAP + q2 * pkm1N) (tBN + tAN + q2 * pkm1P)
        (stepS * sk + q2 * skm1)
        ((tBP + tAP + q2 * pkm1N, tBN + tAN + q2 * pkm1P,
          stepS * sk + q2 * skm1, stepS * sk + q2 * skm1) :: acc)
        (by omega) (by simp [hacc_len]) hRB'
        (by simpa using hsk) hsnxt_le
        (by simpa using hpv1) hNxt_basis
        (fun j hj => by
          rw [List.reverse_cons]
          by_cases hj_lt : j < idx + 1
          · have hlen_r : acc.reverse.length = idx + 1 := by rw [List.length_reverse, hacc_len]
            rw [List.getD_append _ _ _ j (by omega)]
            exact hacc j hj_lt
          · have hj_eq : j = idx + 1 := by omega
            subst hj_eq
            have hlen_r : acc.reverse.length = idx + 1 := by rw [List.length_reverse, hacc_len]
            rw [List.getD_append_right _ _ _ (idx + 1) (by omega)]
            simp [hlen_r, List.getD, hNxt_basis]) with ⟨hlen_out, hcols_out⟩
      have htot_eq : idx + 1 + 1 + rem' = idx + 1 + (rem' + 1) := by omega
      rw [htot_eq] at hlen_out hcols_out
      exact ⟨hlen_out, hcols_out⟩

theorem validAffCtxOpt_bsMkAffFastCtxOpt {bBits nMax : ℕ} [HasValidSalt (bsFastPow2 bBits) 192]
    (pB pA : BSInt) (q : ℕ)
    (hbound : (max 1 (bsMag (bsMul (.pos 2) pB) + 2 * bsMag pA + q * q)) ^ nMax < 2 ^ bBits) :
    ValidAffCtxOpt pB pA q (bsMkAffFastCtxOpt bBits nMax pB pA q) := by
  set lim := bsFastPow2 bBits
  have hlim_eq : lim = 2 ^ bBits := bsFastPow2_eq bBits
  have hB1 : 1 < lim := by
    rw [hlim_eq]
    have : 1 ≤ (max 1 (bsMag (bsMul (.pos 2) pB) + 2 * bsMag pA + q * q)) ^ nMax :=
      Nat.one_le_pow nMax _ (Nat.le_max_left 1 _)
    omega
  have hpv0 : PackedVecSum lim [1] 1 0 1 1 :=
    ⟨[1], [], by simp [packNat], rfl, by simp [sListSumNat], by simp [sListSumNat],
      fun i => by cases i with | zero => simp | succ j => cases j <;> rfl⟩
  have hpv_z : PackedVecSum lim [0, 1] lim 0 1 1 :=
    ⟨[0, 1], [], by simp [packNat], rfl, by simp [sListSumNat], by simp [sListSumNat],
      fun i => by rcases i with _ | _ | j <;> simp [List.getD]⟩
  have hu0 := hpv0.scaleBSInt pB
  have hu1 := hpv_z.scaleBSInt pA
  rcases hEq0 : bsScaleBSIntPacked pB 1 0 with ⟨u0P, u0N⟩
  rcases hEq1 : bsScaleBSIntPacked pA lim 0 with ⟨u1P, u1N⟩
  rw [hEq0] at hu0; rw [hEq1] at hu1
  simp only [Nat.mul_one] at hu0 hu1
  have hpv1 : PackedVecSum lim (affBasisZ (toIntBS pB) (toIntBS pA) q 1)
      (u0P + u1P) (u0N + u1N) (bsMag pB + bsMag pA) (bsMag pB + bsMag pA) := by
    have hsum := hu0.addMulPos hu1 1
    simp only [Nat.one_mul, Nat.cast_one] at hsum
    refine hsum.congr_getD fun i => ?_
    rcases i with _ | _ | j <;> simp [affBasisZ, chebAddZ, chebScaleZ, List.getD]
  set pB2 := bsMul (.pos 2) pB
  set q2 := q * q
  set stepS := bsMag pB2 + 2 * bsMag pA
  set pColsRaw :=
    if Nat.beq nMax 0 then []
    else if Nat.beq nMax 1 then [(1, 0, 1, 1)]
    else bsAffBasisPackedAux lim pB2 pA q2 stepS (nMax - 2)
           1 0 1 (u0P + u1P) (u0N + u1N) (bsMag pB + bsMag pA)
           [(u0P + u1P, u0N + u1N, bsMag pB + bsMag pA, bsMag pB + bsMag pA), (1, 0, 1, 1)]
  rcases exists_bsMkSplitPowOpt lim with ⟨split, hsp_eq, hsp_val⟩
  have hbind1 : bsMkAffFastCtxOpt bBits nMax pB pA q =
      some (BSAffFastCtx.mk pB pA q nMax lim split (bsSaltColsMod4 pColsRaw [])) := by
    unfold bsMkAffFastCtxOpt
    change fOptBind (bsForceNatOpt lim) none _ = _
    rw [bsForceNatOpt_eq, fOptBind_some, hEq0, hEq1]
    dsimp only
    rw [bsForceNatOpt_eq, fOptBind_some, bsForceNatOpt_eq, fOptBind_some, bsForceNatOpt_eq, fOptBind_some]
    change fOptBind (bsMkSplitPowOpt lim) none (fun sp =>
      fOptBind (bsForceQuadListOpt (bsSaltColsMod4 pColsRaw [])) none fun pCols =>
        some (BSAffFastCtx.mk pB pA q nMax lim sp pCols)) = _
    rw [hsp_eq, fOptBind_some]
    unfold bsForceQuadListOpt
    rw [bsNormQuadList_eq, fOptBind_some]
  rw [hbind1]
  dsimp only [ValidAffCtxOpt, ValidAffCtx]
  set vCols := (List.range nMax).map (fun k => affBasisZ (toIntBS pB) (toIntBS pA) q k)
  have hvCols_len : vCols.length = nMax := (List.length_map _).trans List.length_range
  have hvCols_getD : ∀ k < nMax, vCols.getD k [] = affBasisZ (toIntBS pB) (toIntBS pA) q k := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by rw [hvCols_len]; exact hk)]
    simp [vCols]

  have hRaw : pColsRaw.length = nMax ∧
      ∀ k < nMax,
        let col := pColsRaw.getD k (0, 0, 0, 0)
        PackedVecSum lim (vCols.getD k []) col.1 col.2.1 col.2.2.1 col.2.2.2 := by
    rcases nMax with _ | _ | n2
    · simp [pColsRaw]
    · refine ⟨by simp [pColsRaw], fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hvCols_getD 0 (by omega)]
      simpa [pColsRaw, affBasisZ] using hpv0
    · have hb0 : Nat.beq (n2 + 2) 0 = false := rfl
      have hb1 : Nat.beq (n2 + 2) 1 = false := rfl
      have hsub : n2 + 2 - 2 = n2 := by omega
      dsimp only [pColsRaw]
      rw [hb0, hb1, hsub]
      simp only [Bool.false_eq_true, ↓reduceIte]
      set R := max 1 (stepS + q2)
      have hs1_le : bsMag pB + bsMag pA ≤ R ^ 1 := by
        rw [pow_one]
        have : bsMag pB2 = 2 * bsMag pB := by
          rcases pB with m | m <;> cases m <;> simp [pB2, bsMul, bsNormNeg, bsMag] <;> omega
        have : stepS + q2 ≤ R := Nat.le_max_right 1 _
        dsimp [stepS] at this; omega
      have hRB : R ^ (1 + n2) < lim := by
        rw [hlim_eq]
        have hR1 : 1 ≤ R := Nat.le_max_left 1 _
        calc R ^ (1 + n2) ≤ R ^ (n2 + 2) := Nat.pow_le_pow_right hR1 (by omega)
          _ < 2 ^ bBits := hbound
      rcases bsAffBasisPackedAux_spec lim pB pA q n2 1 1 0 1 (u0P + u1P) (u0N + u1N)
        (bsMag pB + bsMag pA)
        [(u0P + u1P, u0N + u1N, bsMag pB + bsMag pA, bsMag pB + bsMag pA), (1, 0, 1, 1)]
        le_rfl rfl hRB (by simp) hs1_le hpv0 hpv1
        (fun j hj => by
          rcases j with _ | _ | j'
          · simpa [List.getD, affBasisZ] using hpv0
          · simpa [List.getD] using hpv1
          · omega) with ⟨hlen_aux, hcols_aux⟩
      have htot_eq : 1 + 1 + n2 = n2 + 2 := by omega
      rw [htot_eq] at hlen_aux hcols_aux
      refine ⟨hlen_aux, fun k hk => ?_⟩
      rw [hvCols_getD k hk]
      exact hcols_aux k hk
  rcases bsSaltColsMod4_spec lim vCols pColsRaw [] 0 rfl (by simp [hRaw.1, hvCols_len])
    (fun _ h => by omega) (fun j hj => by simpa [hRaw.1] using hRaw.2 j (by rw [← hRaw.1]; exact hj)) with
    ⟨hSaltLen, hSaltCols⟩
  rw [hvCols_len] at hSaltLen hSaltCols
  refine ⟨rfl, rfl, rfl, hsp_val, hSaltLen, fun k hk => ?_⟩
  have hck := hSaltCols k hk
  rwa [hvCols_getD k hk] at hck

lemma bsScaleQPowersAux_spec (q : ℕ) :
    ∀ (rev : List BSInt) (qPow : ℕ) (acc : List BSInt),
      rev ≠ [] →
      (bsScaleQPowersAux q rev qPow acc).1 = qPow * q ^ (rev.length - 1) ∧
      (bsScaleQPowersAux q rev qPow acc).2.length = rev.length + acc.length ∧
      ((bsScaleQPowersAux q rev qPow acc).2.map toIntBS) =
        (List.range rev.length).map (fun j =>
          toIntBS (rev.reverse.getD j (.pos 0)) * (qPow : ℤ) * ((q : ℤ) ^ (rev.length - 1 - j))) ++
          acc.map toIntBS
  | [], _, _, hne => absurd rfl hne
  | [c], qPow, acc, _ => by
      dsimp [bsScaleQPowersAux]
      refine ⟨by simp, by simp [Nat.add_comm], by simp [List.getD]⟩
  | c :: c2 :: tl, qPow, acc, _ => by
      have hstep : bsScaleQPowersAux q (c :: c2 :: tl) qPow acc =
          bsScaleQPowersAux q (c2 :: tl) (qPow * q) (bsNorm (bsMul c (.pos qPow)) :: acc) := rfl
      rw [hstep]
      rcases bsScaleQPowersAux_spec q (c2 :: tl) (qPow * q) (bsNorm (bsMul c (.pos qPow)) :: acc)
        (List.cons_ne_nil c2 tl) with ⟨h1, h2, h3⟩
      refine ⟨?_, by simp at h2 ⊢; omega, ?_⟩
      · rw [h1]; simp only [List.length_cons, Nat.add_sub_cancel]
        rw [mul_assoc, ← pow_succ']
      · rw [h3]
        simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, toIntBS_bsNorm,
          toIntBS_bsMul, toIntBS_pos]
        conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
        dsimp only [List.singleton_append]
        have hlast : ((c :: c2 :: tl).reverse.getD (tl.length + 1) (.pos 0)) = c := by
          rw [List.reverse_cons]
          have hlen_r : (c2 :: tl).reverse.length = tl.length + 1 := by simp
          rw [List.getD_append_right _ _ _ (tl.length + 1) (by omega)]
          simp [hlen_r, List.getD]
        rw [hlast, Nat.sub_self, pow_zero, mul_one]
        refine congrArg (· ++ (toIntBS c * (qPow : ℤ)) :: acc.map toIntBS) ?_
        refine List.map_congr_left fun j hj => ?_
        have hj_lt : j < tl.length + 1 := List.mem_range.mp hj
        have hget : (c :: c2 :: tl).reverse.getD j (.pos 0) = (c2 :: tl).reverse.getD j (.pos 0) := by
          rw [List.reverse_cons]
          have hlen_r : (c2 :: tl).reverse.length = tl.length + 1 := by simp
          rw [List.getD_append _ _ _ j (by omega)]
        rw [hget]
        have hsub : tl.length + 1 - j = (tl.length - j) + 1 := by omega
        rw [hsub, pow_succ']
        push_cast; ring

def applyAffFastGen (P64 : Nat) (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q : Nat)
    (cs : List BSInt) (eps : Nat) : List BSInt × Nat :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let L := Nat.add rest.length 1
      match ctxOpt with
      | none => bsAffineTubeDirect pB pA q (c0 :: rest) eps
      | some ctx =>
          if Nat.ble L ctx.nMax then
            match bsScaleQPowers ctx.q (c0 :: rest) with
            | (qPow, scaledCs) =>
                match bsAccumPacked scaledCs ctx.pCols 0 0 0 0 with
                | (accP, accN, sAccP, sAccN) =>
                    if Nat.blt sAccP ctx.lim && Nat.blt sAccN ctx.lim then
                      let canSalt := Nat.blt (Nat.add sAccP P64) ctx.lim && Nat.blt (Nat.add sAccN P64) ctx.lim
                      let seed := bsMixSeed sAccP sAccN
                      let acc := bsUnpackPowSalted ctx.split canSalt seed L accP accN
                      fOptBind (bsForceTube1DOpt (bsDivList (.pos 1) qPow acc, Nat.add eps L)) ([], 0) fun r => r
                    else
                      bsAffineTubeDirect pB pA q (c0 :: rest) eps
          else
            bsAffineTubeDirect pB pA q (c0 :: rest) eps

lemma bsApplyAffFast_eq_gen (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q : Nat)
    (cs : List BSInt) (eps : Nat) :
    bsApplyAffFast ctxOpt pB pA q cs eps = applyAffFastGen bsP2_64 ctxOpt pB pA q cs eps := rfl

theorem applyAffFastGen_eq_direct {P64 : ℕ} (hP64 : bsP2_64 ≤ P64)
    {ctxOpt : Option BSAffFastCtx} {pB pA : BSInt} {q : ℕ}
    (hctx : ValidAffCtxOpt pB pA q ctxOpt) (cs : List BSInt) (eps : ℕ) :
    (applyAffFastGen P64 ctxOpt pB pA q cs eps).1.map toIntBS =
      (bsAffineTubeDirect pB pA q cs eps).1.map toIntBS ∧
    (applyAffFastGen P64 ctxOpt pB pA q cs eps).2 =
      (bsAffineTubeDirect pB pA q cs eps).2 := by
  cases cs with
  | nil => dsimp [applyAffFastGen, bsAffineTubeDirect]; exact ⟨rfl, rfl⟩
  | cons c0 rest =>
      cases ctxOpt with
      | none =>
          unfold applyAffFastGen
          exact ⟨rfl, rfl⟩
      | some ctx =>
          rcases hctx with ⟨hpB, hpA, hq, hsp, hlen_cols, hcols⟩
          unfold applyAffFastGen
          dsimp only
          simp only [Nat.add_eq]
          set L := rest.length + 1
          by_cases hL : Nat.ble L ctx.nMax = true
          · rw [hL]; simp only [↓reduceIte]
            have hL_le : L ≤ ctx.nMax := Nat.ble_eq.mp hL
            rw [hq]
            unfold bsScaleQPowers
            rw [bsRevPlain_eq, List.append_nil]
            have hrev_ne : (c0 :: rest).reverse ≠ [] := by simp
            rcases hsc : bsScaleQPowersAux q (c0 :: rest).reverse 1 [] with ⟨qPow, scaledCs⟩
            have hsc_spec := bsScaleQPowersAux_spec q (c0 :: rest).reverse 1 [] hrev_ne
            rw [hsc] at hsc_spec
            rcases hsc_spec with ⟨hqPow, hsc_len, hsc_map⟩
            simp only [List.length_reverse, List.length_cons, Nat.add_sub_cancel, Nat.one_mul,
              List.length_nil, Nat.add_zero, List.reverse_reverse, Nat.cast_one, mul_one,
              List.map_nil, List.append_nil] at hqPow hsc_len hsc_map
            rcases hacc : bsAccumPacked scaledCs ctx.pCols 0 0 0 0 with ⟨accP, accN, sAccP, sAccN⟩
            by_cases hlt : (Nat.blt sAccP ctx.lim && Nat.blt sAccN ctx.lim) = true
            · rw [hlt]; simp only [↓reduceIte]
              rcases Bool.and_eq_true_iff.mp hlt with ⟨hsP_b, hsN_b⟩
              have hsP_lt : sAccP < ctx.lim := Nat.lt_of_succ_le (Nat.ble_eq.mp hsP_b)
              have hsN_lt : sAccN < ctx.lim := Nat.lt_of_succ_le (Nat.ble_eq.mp hsN_b)
              set vCols := (List.range ctx.nMax).map (fun k =>
                affBasisZ (toIntBS pB) (toIntBS pA) q k)
              have hv_len : ctx.pCols.length = vCols.length := by
                rw [hlen_cols, List.length_map, List.length_range]
              set cCap := (ctx.pCols.map (fun r => max r.2.2.1 r.2.2.2)).foldr max 0
              have hle_foldr : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
                intro xs; induction xs with
                | nil => intro _ h; simp at h
                | cons y yt ih =>
                    intro x hx; rcases List.mem_cons.mp hx with rfl | hm
                    · exact Nat.le_max_left _ _
                    · exact (ih x hm).trans (Nat.le_max_right y _)
              have hAccAll := bsAccumPacked_spec ctx.lim cCap scaledCs ctx.pCols vCols hv_len
                (fun k hk => by
                  have hk' : k < ctx.nMax := by rwa [← hlen_cols]
                  have hgv : vCols.getD k [] = affBasisZ (toIntBS pB) (toIntBS pA) q k := by
                    rw [List.getD_eq_getElem _ _ (by simp [vCols, hk'])]; simp [vCols]
                  rw [hgv]
                  have hmem : ctx.pCols.getD k (0, 0, 0, 0) ∈ ctx.pCols := by
                    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
                  have hcap_k : max (ctx.pCols.getD k (0, 0, 0, 0)).2.2.1
                      (ctx.pCols.getD k (0, 0, 0, 0)).2.2.2 ≤ cCap :=
                    hle_foldr _ _ (List.mem_map_of_mem hmem)
                  exact ⟨hcols k hk', (Nat.le_max_left _ _).trans hcap_k,
                    (Nat.le_max_right _ _).trans hcap_k⟩)
              rw [hacc] at hAccAll
              have hAccSpec := hAccAll.1
              set canSalt := Nat.blt (sAccP + P64) ctx.lim && Nat.blt (sAccN + P64) ctx.lim
              set seed := bsMixSeed sAccP sAccN
              have hunp := hAccSpec.toPackedVec.unpackPowSalted hsp hsP_lt hsN_lt canSalt seed L
                (fun hc => by
                  rcases Bool.and_eq_true_iff.mp hc with ⟨h1, h2⟩
                  have h1' : sAccP + P64 < ctx.lim := Nat.lt_of_succ_le (Nat.ble_eq.mp h1)
                  have h2' : sAccN + P64 < ctx.lim := Nat.lt_of_succ_le (Nat.ble_eq.mp h2)
                  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left hP64 sAccP) h1',
                    Nat.lt_of_le_of_lt (Nat.add_le_add_left hP64 sAccN) h2',
                    (bsMixSeed_le _ _).trans (Nat.le_succ 1073741789)⟩)
              unfold bsAffineTubeDirect
              simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd,
                Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
              refine ⟨?_, rfl⟩
              rw [bsDivList_map, bsDivList_map, hqPow, hunp, bsPadTake_map]
              refine congrArg (List.map _) (padTakeZ_congr_getD L fun i => ?_)
              rcases bsAffineTailRec_spec pB pA q (c0 :: rest) 0 [.pos 1] [pB, pA] []
                rfl rfl (by simp) with ⟨_, hraw_getD⟩
              rw [hraw_getD i, getD_linCombVecZ, hsc_map]
              have hnil : (([] : List BSInt).map toIntBS).getD i 0 = 0 := by cases i <;> rfl
              rw [hnil, zero_add]
              have hmin_eq : min ((List.map (fun j =>
                  toIntBS ((c0 :: rest).getD j (.pos 0)) * (q : ℤ) ^ (rest.length - j))
                  (List.range (rest.length + 1)))).length vCols.length = rest.length + 1 := by
                simp [vCols]; omega
              rw [hmin_eq]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < rest.length + 1 := Finset.mem_range.mp hj
              have hj_nMax : j < ctx.nMax := Nat.lt_of_lt_of_le hj_lt hL_le
              have hg1 : (List.map (fun m =>
                  toIntBS ((c0 :: rest).getD m (.pos 0)) * (q : ℤ) ^ (rest.length - m))
                  (List.range (rest.length + 1))).getD j 0 =
                  toIntBS ((c0 :: rest).getD j (.pos 0)) * (q : ℤ) ^ (rest.length - j) := by
                rw [List.getD_eq_getElem _ _ (by simp [hj_lt])]; simp
              have hg2 : vCols.getD j [] = affBasisZ (toIntBS pB) (toIntBS pA) q j := by
                rw [List.getD_eq_getElem _ _ (by simp [vCols, hj_nMax])]; simp [vCols]
              rw [hg1, hg2]; simp
            · have hltf : (Nat.blt sAccP ctx.lim && Nat.blt sAccN ctx.lim) = false :=
                Bool.eq_false_iff.mpr hlt
              rw [hltf]; exact ⟨rfl, rfl⟩
          · have hLf : Nat.ble L ctx.nMax = false := Bool.eq_false_iff.mpr hL
            rw [hLf]; exact ⟨rfl, rfl⟩

attribute [irreducible] applyAffFastGen

lemma h_1073741790_le_bsP2_64 : 1073741790 ≤ bsP2_64 := by
  rw [bsP2_64_eq]; norm_num

theorem bsApplyAffFast_eq_direct {ctxOpt : Option BSAffFastCtx} {pB pA : BSInt} {q : ℕ}
    (hctx : ValidAffCtxOpt pB pA q ctxOpt) (cs : List BSInt) (eps : ℕ) :
    (bsApplyAffFast ctxOpt pB pA q cs eps).1.map toIntBS =
      (bsAffineTubeDirect pB pA q cs eps).1.map toIntBS ∧
    (bsApplyAffFast ctxOpt pB pA q cs eps).2 =
      (bsAffineTubeDirect pB pA q cs eps).2 := by
  rw [bsApplyAffFast_eq_gen]
  exact applyAffFastGen_eq_direct le_rfl hctx cs eps

theorem InBSTubeZ.applyAffFast {S : ℕ} {ctxOpt : Option BSAffFastCtx}
    (pB pA : BSInt) {q : ℕ} (hq : 0 < q)
    (hctx : ValidAffCtxOpt pB pA q ctxOpt)
    (hw : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      -1 ≤ ((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ) ∧
      ((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ) ≤ 1)
    {cs : List BSInt} {eps : ℕ} {g : ℝ → ℝ} (hg : InBSTubeZ S (cs, eps) g) :
    InBSTubeZ S (bsApplyAffFast ctxOpt pB pA q cs eps)
      (fun z => g (((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ))) := by
  have hdir := hg.affineDirect pB pA hq hw
  rcases bsApplyAffFast_eq_direct hctx cs eps with ⟨hm, he⟩
  refine ⟨hdir.1, fun z hz1 hz2 => ?_⟩
  rw [hm, he]
  exact hdir.2 z hz1 hz2

/-! ### Batch List Extraction & Prepacking Helpers (`bsUvs44ToT88`, `bsExtract*`, `bsRestrictListFast`) -/

lemma bsUvs44ToT88Aux_spec {P44 : ℕ} (hP44 : P44 = 2 ^ 44) :
    ∀ (uvs : List (List Int × List Int)) (acc : List ((List BSInt × Nat) × (List BSInt × Nat))),
      ∃ out : List ((List BSInt × Nat) × (List BSInt × Nat)),
        bsUvs44ToT88Aux (.pos P44) uvs acc = acc.reverse ++ out ∧
        out.length = uvs.length ∧
        ∀ k < uvs.length,
          let p := uvs.getD k ([], [])
          let q := out.getD k (([], 0), ([], 0))
          q.1.1.map toIntBS = chebScaleZ (2 ^ 44) p.1 ∧ q.1.2 = 0 ∧
          q.2.1.map toIntBS = chebScaleZ (2 ^ 44) p.2 ∧ q.2.2 = 0
  | [], acc => ⟨[], by simp [bsUvs44ToT88Aux], rfl, fun _ h => by simp at h⟩
  | (u, v) :: uvs, acc => by
      set u' := bsNormList (bsVecScale (.pos P44) (bsListOfInt u))
      set v' := bsNormList (bsVecScale (.pos P44) (bsListOfInt v))
      have hstep : bsUvs44ToT88Aux (.pos P44) ((u, v) :: uvs) acc =
          bsUvs44ToT88Aux (.pos P44) uvs (((u', 0), (v', 0)) :: acc) := rfl
      rw [hstep]
      rcases bsUvs44ToT88Aux_spec hP44 uvs (((u', 0), (v', 0)) :: acc) with ⟨restOut, heq, hlen, hget⟩
      refine ⟨((u', 0), (v', 0)) :: restOut, ?_, by simp [hlen], fun k hk => ?_⟩
      · rw [heq, List.reverse_cons, List.append_assoc]; rfl
      · cases k with
        | zero =>
            dsimp [List.getD, u', v']
            simp [hP44]
        | succ k' =>
            exact hget k' (by simp at hk; omega)

lemma bsUvs44ToT88_spec (uvs : List (List Int × List Int)) :
    (bsUvs44ToT88 uvs).length = uvs.length ∧
    ∀ k < uvs.length,
      let p := uvs.getD k ([], [])
      let q := (bsUvs44ToT88 uvs).getD k (([], 0), ([], 0))
      q.1.1.map toIntBS = chebScaleZ (2 ^ 44) p.1 ∧ q.1.2 = 0 ∧
      q.2.1.map toIntBS = chebScaleZ (2 ^ 44) p.2 ∧ q.2.2 = 0 := by
  have hunf : bsUvs44ToT88 uvs = bsUvs44ToT88Aux (.pos bsP2_44) uvs [] := rfl
  rw [hunf]
  rcases bsUvs44ToT88Aux_spec bsP2_44_eq uvs [] with ⟨out, heq, hlen, hget⟩
  rw [List.reverse_nil, List.nil_append] at heq
  rw [heq]
  exact ⟨hlen, hget⟩

private lemma bsForceTube1DOpt_eq_some (t : List BSInt × Nat) :
    bsForceTube1DOpt t = some (bsNormList t.1, t.2) := by
  rcases t with ⟨cs, e⟩
  dsimp [bsForceTube1DOpt]
  cases bsNormList cs <;> rfl

private def extractU44Loop : List (List Int × List Int) → List (List BSInt × Nat) → List (List BSInt × Nat)
  | [], acc => bsRevPlain acc []
  | p :: xt, acc =>
      let u44 := bsNormList (bsListOfInt p.1)
      let uLo := bsNormList (bsListTake 72 u44)
      let eTail44 := bsL1 (bsListDrop 72 u44)
      match bsForceTube1DOpt (uLo, eTail44) with
      | some t => extractU44Loop xt (bsConsStrict t acc)
      | none => []

private lemma bsExtractU44_72_eq_loop (uvs : List (List Int × List Int)) :
    bsExtractU44_72 uvs = extractU44Loop uvs [] := by
  unfold bsExtractU44_72
  have : ∀ (xs : List (List Int × List Int)) (acc : List (List BSInt × Nat)),
      @List.rec (List Int × List Int) (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat))
        (fun acc => bsRevPlain acc [])
        (fun p _ ih acc =>
          let u44 := bsNormList (bsListOfInt p.1)
          let uLo := bsNormList (bsListTake 72 u44)
          let eTail44 := bsL1 (bsListDrop 72 u44)
          match bsForceTube1DOpt (uLo, eTail44) with
          | some t => ih (bsConsStrict t acc)
          | none => []) xs acc = extractU44Loop xs acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons p xt ih =>
        intro acc
        dsimp only [extractU44Loop]
        cases bsForceTube1DOpt _ with
        | none => rfl
        | some t => exact ih (bsConsStrict t acc)
  exact this uvs []

lemma bsExtractU44_72_spec (uvs : List (List Int × List Int)) :
    (bsExtractU44_72 uvs).length = uvs.length ∧
    ∀ k < uvs.length,
      InBSTubeZ 44 ((bsExtractU44_72 uvs).getD k ([], 0))
        (fun z => ((2 : ℝ)⁻¹ ^ 44) * evalChebZ (uvs.getD k ([], [])).1 z) := by
  rw [bsExtractU44_72_eq_loop]
  have hloop : ∀ (xs : List (List Int × List Int)) (acc : List (List BSInt × Nat)),
      ∃ out : List (List BSInt × Nat),
        extractU44Loop xs acc = acc.reverse ++ out ∧
        out.length = xs.length ∧
        ∀ k < xs.length,
          InBSTubeZ 44 (out.getD k ([], 0))
            (fun z => ((2 : ℝ)⁻¹ ^ 44) * evalChebZ (xs.getD k ([], [])).1 z) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        refine ⟨[], ?_, rfl, fun _ h => by simp at h⟩
        dsimp [extractU44Loop]; rw [bsRevPlain_eq]
    | cons p xt ih =>
        intro acc
        set u44 := bsNormList (bsListOfInt p.1)
        set uLo := bsNormList (bsListTake 72 u44)
        set eTail44 := bsL1 (bsListDrop 72 u44)
        set tF : List BSInt × Nat := (bsNormList uLo, eTail44)
        have hstep : extractU44Loop (p :: xt) acc = extractU44Loop xt (tF :: acc) := by
          dsimp only [extractU44Loop]
          rw [bsForceTube1DOpt_eq_some (uLo, eTail44)]
          dsimp only
          rw [bsConsStrict_eq]
        rw [hstep]
        rcases ih (tF :: acc) with ⟨restOut, heq, hlen, hget⟩
        refine ⟨tF :: restOut, ?_, by simp [hlen], fun k hk => ?_⟩
        · rw [heq, List.reverse_cons, List.append_assoc]; rfl
        · cases k with
          | zero =>
              have hget0a : (tF :: restOut).getD 0 ([], 0) = tF := rfl
              have hget0b : (p :: xt).getD 0 ([], []) = p := rfl
              try dsimp only
              rw [hget0a, hget0b]
              have htr := (InBSTubeZ.of_poly 44 u44).trunc 72
              unfold bsTubeTrunc InBSTubeZ at htr
              simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd,
                bsNormList_map_toIntBS, bsListTake_eq, List.map_take] at htr
              have he_eq : bsShiftDownErr 0 0 u44 (bsNormList (List.take 72 u44)) = eTail44 := by
                unfold bsShiftDownErr; dsimp only
                have hfp0 : bsFastPow2 0 = 1 := rfl
                rw [hfp0, Nat.add_eq, Nat.zero_add, bsCeilDiv_eq]
                unfold ceilDivNat
                rw [Nat.add_sub_cancel, Nat.div_one]
                dsimp [u44, eTail44]
                simp only [bsL1_eq, bsVecSub_map, bsVecScale_map, toIntBS_pos, Nat.cast_one,
                  bsNormList_map_toIntBS, bsListOfInt_map_toIntBS, List.map_take,
                  bsListDrop_eq, List.map_drop]
                have hsc1z : ∀ (ws : List ℤ), chebScaleZ 1 ws = ws := by
                  intro ws; induction ws with
                  | nil => rfl
                  | cons w wt ihw => simp [chebScaleZ, ihw]
                rw [hsc1z]
                unfold chebSubZ
                have hdiff_l1 : ∀ (n : ℕ) (ws : List ℤ),
                    chebL1Nat (chebAddZ ws (chebScaleZ (-1) (ws.take n))) =
                      chebL1Nat (ws.drop n) := by
                  intro n; induction n with
                  | zero => intro ws; cases ws <;> simp [chebAddZ, chebScaleZ, chebL1Nat]
                  | succ n' ihn =>
                      intro ws; cases ws with
                      | nil => rfl
                      | cons w wt =>
                          dsimp [List.take, List.drop, chebScaleZ, chebAddZ, chebL1Nat]
                          have hw0 : (w + -1 * w).natAbs = 0 := by ring_nf; rfl
                          rw [hw0, Nat.zero_add, ihn wt]
                rw [hdiff_l1]
              rw [he_eq] at htr
              have hu44 : u44.map toIntBS = p.1 := by dsimp [u44]; simp
              rw [hu44] at htr
              refine ⟨htr.1, fun z hz1 hz2 => ?_⟩
              dsimp [tF, uLo]
              simp only [bsNormList_map_toIntBS, bsListTake_eq, List.map_take, hu44]
              exact htr.2 z hz1 hz2
          | succ k' => exact hget k' (by simp at hk; omega)
  rcases hloop uvs [] with ⟨out, heq, hlen, hget⟩
  rw [List.reverse_nil, List.nil_append] at heq
  rw [heq]; exact ⟨hlen, hget⟩

private def extractV88Loop (sh44 : BSInt) (nV : Nat) :
    List (List Int × List Int) → List (List BSInt × Nat) → List (List BSInt × Nat)
  | [], acc => bsRevPlain acc []
  | p :: xt, acc =>
      let v88 := bsNormList (bsVecScale sh44 (bsListOfInt p.2))
      match bsForceTube1DOpt (bsTubeTrunc nV (v88, 0)) with
      | some vT => extractV88Loop sh44 nV xt (bsConsStrict vT acc)
      | none => []

private lemma extractV88Rec_eq_loop (sh44 : BSInt) (nV : Nat) :
    ∀ (xs : List (List Int × List Int)) (acc : List (List BSInt × Nat)),
      @List.rec (List Int × List Int) (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat))
        (fun acc => bsRevPlain acc [])
        (fun p _ ih acc =>
          let v88 := bsNormList (bsVecScale sh44 (bsListOfInt p.2))
          match bsForceTube1DOpt (bsTubeTrunc nV (v88, 0)) with
          | some vT => ih (bsConsStrict vT acc)
          | none => []) xs acc = extractV88Loop sh44 nV xs acc
  | [], _ => rfl
  | p :: xt, acc => by
      dsimp only [extractV88Loop]
      cases bsForceTube1DOpt _ with
      | none => rfl
      | some vT => exact extractV88Rec_eq_loop sh44 nV xt (bsConsStrict vT acc)

private lemma bsExtractV88_eq_loop (nV : Nat) (uvs : List (List Int × List Int)) :
    bsExtractV88 nV uvs = extractV88Loop (.pos bsP2_44) nV uvs [] :=
  extractV88Rec_eq_loop (.pos bsP2_44) nV uvs []

lemma extractV88Loop_spec {P44 : ℕ} (hP44 : P44 = 2 ^ 44) (nV : ℕ) (uvs : List (List Int × List Int)) :
    (extractV88Loop (.pos P44) nV uvs []).length = uvs.length ∧
    ∀ k < uvs.length,
      InBSTubeZ 88 ((extractV88Loop (.pos P44) nV uvs []).getD k ([], 0))
        (fun z => ((2 : ℝ)⁻¹ ^ 44) * evalChebZ (uvs.getD k ([], [])).2 z) := by
  have hloop : ∀ (xs : List (List Int × List Int)) (acc : List (List BSInt × Nat)),
      ∃ out : List (List BSInt × Nat),
        extractV88Loop (.pos P44) nV xs acc = acc.reverse ++ out ∧
        out.length = xs.length ∧
        ∀ k < xs.length,
          InBSTubeZ 88 (out.getD k ([], 0))
            (fun z => ((2 : ℝ)⁻¹ ^ 44) * evalChebZ (xs.getD k ([], [])).2 z) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        refine ⟨[], ?_, rfl, fun _ h => by simp at h⟩
        dsimp [extractV88Loop]; rw [bsRevPlain_eq]
    | cons p xt ih =>
        intro acc
        set v88 := bsNormList (bsVecScale (.pos P44) (bsListOfInt p.2))
        set vTr := bsTubeTrunc nV (v88, 0)
        set vT : List BSInt × Nat := (bsNormList vTr.1, vTr.2)
        have hstep : extractV88Loop (.pos P44) nV (p :: xt) acc =
            extractV88Loop (.pos P44) nV xt (vT :: acc) := by
          dsimp only [extractV88Loop]
          rw [bsForceTube1DOpt_eq_some vTr]
          dsimp only; rw [bsConsStrict_eq]
        rw [hstep]
        rcases ih (vT :: acc) with ⟨restOut, heq, hlen, hget⟩
        refine ⟨vT :: restOut, ?_, by simp [hlen], fun k hk => ?_⟩
        · rw [heq, List.reverse_cons, List.append_assoc]; rfl
        · cases k with
          | zero =>
              have hget0a : (vT :: restOut).getD 0 ([], 0) = vT := rfl
              have hget0b : (p :: xt).getD 0 ([], []) = p := rfl
              try dsimp only
              rw [hget0a, hget0b]
              have htr := (InBSTubeZ.of_poly 88 v88).trunc nV
              have hev : ∀ z : ℝ, ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (v88.map toIntBS) z =
                  ((2 : ℝ)⁻¹ ^ 44) * evalChebZ p.2 z := by
                intro z; dsimp [v88]
                simp only [bsNormList_map_toIntBS, bsVecScale_map, bsListOfInt_map_toIntBS,
                  evalChebZ_chebScaleZ, toIntBS_pos, hP44]
                norm_num [← mul_assoc]
              refine ⟨continuous_const.mul (continuous_evalChebAux 0 p.2), fun z hz1 hz2 => ?_⟩
              dsimp [vT]
              rw [bsNormList_map_toIntBS, ← hev z]
              exact htr.2 z hz1 hz2
          | succ k' => exact hget k' (by simp at hk; omega)
  rcases hloop uvs [] with ⟨out, heq, hlen, hget⟩
  rw [List.reverse_nil, List.nil_append] at heq
  rw [heq]; exact ⟨hlen, hget⟩

attribute [irreducible] extractV88Loop

lemma bsExtractV88_spec (nV : ℕ) (uvs : List (List Int × List Int)) :
    (bsExtractV88 nV uvs).length = uvs.length ∧
    ∀ k < uvs.length,
      InBSTubeZ 88 ((bsExtractV88 nV uvs).getD k ([], 0))
        (fun z => ((2 : ℝ)⁻¹ ^ 44) * evalChebZ (uvs.getD k ([], [])).2 z) := by
  rw [bsExtractV88_eq_loop]
  exact extractV88Loop_spec bsP2_44_eq nV uvs

private def restrictListLoop (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt) (q nKeep : Nat) :
    List (List BSInt × Nat) → List (List BSInt × Nat) → List (List BSInt × Nat)
  | [], acc => bsRevPlain acc []
  | item :: xt, acc =>
      match bsForceTube1DOpt (bsTubeTrunc nKeep (bsApplyAffFast ctxOpt pB pA q item.1 item.2)) with
      | some t => restrictListLoop ctxOpt pB pA q nKeep xt (t :: acc)
      | none => []

private lemma bsRestrictListFast_eq_loop (ctxOpt : Option BSAffFastCtx) (pB pA : BSInt)
    (q nKeep : Nat) (xs acc : List (List BSInt × Nat)) :
    bsRestrictListFast ctxOpt pB pA q nKeep xs acc =
      restrictListLoop ctxOpt pB pA q nKeep xs acc := by
  unfold bsRestrictListFast
  induction xs generalizing acc with
  | nil => rfl
  | cons item xt ih =>
      dsimp only [restrictListLoop]
      cases bsForceTube1DOpt _ with
      | none => rfl
      | some t => exact ih (t :: acc)

lemma bsRestrictListFast_spec {S : ℕ} {ctxOpt : Option BSAffFastCtx}
    (pB pA : BSInt) {q : ℕ} (hq : 0 < q) (nKeep : ℕ)
    (hctx : ValidAffCtxOpt pB pA q ctxOpt)
    (hw : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      -1 ≤ ((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ) ∧
      ((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ) ≤ 1)
    (ts : List (List BSInt × Nat)) (gs : List (ℝ → ℝ))
    (hlen : ts.length = gs.length)
    (hgs : ∀ k < ts.length, InBSTubeZ S (ts.getD k ([], 0)) (gs.getD k (fun _ => 0))) :
    (bsRestrictListFast ctxOpt pB pA q nKeep ts []).length = ts.length ∧
    ∀ k < ts.length,
      InBSTubeZ S ((bsRestrictListFast ctxOpt pB pA q nKeep ts []).getD k ([], 0))
        (fun z => (gs.getD k (fun _ => 0))
          (((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ))) := by
  rw [bsRestrictListFast_eq_loop]
  have hloop : ∀ (xs : List (List BSInt × Nat)) (fs : List (ℝ → ℝ))
      (acc : List (List BSInt × Nat)),
      xs.length = fs.length →
      (∀ k < xs.length, InBSTubeZ S (xs.getD k ([], 0)) (fs.getD k (fun _ => 0))) →
      ∃ out : List (List BSInt × Nat),
        restrictListLoop ctxOpt pB pA q nKeep xs acc = acc.reverse ++ out ∧
        out.length = xs.length ∧
        ∀ k < xs.length,
          InBSTubeZ S (out.getD k ([], 0))
            (fun z => (fs.getD k (fun _ => 0))
              (((toIntBS pB : ℝ) + (toIntBS pA : ℝ) * z) / (q : ℝ))) := by
    intro xs; induction xs with
    | nil =>
        intro fs acc _ _
        refine ⟨[], ?_, rfl, fun _ h => by simp at h⟩
        dsimp [restrictListLoop]; rw [bsRevPlain_eq]
    | cons item xt ih =>
        intro fs acc hl hfs
        cases fs with
        | nil => simp at hl
        | cons f ft =>
            set tTr := bsTubeTrunc nKeep (bsApplyAffFast ctxOpt pB pA q item.1 item.2)
            set tV : List BSInt × Nat := (bsNormList tTr.1, tTr.2)
            have hstep : restrictListLoop ctxOpt pB pA q nKeep (item :: xt) acc =
                restrictListLoop ctxOpt pB pA q nKeep xt (tV :: acc) := by
              dsimp only [restrictListLoop]
              rw [bsForceTube1DOpt_eq_some tTr]
            rw [hstep]
            rcases ih ft (tV :: acc) (by simp at hl; exact hl)
              (fun k hk => hfs (k + 1) (by simp; omega)) with ⟨restOut, heq, hlen', hget⟩
            refine ⟨tV :: restOut, ?_, by simp [hlen'], fun k hk => ?_⟩
            · rw [heq, List.reverse_cons, List.append_assoc]; rfl
            · cases k with
              | zero =>
                  have hget0a : (tV :: restOut).getD 0 ([], 0) = tV := rfl
                  have hget0b : (f :: ft).getD 0 (fun _ => 0) = f := rfl
                  try dsimp only
                  rw [hget0a, hget0b]
                  have h0 : InBSTubeZ S item f := by simpa [List.getD] using hfs 0 (by simp)
                  have htr := (h0.applyAffFast pB pA hq hctx hw).trunc nKeep
                  refine ⟨htr.1, fun z hz1 hz2 => ?_⟩
                  dsimp [tV]
                  rw [bsNormList_map_toIntBS]
                  exact htr.2 z hz1 hz2
              | succ k' => exact hget k' (by simp at hk; omega)
  rcases hloop ts gs [] hlen hgs with ⟨out, heq, hl, hg⟩
  rw [List.reverse_nil, List.nil_append] at heq
  rw [heq]; exact ⟨hl, hg⟩

end

end TruthMines.UnconditionalPrimeGaps
