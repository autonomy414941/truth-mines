import TruthMines.RealGrothendieckConstant.InnerWaveHermiteTileBitwise

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68
  innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68
  innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68
  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68
  pop32ToGroup

@[simp] lemma withStrictSwarSumSpec_eq {α : Type}
    (s : SwarSumSpec) (f : SwarSumSpec → α) :
    withStrictSwarSumSpec s f = f s := by
  rcases s with ⟨_, _, _, _, _, _⟩
  simp (config := { dsimp := false }) only [withStrictSwarSumSpec, withStrictNat_eq, withStrictPairList_eq]

private lemma strictRevTriples_peel_eq {α : Type} :
    ∀ (xs acc : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → α),
      strictRevTriples xs acc f = f (xs.reverse ++ acc)
  | [], acc, f => by simp [strictRevTriples]
  | (a, b, c) :: xs, acc, f => by
      simp (config := { dsimp := false }) only [strictRevTriples, withStrictNat_eq,
        strictRevTriples_peel_eq xs ((a, b, c) :: acc) f, List.reverse_cons, List.append_assoc,
        List.singleton_append]

@[simp] lemma withStrictTripleList_eq {α : Type}
    (xs : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → α) :
    withStrictTripleList xs f = f xs := by
  simp (config := { dsimp := false }) only [withStrictTripleList, strictRevTriples_peel_eq,
    List.append_nil, List.reverse_reverse]

lemma mkInnerFastStage_tiles_sound (mBuf depthL e1Twos321 : ℕ) :
    let fst := mkInnerFastStageVal mBuf depthL e1Twos321
    fst.base = mkInnerPowerStageCPS mBuf depthL e1Twos321 id ∧
    fst.rev512_160 = mkRev512Steps160 ∧
    fst.rev2048_192 = mkRev2048Steps192 ∧
    fst.rep368_272_b190 = repLimbMaskStrict 368 272 (1 <<< 190) ∧
    fst.exp272To768 = mkExpandStrideSteps 9 272 768 ∧
    fst.g0P = 2 ^ 64 ∧
    fst.limbMask192 = 2 ^ 192 - 1 ∧
    fst.rep1472_192_m40 = repLimbMaskStrict 1472 192 ((1 <<< 40) - 1) ∧
    (fst.tilesOk = true →
      fst.tiles16.length = 16 ∧
      (∀ b < 16, superTileValid b (fst.tiles16.getD b dummySuperTile)) ∧
      (∀ c < 4,
        (match c with
          | 0 => fst.biasE0 | 1 => fst.biasE1 | 2 => fst.biasE2 | _ => fst.biasE3) =
          (2 ^ 72) * ∑ idx ∈ Finset.range 512,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
      (∀ c < 4,
        (match c with
          | 0 => fst.biasO0 | 1 => fst.biasO1 | 2 => fst.biasO2 | _ => fst.biasO3) =
          (2 ^ 72) * ∑ idx ∈ Finset.range 512,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q)) := by
  intro fst
  dsimp (config := { iota := false }) only [fst]
  simp (config := { dsimp := false }) only [mkInnerFastStageVal, mkInnerFastStageCPS]
  set base0 := mkInnerPowerStageCPS mBuf depthL e1Twos321 id
  have hmk_eq : ∀ {α : Type} (f : InnerPowerStage → α),
      mkInnerPowerStageCPS mBuf depthL e1Twos321 f = f base0 := by
    intro α f
    dsimp (config := { iota := false }) only [base0]
    simp (config := { dsimp := false }) only [mkInnerPowerStageCPS, id_eq]
    simp (config := { dsimp := false }) only [withStrictNat_eq, withStrictSwarSumSpec_eq, withStrictTripleList_eq]
  rw [hmk_eq]
  simp (config := { dsimp := false }) only [withStrictNat_eq, withStrictBool_eq, withStrictSwarSumSpec_eq,
    withStrictTripleList_eq, withStrictPairList_eq]
  have hc1 := buildSuperTiles_chunk_sound 4 0
    innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
    (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
        fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
          fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
            innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
            fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
            (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by simp (config := { dsimp := false }) only [lookupCarrierEven]; simp (config := { dsimp := false }) [show i < 128 by omega_safe])
    (fun i hi => by simp (config := { dsimp := false }) only [lookupCarrierOdd]; simp (config := { dsimp := false }) [show i < 128 by omega_safe])
    (fun _ => ⟨rfl, fun _ h => by omega_safe, fun c _ => by cases c with | zero => rfl | succ c => cases c with | zero => rfl | succ c => cases c <;> rfl,
      fun c _ => by cases c with | zero => rfl | succ c => cases c with | zero => rfl | succ c => cases c <;> rfl⟩)
  obtain ⟨t1, ok1, se10, se11, se12, se13, so10, so11, so12, so13, heq1, hout1⟩ := hc1
  have hc2 := buildSuperTiles_chunk_sound 4 4
    innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1
    se10 se11 se12 se13 so10 so11 so12 so13 t1
    (fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
        fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
          fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
          (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by
      simp (config := { dsimp := false }) only [lookupCarrierEven]
      simp (config := { dsimp := false }) [show ¬(128 + i < 128) by omega_safe, show 128 + i < 256 by omega_safe])
    (fun i hi => by
      simp (config := { dsimp := false }) only [lookupCarrierOdd]
      simp (config := { dsimp := false }) [show ¬(128 + i < 128) by omega_safe, show 128 + i < 256 by omega_safe])
    (fun hok1 => by
      obtain ⟨_, h1, h2, h3, h4⟩ := hout1 hok1
      simpa using ⟨h1, h2, h3, h4⟩)
  obtain ⟨t2, ok2, se20, se21, se22, se23, so20, so21, so22, so23, heq2, hout2⟩ := hc2
  have hc3 := buildSuperTiles_chunk_sound 4 8
    innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2
    se20 se21 se22 se23 so20 so21 so22 so23 t2
    (fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
        fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
        (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by
      simp (config := { dsimp := false }) only [lookupCarrierEven]
      simp (config := { dsimp := false }) [show ¬(256 + i < 128) by omega_safe, show ¬(256 + i < 256) by omega_safe,
        show 256 + i < 384 by omega_safe])
    (fun i hi => by
      simp (config := { dsimp := false }) only [lookupCarrierOdd]
      simp (config := { dsimp := false }) [show ¬(256 + i < 128) by omega_safe, show ¬(256 + i < 256) by omega_safe,
        show 256 + i < 384 by omega_safe])
    (fun hok2 => by
      obtain ⟨_, h1, h2, h3, h4⟩ := hout2 hok2
      simpa using ⟨h1, h2, h3, h4⟩)
  obtain ⟨t3, ok3, se30, se31, se32, se33, so30, so31, so32, so33, heq3, hout3⟩ := hc3
  have hc4 := buildSuperTiles_chunk_sound 4 12
    innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3
    se30 se31 se32 se33 so30 so31 so32 so33 t3
    (fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
      (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by
      simp (config := { dsimp := false }) only [lookupCarrierEven]
      simp (config := { dsimp := false }) [show ¬(384 + i < 128) by omega_safe, show ¬(384 + i < 256) by omega_safe,
        show ¬(384 + i < 384) by omega_safe])
    (fun i hi => by
      simp (config := { dsimp := false }) only [lookupCarrierOdd]
      simp (config := { dsimp := false }) [show ¬(384 + i < 128) by omega_safe, show ¬(384 + i < 256) by omega_safe,
        show ¬(384 + i < 384) by omega_safe])
    (fun hok3 => by
      obtain ⟨_, h1, h2, h3, h4⟩ := hout3 hok3
      simpa using ⟨h1, h2, h3, h4⟩)
  obtain ⟨t4, ok4, se40, se41, se42, se43, so40, so41, so42, so43, heq4, hout4⟩ := hc4
  -- Lift the continuation out of `(t4, ok4, ...)` using CPS polymorphism of `build4SuperTilesCPS`!
  have hbuild_poly : ∀ {α : Type}
      (k : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α),
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
        (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
            innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
            fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
              fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                k) =
      k t4 ok4 se40 se41 se42 se43 so40 so41 so42 so43 := by
    intro α k
    have hnat : ∀ (cnt : ℕ) (ges gos : List (ℕ × ℕ)) (okA : Bool)
        (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (ac : List SuperTile32_272)
        (f : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α),
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
          ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f =
        let r := build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
          ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac
          (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9))
        f r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
          r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2 := by
      intro cnt
      induction cnt with
      | zero => intros; rfl
      | succ cnt ih =>
          intro ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f
          dsimp only [build4SuperTilesCPS]
          rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) ges a0 a1 a2 a3 with
            ⟨gE, oE, na0, na1, na2, na3, gs'⟩
          rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) gos b0 b1 b2 b3 with
            ⟨gO, oO, nb0, nb1, nb2, nb3, go'⟩
          simp (config := { dsimp := false }) only [withStrictBool_eq]
          exact ih gs' go' _ _ _ _ _ _ _ _ _ _ f
    have h4tuple :
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
          (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
              fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
                fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
                build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                  (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9))) =
        (t4, ok4, se40, se41, se42, se43, so40, so41, so42, so43) := by
      rw [heq1, heq2, heq3, heq4]
    clear hnat
    have h_gen : ∀ {β : Type} (g : (List SuperTile32_272 × Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → β),
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
          (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
              fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
                fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
                build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                  (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => g (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9))) =
        g (t4, ok4, se40, se41, se42, se43, so40, so41, so42, so43) := by
      intro β g
      have hcomm : ∀ (cnt : ℕ) (ges gos : List (ℕ × ℕ)) (okA : Bool)
          (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (ac : List SuperTile32_272)
          (f : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
            (List SuperTile32_272 × Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
            ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac
            (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => g (f x0 x1 x2 x3 x4 x5 x6 x7 x8 x9)) =
          g (build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
            ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f) := by
        intro cnt
        induction cnt with
        | zero => intros; rfl
        | succ cnt ih =>
            intro ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f
            dsimp only [build4SuperTilesCPS]
            rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) ges a0 a1 a2 a3 with
              ⟨gE, oE, na0, na1, na2, na3, gs'⟩
            rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) gos b0 b1 b2 b3 with
              ⟨gO, oO, nb0, nb1, nb2, nb3, go'⟩
            simp (config := { dsimp := false }) only [withStrictBool_eq]
            exact ih gs' go' _ _ _ _ _ _ _ _ _ _ f
      -- Push `g` outside the 4 nested `build4SuperTilesCPS` calls!
      have hs1 := hcomm 4 innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
        (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
            innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
            fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
              fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9)))
      rw [← h4tuple, ← hs1]
      refine congrArg (build4SuperTilesCPS _ 4 _ _ _ _ _ _ _ _ _ _ _ _) ?_
      ext t1' ok1' a0' a1' a2' a3' b0' b1' b2' b3'
      rw [← hcomm 4 innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68]
      refine congrArg (build4SuperTilesCPS _ 4 _ _ _ _ _ _ _ _ _ _ _ _) ?_
      ext t2' ok2' c0' c1' c2' c3' d0' d1' d2' d3'
      rw [← hcomm 4 innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68]
      refine congrArg (build4SuperTilesCPS _ 4 _ _ _ _ _ _ _ _ _ _ _ _) ?_
      ext t3' ok3' e0' e1' e2' e3' f0' f1' f2' f3'
      rw [← hcomm 4 innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68]
    exact h_gen (fun r => k r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
      r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2)
  rw [hbuild_poly]
  repeat rw [strictRevSuperTilesCPS_eq]
  repeat rw [List.append_nil]
  repeat rw [withStrictNat_eq]
  repeat rw [id_eq]
  refine ⟨by clear_value base0; cases base0; rfl, rfl, rfl, rfl, rfl,
    by simp [Nat.shiftLeft_eq], by simp [Nat.shiftLeft_eq], rfl, fun hok4 => ?_⟩
  obtain ⟨_, hlen4, htiles4, hse4, hso4⟩ := hout4 hok4
  have hsh72 : ∀ s : ℕ, s <<< 72 = 2 ^ 72 * s := by
    intro s; rw [Nat.shiftLeft_eq, mul_comm]
  refine ⟨by simp [hlen4], fun b hb => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have hrev_get : t4.reverse.getD b dummySuperTile = t4.getD (15 - b) dummySuperTile := by
      have hlen_t4 : t4.length = 16 := hlen4
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega_safe)]
      congr 2; omega_safe
    rw [hrev_get]
    have h := htiles4 (15 - b) (by omega_safe)
    simpa [show 12 + 4 - 1 - (15 - b) = b by omega_safe] using h
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
    rcases this with rfl | rfl | rfl | rfl
    · exact (hsh72 se40).trans (congrArg (2 ^ 72 * ·) (hse4 0 (by decide)))
    · exact (hsh72 se41).trans (congrArg (2 ^ 72 * ·) (hse4 1 (by decide)))
    · exact (hsh72 se42).trans (congrArg (2 ^ 72 * ·) (hse4 2 (by decide)))
    · exact (hsh72 se43).trans (congrArg (2 ^ 72 * ·) (hse4 3 (by decide)))
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
    rcases this with rfl | rfl | rfl | rfl
    · exact (hsh72 so40).trans (congrArg (2 ^ 72 * ·) (hso4 0 (by decide)))
    · exact (hsh72 so41).trans (congrArg (2 ^ 72 * ·) (hso4 1 (by decide)))
    · exact (hsh72 so42).trans (congrArg (2 ^ 72 * ·) (hso4 2 (by decide)))
    · exact (hsh72 so43).trans (congrArg (2 ^ 72 * ·) (hso4 3 (by decide)))

private lemma peelOneMode_sound (uHi uLo : ℕ)
    (hHi : (biasedLimbInner uHi 0).natAbs < 2 ^ 71)
    (hLo : (biasedLimbInner uLo 0).natAbs < 2 ^ 71) :
    let cP := biasedLimbInner uHi 0
    let cN := biasedLimbInner uLo 0
    match peelOneMode160 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) uHi uLo with
    | .mk cB sB csAbs uHi' uLo' =>
        uHi' = uHi / 2 ^ 160 ∧
        uLo' = uLo / 2 ^ 160 ∧
        cB < 2 ^ 73 ∧
        sB < 2 ^ 73 ∧
        (cB : ℤ) = cP + cN + 2 ^ 72 ∧
        (sB : ℤ) = cP - cN + 2 ^ 72 ∧
        csAbs = (cP + cN).natAbs + (cP - cN).natAbs := by
  simp (config := { dsimp := false }) only [peelOneMode160]; simp (config := { dsimp := false }) only [biasedLimbInner] at hHi hLo ⊢
  simp (config := { dsimp := false }) only [withStrictNat_eq]
  have hm160 : (1 <<< 160) - 1 = 2 ^ 160 - 1 := by decide
  have hb159 : (1 <<< 159 : ℕ) = 2 ^ 159 := by decide
  have hb72 : (1 <<< 72 : ℕ) = 2 ^ 72 := by decide
  rw [hm160, hb159, hb72, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one,
    nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow]
  have hP0 : uHi % 2 ^ 160 = natLimb 160 uHi 0 := by unfold natLimb; simp
  have hN0 : uLo % 2 ^ 160 = natLimb 160 uLo 0 := by unfold natLimb; simp
  rw [hP0, hN0]
  set vP := natLimb 160 uHi 0
  set vN := natLimb 160 uLo 0
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · omega_safe
  · omega_safe
  · omega_safe
  · omega_safe
  · split_ifs <;> omega_safe

lemma natLimb_div_pow_mul (w u k i : ℕ) :
    natLimb w (u / (2 ^ w) ^ k) i = natLimb w u (k + i) := by
  unfold natLimb
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add]
  congr 2; ring

private lemma peelRevTree_sound (eChBits oChBits : ℕ) (he : 0 < eChBits) (ho : 0 < oChBits) :
    ∀ (d uHi uLo : ℕ),
      (∀ t < 2 ^ d,
        (biasedLimbInner uHi t).natAbs < 2 ^ 71 ∧
        (biasedLimbInner uLo t).natAbs < 2 ^ 71) →
      match peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) eChBits oChBits d uHi uLo with
      | .mk cRev sRev csSum uHiOut uLoOut =>
          uHiOut = uHi / (2 ^ 160) ^ (2 ^ d) ∧
          uLoOut = uLo / (2 ^ 160) ^ (2 ^ d) ∧
          csSum = ∑ t ∈ Finset.range (2 ^ d),
            ((biasedLimbInner uHi t + biasedLimbInner uLo t).natAbs +
              (biasedLimbInner uHi t - biasedLimbInner uLo t).natAbs) ∧
          ∃ (cArr sArr : ℕ → ℕ),
            (∀ t < 2 ^ d, cArr t < 2 ^ 73 ∧ sArr t < 2 ^ 73 ∧
              (cArr t : ℤ) = biasedLimbInner uHi t + biasedLimbInner uLo t + 2 ^ 72 ∧
              (sArr t : ℤ) = biasedLimbInner uHi t - biasedLimbInner uLo t + 2 ^ 72) ∧
            cRev = ∑ i ∈ Finset.range (2 ^ d), cArr (2 ^ d - 1 - i) * (2 ^ eChBits) ^ i ∧
            sRev = ∑ i ∈ Finset.range (2 ^ d), sArr (2 ^ d - 1 - i) * (2 ^ oChBits) ^ i := by
  intro d
  induction d with
  | zero =>
      intro uHi uLo hbd
      dsimp only [peelRevTree]
      obtain ⟨hHi0, hLo0⟩ := hbd 0 (by decide)
      have hp := peelOneMode_sound uHi uLo hHi0 hLo0
      rcases hpeel : peelOneMode160 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) uHi uLo with
        ⟨cB, sB, csAbs, uHi', uLo'⟩
      rw [hpeel] at hp
      rcases hp with ⟨huH, huL, hcB_lt, hsB_lt, hcB_z, hsB_z, hcs⟩
      simp only [Nat.pow_zero, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self, mul_one]
      refine ⟨huH, huL, hcs, fun _ => cB, fun _ => sB, fun t ht => ?_, rfl, rfl⟩
      rcases Nat.lt_one_iff.mp ht with rfl
      exact ⟨hcB_lt, hsB_lt, hcB_z, hsB_z⟩
  | succ d ih =>
      intro uHi uLo hbd
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [peelRevTree]
      have h1 := ih uHi uLo (fun t ht => hbd t (by omega_safe))
      rcases hp1 : peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) eChBits oChBits d uHi uLo with
        ⟨cLo, sLo, aLo, uHiMid, uLoMid⟩
      rw [hp1] at h1
      rcases h1 with ⟨hHiM, hLoM, haLo, cArr1, sArr1, hArr1, hcLo, hsLo⟩
      have hmid_limb : ∀ t,
          biasedLimbInner uHiMid t = biasedLimbInner uHi (2 ^ d + t) ∧
          biasedLimbInner uLoMid t = biasedLimbInner uLo (2 ^ d + t) := by
        intro t
        dsimp only [biasedLimbInner]
        rw [hHiM, hLoM, natLimb_div_pow_mul, natLimb_div_pow_mul]
        exact ⟨rfl, rfl⟩
      have h2 := ih uHiMid uLoMid (fun t ht => by
        rw [(hmid_limb t).1, (hmid_limb t).2]
        exact hbd (2 ^ d + t) (by omega_safe))
      rcases hp2 : peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) eChBits oChBits d uHiMid uLoMid with
        ⟨cHi, sHi, aHi, uHiOut, uLoOut⟩
      rw [hp2] at h2
      rcases h2 with ⟨hHiO, hLoO, haHi, cArr2, sArr2, hArr2, hcHi, hsHi⟩
      simp (config := { dsimp := false }) only [withStrictNat_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hHiO, hHiM, Nat.div_div_eq_div_mul, ← pow_add, ← hpow]
      · rw [hLoO, hLoM, Nat.div_div_eq_div_mul, ← pow_add, ← hpow]
      · rw [haLo, haHi, hpow, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [(hmid_limb t).1, (hmid_limb t).2]
      · let cArr : ℕ → ℕ := fun t => if t < 2 ^ d then cArr1 t else cArr2 (t - 2 ^ d)
        let sArr : ℕ → ℕ := fun t => if t < 2 ^ d then sArr1 t else sArr2 (t - 2 ^ d)
        refine ⟨cArr, sArr, fun t ht => ?_, ?_, ?_⟩
        · dsimp only [cArr, sArr]
          by_cases hlt : t < 2 ^ d
          · simp only [hlt, ↓reduceIte]; exact hArr1 t hlt
          · simp only [hlt, ↓reduceIte]
            have hsub : t - 2 ^ d < 2 ^ d := by omega_safe
            obtain ⟨hA, hB, hC, hD⟩ := hArr2 (t - 2 ^ d) hsub
            rw [(hmid_limb (t - 2 ^ d)).1, (hmid_limb (t - 2 ^ d)).2,
              show 2 ^ d + (t - 2 ^ d) = t by omega_safe] at hC hD
            exact ⟨hA, hB, hC, hD⟩
        · have hsh : cLo <<< ((1 <<< d) * eChBits) = cLo * (2 ^ eChBits) ^ (2 ^ d) := by
            rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm (2 ^ d) eChBits, pow_mul]
          rw [hsh, hcHi, hcLo, hpow, Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [cArr]
            have hge : ¬(2 ^ d + 2 ^ d - 1 - i < 2 ^ d) := by omega_safe
            simp only [hge, ↓reduceIte, show 2 ^ d + 2 ^ d - 1 - i - 2 ^ d = 2 ^ d - 1 - i by omega_safe]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [cArr]
            have hlt : 2 ^ d - 1 - i < 2 ^ d := by omega_safe
            simp only [show 2 ^ d + 2 ^ d - 1 - (2 ^ d + i) = 2 ^ d - 1 - i by omega_safe, hlt, ↓reduceIte]
            rw [mul_assoc, ← pow_add, add_comm i (2 ^ d)]
        · have hsh : sLo <<< ((1 <<< d) * oChBits) = sLo * (2 ^ oChBits) ^ (2 ^ d) := by
            rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm (2 ^ d) oChBits, pow_mul]
          rw [hsh, hsHi, hsLo, hpow, Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [sArr]
            have hge : ¬(2 ^ d + 2 ^ d - 1 - i < 2 ^ d) := by omega_safe
            simp only [hge, ↓reduceIte, show 2 ^ d + 2 ^ d - 1 - i - 2 ^ d = 2 ^ d - 1 - i by omega_safe]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [sArr]
            have hlt : 2 ^ d - 1 - i < 2 ^ d := by omega_safe
            simp only [show 2 ^ d + 2 ^ d - 1 - (2 ^ d + i) = 2 ^ d - 1 - i by omega_safe, hlt, ↓reduceIte]
            rw [mul_assoc, ← pow_add, add_comm i (2 ^ d)]

attribute [local irreducible] peelRevTree

private lemma addSuperProdShifted_sound (lookupFn : ℕ → ℕ × ℕ) (base : ℕ)
    (grp : SuperGroup32_272) (hgrp : superGroupValid lookupFn base grp)
    (A : ℕ → ℕ) (hA : ∀ t < 32, A t < 2 ^ 73)
    (mul : ℕ) (hmul : mul = ∑ i ∈ Finset.range 32, A (31 - i) * (2 ^ grp.chBits) ^ i)
    (c : ℕ) (hc : c < 4) (acc : ℕ) :
    addSuperProdShifted grp.shBits grp.topShift31 grp.chMask acc mul (superGroupStream c grp) =
      acc + ∑ q ∈ Finset.range 368,
        (∑ t ∈ Finset.range 32, A t * lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c)) *
          (2 ^ 272) ^ q := by
  rcases hgrp with ⟨qMin, chLen, _, hchLen_ge, _, hsh, hch, hts, hcm, hstreams⟩
  obtain ⟨B, hB_cap, hB_poly, hmat_eq⟩ := hstreams c hc
  unfold addSuperProdShifted
  have hgoal_rhs :
      (∑ q ∈ Finset.range 368,
        (∑ t ∈ Finset.range 32, A t * lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c)) *
          (2 ^ 272) ^ q) =
      (∑ t ∈ Finset.range 32, A t * B t) * (2 ^ 272) ^ qMin := by
    calc (∑ q ∈ Finset.range 368,
          (∑ t ∈ Finset.range 32, A t * lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c)) *
            (2 ^ 272) ^ q)
        = ∑ t ∈ Finset.range 32,
            A t * (∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c) * (2 ^ 272) ^ q) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ t ∈ Finset.range 32, A t * (B t * (2 ^ 272) ^ qMin) := by
          refine Finset.sum_congr rfl fun t ht => by rw [hB_poly t (Finset.mem_range.mp ht)]
      _ = (∑ t ∈ Finset.range 32, A t * B t) * (2 ^ 272) ^ qMin := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
  rw [hgoal_rhs]
  by_cases hmz : superGroupStream c grp = 0
  · have hm_beq : (superGroupStream c grp == 0) = true := beq_iff_eq.mpr hmz
    simp only [hm_beq, ↓reduceIte]
    rw [hmz] at hmat_eq
    have hB_zero : ∀ t < 32, B t = 0 := by
      intro t ht
      have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
        (f := fun t => B t * (2 ^ grp.chBits) ^ t)
      rw [← hmat_eq] at hle
      have hpos : 0 < (2 ^ grp.chBits) ^ t := by positivity
      exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_right (ne_of_gt hpos)
    have hdot_zero : ∑ t ∈ Finset.range 32, A t * B t = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hB_zero t (Finset.mem_range.mp ht), mul_zero]
    rw [hdot_zero, zero_mul, add_zero]
  · have hm_beq : (superGroupStream c grp == 0) = false := beq_eq_false_iff_ne.mpr hmz
    simp only [hm_beq, Bool.false_eq_true, ↓reduceIte]
    refine congrArg (acc + ·) ?_
    have hEw : 5 < grp.chBits := by rw [hch]; omega_safe
    have hAB : ∀ i < 32, ∀ j < 32, A i * B j < 2 ^ (grp.chBits - 5) := by
      intro i hi j hj
      calc A i * B j
          < 2 ^ 73 * 2 ^ ((chLen - 2) * 272 + 68) :=
            Nat.mul_lt_mul'' (hA i hi) (hB_cap j hj)
        _ = 2 ^ ((chLen - 2) * 272 + 141) := by rw [← pow_add]; exact congrArg (2 ^ ·) (by omega_safe)
        _ ≤ 2 ^ (grp.chBits - 5) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            rw [hch]; omega_safe
    have hlimb_extract :
        (((mul * superGroupStream c grp) >>> grp.topShift31) &&& grp.chMask) =
          natLimb grp.chBits (mul * superGroupStream c grp) 31 := by
      unfold natLimb
      rw [hts, hcm, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
    rw [hlimb_extract, hmul, hmat_eq,
      kroneckerRevDot_eq 32 5 grp.chBits (by decide) (by decide) hEw A B hAB,
      Nat.shiftLeft_eq, hsh, mul_comm qMin 272, pow_mul]

lemma contractSuperTiles_sound :
    ∀ (bRem bBase : ℕ) (ts : List SuperTile32_272) (uHi uLo : ℕ)
      (ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS : ℕ)
      (uHiOrig uLoOrig : ℕ),
      bBase + bRem = 16 →
      ts.length = bRem →
      (∀ i < bRem, superTileValid (bBase + i) (ts.getD i dummySuperTile)) →
      uHi = uHiOrig / (2 ^ 160) ^ (32 * bBase) →
      uLo = uLoOrig / (2 ^ 160) ^ (32 * bBase) →
      (∀ idx < 512,
        (biasedLimbInner uHiOrig idx).natAbs < 2 ^ 71 ∧
        (biasedLimbInner uLoOrig idx).natAbs < 2 ^ 71) →
      (∀ c < 4,
        (match c with | 0 => ae0 | 1 => ae1 | 2 => ae2 | _ => ae3) =
          ∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range (32 * bBase),
              (biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c)) * (2 ^ 272) ^ q) →
      (∀ c < 4,
        (match c with | 0 => ao0 | 1 => ao1 | 2 => ao2 | _ => ao3) =
          ∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range (32 * bBase),
              (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c)) * (2 ^ 272) ^ q) →
      sCS = ∑ idx ∈ Finset.range (32 * bBase),
        ((biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx).natAbs +
          (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx).natAbs) →
      match contractSuperTiles16 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) ts uHi uLo
          ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS with
      | .mk fe0 fe1 fe2 fe3 fo0 fo1 fo2 fo3 fsCS =>
          fsCS = ∑ idx ∈ Finset.range 512,
            ((biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx).natAbs +
              (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx).natAbs) ∧
          (∀ c < 4,
            (match c with | 0 => fe0 | 1 => fe1 | 2 => fe2 | _ => fe3) =
              ∑ q ∈ Finset.range 368,
                (∑ idx ∈ Finset.range 512,
                  (biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                    lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c)) * (2 ^ 272) ^ q) ∧
          (∀ c < 4,
            (match c with | 0 => fo0 | 1 => fo1 | 2 => fo2 | _ => fo3) =
              ∑ q ∈ Finset.range 368,
                (∑ idx ∈ Finset.range 512,
                  (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                    lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c)) * (2 ^ 272) ^ q) := by
  intro bRem
  induction bRem with
  | zero =>
      intro bBase ts uHi uLo ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS uHiOrig uLoOrig
        hsum hlen _ _ _ _ hae hao hcs
      cases ts with
      | nil =>
          have hb : bBase = 16 := by omega_safe
          subst hb
          simpa [contractSuperTiles16] using ⟨hcs, hae, hao⟩
      | cons _ _ => simp at hlen
  | succ bRem ih =>
      intro bBase ts uHi uLo ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS uHiOrig uLoOrig
        hsum hlen htiles huH huL hbd hae hao hcs
      cases ts with
      | nil => simp at hlen
      | cons tile ts =>
          rcases tile with ⟨grpE, grpO⟩
          have htile0 := htiles 0 (by omega_safe)
          simp only [Nat.add_zero, List.getD_cons_zero] at htile0
          obtain ⟨hgE, hgO⟩ := htile0
          have hech_pos : 0 < grpE.chBits := by
            rcases hgE with ⟨_, chL, _, hge2, _, _, hch, _⟩; rw [hch]; omega_safe
          have hoch_pos : 0 < grpO.chBits := by
            rcases hgO with ⟨_, chL, _, hge2, _, _, hch, _⟩; rw [hch]; omega_safe
          have hlimb_shift : ∀ t,
              biasedLimbInner uHi t = biasedLimbInner uHiOrig (32 * bBase + t) ∧
              biasedLimbInner uLo t = biasedLimbInner uLoOrig (32 * bBase + t) := by
            intro t
            dsimp only [biasedLimbInner]
            rw [huH, huL, natLimb_div_pow_mul, natLimb_div_pow_mul]
            exact ⟨rfl, rfl⟩
          rcases grpE with ⟨esh, ech, ets31, ecm, em0, em1, em2, em3⟩
          rcases grpO with ⟨osh, och, ots31, ocm, om0, om1, om2, om3⟩
          have hpeel := peelRevTree_sound ech och hech_pos hoch_pos 5 uHi uLo
            (fun t ht => by
              rw [(hlimb_shift t).1, (hlimb_shift t).2]
              exact hbd (32 * bBase + t) (by show 32 * bBase + t < 512; omega_safe))
          dsimp only [contractSuperTiles16]
          generalize peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) ech och 5 uHi uLo = pRes at hpeel ⊢
          rcases pRes with ⟨cRev, sRev, a32, uHi', uLo'⟩
          dsimp only at hpeel
          rcases hpeel with ⟨huH', huL', ha32, cArr, sArr, hArr, hcRev, hsRev⟩
          simp (config := { dsimp := false }) only [withStrictNat_eq]
          have hA_ev : ∀ t < 32, cArr t < 2 ^ 73 := fun t ht => (hArr t (by simpa using ht)).1
          have hA_od : ∀ t < 32, sArr t < 2 ^ 73 := fun t ht => (hArr t (by simpa using ht)).2.1
          have hcArr_toNat : ∀ t < 32,
              cArr t = (biasedLimbInner uHiOrig (32 * bBase + t) +
                biasedLimbInner uLoOrig (32 * bBase + t) + 2 ^ 72).toNat := by
            intro t ht
            have hz := (hArr t (by simpa using ht)).2.2.1
            rw [(hlimb_shift t).1, (hlimb_shift t).2] at hz
            omega_safe
          have hsArr_toNat : ∀ t < 32,
              sArr t = (biasedLimbInner uHiOrig (32 * bBase + t) -
                biasedLimbInner uLoOrig (32 * bBase + t) + 2 ^ 72).toNat := by
            intro t ht
            have hz := (hArr t (by simpa using ht)).2.2.2
            rw [(hlimb_shift t).1, (hlimb_shift t).2] at hz
            omega_safe
          set gE : SuperGroup32_272 := ⟨esh, ech, ets31, ecm, em0, em1, em2, em3⟩
          set gO : SuperGroup32_272 := ⟨osh, och, ots31, ocm, om0, om1, om2, om3⟩
          have hstep_stream : ∀ (isEv : Bool) (c : ℕ), c < 4 →
              (if isEv then
                addSuperProdShifted gE.shBits gE.topShift31 gE.chMask
                  (match c with | 0 => ae0 | 1 => ae1 | 2 => ae2 | _ => ae3) cRev (superGroupStream c gE)
               else
                addSuperProdShifted gO.shBits gO.topShift31 gO.chMask
                  (match c with | 0 => ao0 | 1 => ao1 | 2 => ao2 | _ => ao3) sRev (superGroupStream c gO)) =
              if isEv then
                ∑ q ∈ Finset.range 368,
                  (∑ idx ∈ Finset.range (32 * (bBase + 1)),
                    (biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                      lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c)) * (2 ^ 272) ^ q
              else
                ∑ q ∈ Finset.range 368,
                  (∑ idx ∈ Finset.range (32 * (bBase + 1)),
                    (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                      lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c)) * (2 ^ 272) ^ q := by
            intro isEv c hc
            cases isEv
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [addSuperProdShifted_sound lookupCarrierOdd (32 * bBase) gO hgO sArr hA_od sRev hsRev c hc,
                hao c hc, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← add_mul, show 32 * (bBase + 1) = 32 * bBase + 32 by ring, Finset.sum_range_add]
              refine congrArg (· * (2 ^ 272) ^ q) (congrArg (_ + ·) ?_)
              exact Finset.sum_congr rfl fun t ht => by rw [hsArr_toNat t (Finset.mem_range.mp ht)]
            · simp only [↓reduceIte]
              rw [addSuperProdShifted_sound lookupCarrierEven (32 * bBase) gE hgE cArr hA_ev cRev hcRev c hc,
                hae c hc, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← add_mul, show 32 * (bBase + 1) = 32 * bBase + 32 by ring, Finset.sum_range_add]
              refine congrArg (· * (2 ^ 272) ^ q) (congrArg (_ + ·) ?_)
              exact Finset.sum_congr rfl fun t ht => by rw [hcArr_toNat t (Finset.mem_range.mp ht)]
          exact ih (bBase + 1) ts uHi' uLo'
            (addSuperProdShifted esh ets31 ecm ae0 cRev em0)
            (addSuperProdShifted esh ets31 ecm ae1 cRev em1)
            (addSuperProdShifted esh ets31 ecm ae2 cRev em2)
            (addSuperProdShifted esh ets31 ecm ae3 cRev em3)
            (addSuperProdShifted osh ots31 ocm ao0 sRev om0)
            (addSuperProdShifted osh ots31 ocm ao1 sRev om1)
            (addSuperProdShifted osh ots31 ocm ao2 sRev om2)
            (addSuperProdShifted osh ots31 ocm ao3 sRev om3)
            (sCS + a32) uHiOrig uLoOrig
            (by omega_safe) (by simp at hlen; exact hlen)
            (fun i hi => by
              have h := htiles (i + 1) (by omega_safe)
              simpa [show bBase + (i + 1) = bBase + 1 + i by omega_safe] using h)
            (by rw [huH', huH, Nat.div_div_eq_div_mul, ← pow_add,
              show 32 * bBase + 2 ^ 5 = 32 * (bBase + 1) by ring])
            (by rw [huL', huL, Nat.div_div_eq_div_mul, ← pow_add,
              show 32 * bBase + 2 ^ 5 = 32 * (bBase + 1) by ring])
            hbd
            (fun c hc => by
              have h := hstep_stream true c hc
              have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
              rcases this with rfl | rfl | rfl | rfl <;> simpa [gE, superGroupStream] using h)
            (fun c hc => by
              have h := hstep_stream false c hc
              have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
              rcases this with rfl | rfl | rfl | rfl <;> simpa [gO, superGroupStream] using h)
            (by
              rw [hcs, ha32, show 32 * (bBase + 1) = 32 * bBase + 2 ^ 5 by ring, Finset.sum_range_add]
              refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => ?_)
              rw [(hlimb_shift t).1, (hlimb_shift t).2])

lemma mergeStreams_sound (st : InnerPowerStage)
    (hmod : st.mod192Full = 2 ^ (1472 * 192))
    (hmask : st.mask192Full = 2 ^ (1472 * 192) - 1)
    (hbias : st.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190))
    (lookupFn : ℕ → ℕ × ℕ)
    (hlimb65 : ∀ idx < 512, ∀ k < 1472, lookupGaussRowPacked (lookupFn idx) k < 2 ^ 65)
    (W : ℕ → ℤ) (hW : ∀ idx < 512, |W idx| < 2 ^ 72)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (ha : ∀ c < 4,
      (match c with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) =
        ∑ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512,
            (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q)
    (hb : ∀ c < 4,
      (match c with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) =
        (2 ^ 72) * ∑ idx ∈ Finset.range 512,
          ∑ q ∈ Finset.range 368,
            lookupGaussRowPacked (lookupFn idx) (4 * q + c) * (2 ^ 272) ^ q) :
    let out := merge4Streams272To192Mod st
      (repLimbMaskStrict 368 272 (1 <<< 190)) (mkExpandStrideSteps 9 272 768)
      a0 a1 a2 a3 b0 b1 b2 b3
    (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((out : ℤ) -
        ∑ r ∈ Finset.range 1472,
          (∑ idx ∈ Finset.range 512, W idx * (lookupGaussRowPacked (lookupFn idx) r : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
  intro out
  dsimp (config := { iota := false }) only [out]; simp (config := { dsimp := false }) only [merge4Streams272To192Mod]
  simp (config := { dsimp := false }) only [withStrictNat_eq]
  let V : ℕ → ℤ := fun r => ∑ idx ∈ Finset.range 512, W idx * (lookupGaussRowPacked (lookupFn idx) r : ℤ)
  have hV_bd : ∀ r < 1472, |V r| < 2 ^ 190 := by
    intro r hr
    calc |V r|
        ≤ ∑ idx ∈ Finset.range 512, |W idx * (lookupGaussRowPacked (lookupFn idx) r : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _ ∈ Finset.range 512, (2 ^ 72 * 2 ^ 65 : ℤ) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ fun idx hidx => ?_
          have hi := Finset.mem_range.mp hidx
          rw [abs_mul, Int.abs_natCast]
          exact mul_lt_mul'' (hW idx hi) (by exact_mod_cast hlimb65 idx hi r hr)
            (abs_nonneg _) (Nat.cast_nonneg _)
      _ = 512 * 2 ^ 72 * 2 ^ 65 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ < 2 ^ 190 := by norm_num
  let aSel : ℕ → ℕ := fun c => match c with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
  let bSel : ℕ → ℕ := fun c => match c with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
  have ha' : ∀ c < 4, aSel c =
      ∑ q ∈ Finset.range 368,
        (∑ idx ∈ Finset.range 512,
          (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q := ha
  have hb' : ∀ c < 4, bSel c =
      (2 ^ 72) * ∑ idx ∈ Finset.range 512,
        ∑ q ∈ Finset.range 368,
          lookupGaussRowPacked (lookupFn idx) (4 * q + c) * (2 ^ 272) ^ q := hb
  have hstream_exp : ∀ c < 4,
      applyStrideSteps (mkExpandStrideSteps 9 272 768)
        ((aSel c + repLimbMaskStrict 368 272 (1 <<< 190)) - bSel c) =
      ∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ 768) ^ q := by
    intro c hc
    have hb_swap :
        (2 ^ 72) * (∑ idx ∈ Finset.range 512,
          ∑ q ∈ Finset.range 368, lookupGaussRowPacked (lookupFn idx) (4 * q + c) * (2 ^ 272) ^ q) =
        ∑ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have hrep : repLimbMaskStrict 368 272 (1 <<< 190) =
        ∑ q ∈ Finset.range 368, 2 ^ 190 * (2 ^ 272) ^ q := by
      rw [repLimbMaskStrict_eq, show (1 <<< 190 : ℕ) = 2 ^ 190 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum 368 272 (2 ^ 190) (by decide) (by decide)]
    have hsub_eq :
        ((aSel c + repLimbMaskStrict 368 272 (1 <<< 190)) - bSel c) =
        ∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ 272) ^ q := by
      rw [ha' c hc, hb' c hc, hb_swap, hrep]
      have hterm : ∀ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512,
            (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) + 2 ^ 190 =
          (V (4 * q + c) + 2 ^ 190).toNat +
            (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) := by
        intro q hq
        have hq_lt := Finset.mem_range.mp hq
        have hv_lt := hV_bd (4 * q + c) (by omega_safe)
        have hV_nonneg : 0 ≤ V (4 * q + c) + 2 ^ 190 := by
          have := neg_abs_le (V (4 * q + c)); linarith
        have hz_eq :
            (((∑ idx ∈ Finset.range 512,
              (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) + 2 ^ 190 : ℕ) : ℤ) =
            (((V (4 * q + c) + 2 ^ 190).toNat +
              (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg hV_nonneg]
          simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          dsimp only [V]
          have hW_pos : ∀ idx ∈ Finset.range 512,
              ((W idx + 2 ^ 72).toNat : ℤ) = W idx + (2 : ℤ) ^ 72 := by
            intro idx hidx
            have hw := hW idx (Finset.mem_range.mp hidx)
            have := neg_abs_le (W idx)
            exact Int.toNat_of_nonneg (by linarith)
          have hsum_split :
              (∑ idx ∈ Finset.range 512,
                ((W idx + 2 ^ 72).toNat : ℤ) * (lookupGaussRowPacked (lookupFn idx) (4 * q + c) : ℤ)) =
              (∑ idx ∈ Finset.range 512,
                W idx * (lookupGaussRowPacked (lookupFn idx) (4 * q + c) : ℤ)) +
              (∑ idx ∈ Finset.range 512,
                (2 : ℤ) ^ 72 * (lookupGaussRowPacked (lookupFn idx) (4 * q + c) : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun idx hidx => ?_
            rw [hW_pos idx hidx, add_mul]
          rw [hsum_split]; ring
        exact_mod_cast hz_eq
      have hadd_poly :
          (∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range 512,
              (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q) +
          (∑ q ∈ Finset.range 368, 2 ^ 190 * (2 ^ 272) ^ q) =
          (∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ 272) ^ q) +
          (∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← add_mul, ← add_mul, hterm q hq]
      rw [hadd_poly, Nat.add_sub_cancel]
    rw [hsub_eq]
    let fPad : ℕ → ℕ := fun q => if q < 368 then (V (4 * q + c) + 2 ^ 190).toNat else 0
    have hf_lt : ∀ q < 2 ^ 9, fPad q < 2 ^ 272 := by
      intro q _
      dsimp only [fPad]
      split_ifs with hq
      · have hv := hV_bd (4 * q + c) (by omega_safe)
        have hlt_z : V (4 * q + c) + 2 ^ 190 < (2 ^ 272 : ℤ) := by
          have h1 : V (4 * q + c) + 2 ^ 190 < 2 ^ 190 + 2 ^ 190 := by
            have := le_abs_self (V (4 * q + c)); linarith
          have h2 : (2 ^ 190 + 2 ^ 190 : ℤ) = 2 ^ 191 := by ring
          have h3 : (2 : ℤ) ^ 191 < 2 ^ 272 := pow_lt_pow_right₀ (by norm_num) (by decide)
          exact (h1.trans_eq h2).trans h3
        omega_safe
      · positivity
    have hpad_sum : ∀ w : ℕ,
        (∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ w) ^ q) =
        ∑ q ∈ Finset.range (2 ^ 9), fPad q * (2 ^ w) ^ q := by
      intro w
      have h512 : 2 ^ 9 = 368 + 144 := by decide
      rw [h512, Finset.sum_range_add]
      have hz_hi : ∑ x ∈ Finset.range 144, fPad (368 + x) * (2 ^ w) ^ (368 + x) = 0 :=
        Finset.sum_eq_zero fun x _ => by dsimp only [fPad]; simp (config := { dsimp := false }) [show ¬(368 + x < 368) by omega_safe]
      rw [hz_hi, add_zero]
      refine Finset.sum_congr rfl fun q hq => by
        dsimp only [fPad]; simp [Finset.mem_range.mp hq]
    rw [hpad_sum 272,
      applyStrideSteps_mkExpandStrideSteps_eq 9 272 768 (by decide) (by decide) (by decide) fPad hf_lt,
      ← hpad_sum 768]
  have hu0 : applyStrideSteps (mkExpandStrideSteps 9 272 768)
      ((a0 + repLimbMaskStrict 368 272 (1 <<< 190)) - b0) =
      ∑ q ∈ Finset.range 368, (V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 768) ^ q :=
    hstream_exp 0 (by decide)
  have hu1 : applyStrideSteps (mkExpandStrideSteps 9 272 768)
      ((a1 + repLimbMaskStrict 368 272 (1 <<< 190)) - b1) =
      ∑ q ∈ Finset.range 368, (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 768) ^ q :=
    hstream_exp 1 (by decide)
  have hu2 : applyStrideSteps (mkExpandStrideSteps 9 272 768)
      ((a2 + repLimbMaskStrict 368 272 (1 <<< 190)) - b2) =
      ∑ q ∈ Finset.range 368, (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 768) ^ q :=
    hstream_exp 2 (by decide)
  have hu3 : applyStrideSteps (mkExpandStrideSteps 9 272 768)
      ((a3 + repLimbMaskStrict 368 272 (1 <<< 190)) - b3) =
      ∑ q ∈ Finset.range 368, (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 768) ^ q :=
    hstream_exp 3 (by decide)
  rw [hu0, hu1, hu2, hu3]
  have hinterleave :
      (∑ q ∈ Finset.range 368, (V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 768) ^ q) +
      ((∑ q ∈ Finset.range 368, (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 768) ^ q) <<< 192) +
      ((∑ q ∈ Finset.range 368, (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 768) ^ q) <<< 384) +
      ((∑ q ∈ Finset.range 368, (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 768) ^ q) <<< 576) =
      ∑ r ∈ Finset.range 1472, (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r := by
    simp only [Nat.shiftLeft_eq]
    have h768 : ∀ q c : ℕ,
        (2 ^ 768) ^ q * 2 ^ (192 * c) = (2 ^ 192) ^ (4 * q + c) := by
      intro q c
      calc (2 ^ 768) ^ q * 2 ^ (192 * c)
          = 2 ^ (768 * q + 192 * c) := by rw [← pow_mul, ← pow_add]
        _ = 2 ^ (192 * (4 * q + c)) := by congr 1; ring
        _ = (2 ^ 192) ^ (4 * q + c) := by rw [pow_mul]
    have hrhs_mod4 :
        (∑ r ∈ Finset.range 1472, (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r) =
        ∑ q ∈ Finset.range 368,
          ((V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 0) +
           (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 1) +
           (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 2) +
           (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 3)) := by
      have hind : ∀ n : ℕ,
          (∑ r ∈ Finset.range (4 * n), (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r) =
          ∑ q ∈ Finset.range n,
            ((V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 0) +
             (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 1) +
             (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 2) +
             (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 3)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            have hs4 : 4 * (n + 1) = 4 * n + 4 := by ring
            rw [hs4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, Finset.sum_range_succ]
            simp only [Nat.add_zero]
            ring
      exact hind 368
    rw [hrhs_mod4, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.sum_add_distrib]
    have hc0 : (∑ q ∈ Finset.range 368, (V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 768) ^ q) =
        ∑ q ∈ Finset.range 368, (V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 0) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have h := h768 q 0; simp only [Nat.mul_zero, pow_zero, mul_one] at h; rw [h]
    have hc1 : (∑ q ∈ Finset.range 368, (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 768) ^ q * 2 ^ 192) =
        ∑ q ∈ Finset.range 368, (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 1) :=
      Finset.sum_congr rfl fun q _ => by
        rw [mul_assoc, show (2 ^ 192 : ℕ) = 2 ^ (192 * 1) by rfl, h768 q 1]
    have hc2 : (∑ q ∈ Finset.range 368, (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 768) ^ q * 2 ^ 384) =
        ∑ q ∈ Finset.range 368, (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 2) :=
      Finset.sum_congr rfl fun q _ => by
        rw [mul_assoc, show (2 ^ 384 : ℕ) = 2 ^ (192 * 2) by rfl, h768 q 2]
    have hc3 : (∑ q ∈ Finset.range 368, (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 768) ^ q * 2 ^ 576) =
        ∑ q ∈ Finset.range 368, (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 3) :=
      Finset.sum_congr rfl fun q _ => by
        rw [mul_assoc, show (2 ^ 576 : ℕ) = 2 ^ (192 * 3) by rfl, h768 q 3]
    rw [hc0, hc1, hc2, hc3]
  rw [hinterleave, hmod, hmask, hbias, nat_and_two_pow_sub_one]
  set uAll := ∑ r ∈ Finset.range 1472, (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r
  have hbias_sum : repLimbMaskStrict 1472 192 (1 <<< 190) =
      ∑ r ∈ Finset.range 1472, 2 ^ 190 * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 190 : ℕ) = 2 ^ 190 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 1472 192 (2 ^ 190) (by decide) (by decide)]
  have hbias_le : repLimbMaskStrict 1472 192 (1 <<< 190) ≤ uAll + 2 ^ (1472 * 192) := by
    rw [hbias_sum]
    exact le_trans (le_of_lt (sum_lt_pow_mul 192 1472 _ (fun _ _ => by decide)))
      (Nat.le_add_left _ _)
  have hmod_z :
      ((((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190)) % 2 ^ (1472 * 192) : ℕ) : ℤ) -
        ∑ r ∈ Finset.range 1472, V r * ((2 ^ 192 : ℕ) : ℤ) ^ r) =
      ((((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190)) % 2 ^ (1472 * 192) : ℕ) : ℤ) -
        ((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ)) +
      ((2 ^ (1472 * 192) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hbias_le, Nat.cast_add]
    have hu_minus_b :
        (uAll : ℤ) - (repLimbMaskStrict 1472 192 (1 <<< 190) : ℤ) =
          ∑ r ∈ Finset.range 1472, V r * ((2 ^ 192 : ℕ) : ℤ) ^ r := by
      dsimp only [uAll]
      rw [hbias_sum]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hv := hV_bd r (Finset.mem_range.mp hr)
      have := neg_abs_le (V r)
      rw [Int.toNat_of_nonneg (by linarith)]
      ring
    linarith
  rw [hmod_z]
  refine dvd_add ?_ (dvd_refl _)
  rw [Int.natCast_mod]
  have := Int.emod_def ((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ)
    ((2 ^ (1472 * 192) : ℕ) : ℤ)
  refine ⟨-(((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) /
    ((2 ^ (1472 * 192) : ℕ) : ℤ)), ?_⟩
  linarith


end

end TruthMines.RealGrothendieckConstant
