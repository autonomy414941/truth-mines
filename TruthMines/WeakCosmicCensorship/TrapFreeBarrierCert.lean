module

public import TruthMines.WeakCosmicCensorship.TrapFreeBarrierPart2

/-!
# Rational Non-Trapping Barrier Certificate — Final Assembly (`(0, ∞)`)
-/

@[expose] public section

open TruthMines.VacuumTrappedSurfaces

namespace TruthMines.WeakCosmicCensorship

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def segRef_10_0 : TfSeg := tfSegChunk10.headD { hasJump := false, tPrevNs := 0, t0Ns := 0, t1Ns := 0, sig100 := 0, is100LoIn := 0, is100HiIn := 0, is100LoOut := 0, is100HiOut := 0, prevW3S := 0, prevPi3S := 0, prevT3S := 0, nextW3S := 0, nextPi3S := 0, nextT3S := 0, rPrevB := 0, rNextB := 0, rCapB := 0, muB := 0, wSqrtB := 0, rhoTubeB := 0, dqBCert := 0, errSBCert := 0, errRh2BCert := 0, sHatBCert := 0, pTHiBCert := 0, pW := [], pPi := [], pT := [], ps := [], ps3 := [], prho := [], prhoInv := [], pq := [] }

lemma e64Ok_10_0 : decide (tfExp64SBounds (segRef_10_0).t0Ns = ((Int.ofNat 93503002459390), (Int.ofNat 93503002534806)) ∧ 0 ≤ (segRef_10_0).t0Ns ∧ (segRef_10_0).t0Ns ≤ (segRef_10_0).t1Ns ∧ (segRef_10_0).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 93503002459390)) = true := by decide +kernel

def utSubNode_169 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf (.split .leaf .leaf))))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf (.split .leaf .leaf)))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf))))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf))))))))

lemma utSub_169_ok : checkSegUTreeWithE64 (segRef_10_0) (Int.ofNat 93503002459390) (Int.ofNat 93503002534806) (Int.negSucc 2) (Int.ofNat 4) utSubNode_169 = true := by decide +kernel

def utSubNode_170 : SegUTree := (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))))))

lemma utSub_170_ok : checkSegUTreeWithE64 (segRef_10_0) (Int.ofNat 93503002459390) (Int.ofNat 93503002534806) (Int.negSucc 0) (Int.ofNat 4) utSubNode_170 = true := by decide +kernel

def utSubNode_171 : SegUTree := .split utSubNode_169 utSubNode_170

lemma utSub_171_ok : checkSegUTreeWithE64 (segRef_10_0) (Int.ofNat 93503002459390) (Int.ofNat 93503002534806) (Int.negSucc 0) (Int.ofNat 2) utSubNode_171 = true := checkSegUTreeWithE64_split utSub_169_ok utSub_170_ok

def utSubNode_172 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))))

lemma utSub_172_ok : checkSegUTreeWithE64 (segRef_10_0) (Int.ofNat 93503002459390) (Int.ofNat 93503002534806) (Int.ofNat 1) (Int.ofNat 2) utSubNode_172 = true := by decide +kernel

def utSubNode_173 : SegUTree := .split utSubNode_171 utSubNode_172

lemma utSub_173_ok : checkSegUTreeWithE64 (segRef_10_0) (Int.ofNat 93503002459390) (Int.ofNat 93503002534806) (Int.ofNat 0) (Int.ofNat 1) utSubNode_173 = true := checkSegUTreeWithE64_split utSub_171_ok utSub_172_ok

lemma segBarOk_10_0 : checkOneSegBarrier segRef_10_0 utSubNode_173 = true := checkOneSegBarrier_of_parts e64Ok_10_0 utSub_173_ok

def segRef_10_1 : TfSeg := (tfSegChunk10.drop 1).headD segRef_10_0

lemma e64Ok_10_1 : decide (tfExp64SBounds (segRef_10_1).t0Ns = ((Int.ofNat 111966172533270), (Int.ofNat 111966172622921)) ∧ 0 ≤ (segRef_10_1).t0Ns ∧ (segRef_10_1).t0Ns ≤ (segRef_10_1).t1Ns ∧ (segRef_10_1).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 111966172533270)) = true := by decide +kernel

def utSubNode_174 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))))

lemma utSub_174_ok : checkSegUTreeWithE64 (segRef_10_1) (Int.ofNat 111966172533270) (Int.ofNat 111966172622921) (Int.negSucc 0) (Int.ofNat 2) utSubNode_174 = true := by decide +kernel

def utSubNode_175 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))))

lemma utSub_175_ok : checkSegUTreeWithE64 (segRef_10_1) (Int.ofNat 111966172533270) (Int.ofNat 111966172622921) (Int.ofNat 1) (Int.ofNat 2) utSubNode_175 = true := by decide +kernel

def utSubNode_176 : SegUTree := .split utSubNode_174 utSubNode_175

lemma utSub_176_ok : checkSegUTreeWithE64 (segRef_10_1) (Int.ofNat 111966172533270) (Int.ofNat 111966172622921) (Int.ofNat 0) (Int.ofNat 1) utSubNode_176 = true := checkSegUTreeWithE64_split utSub_174_ok utSub_175_ok

lemma segBarOk_10_1 : checkOneSegBarrier segRef_10_1 utSubNode_176 = true := checkOneSegBarrier_of_parts e64Ok_10_1 utSub_176_ok

def segRef_10_2 : TfSeg := (tfSegChunk10.drop 2).headD segRef_10_0

lemma e64Ok_10_2 : decide (tfExp64SBounds (segRef_10_2).t0Ns = ((Int.ofNat 128168939032888), (Int.ofNat 128168939134810)) ∧ 0 ≤ (segRef_10_2).t0Ns ∧ (segRef_10_2).t0Ns ≤ (segRef_10_2).t1Ns ∧ (segRef_10_2).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 128168939032888)) = true := by decide +kernel

def utSubNode_177 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf))))))))

lemma utSub_177_ok : checkSegUTreeWithE64 (segRef_10_2) (Int.ofNat 128168939032888) (Int.ofNat 128168939134810) (Int.negSucc 0) (Int.ofNat 2) utSubNode_177 = true := by decide +kernel

def utSubNode_178 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))))

lemma utSub_178_ok : checkSegUTreeWithE64 (segRef_10_2) (Int.ofNat 128168939032888) (Int.ofNat 128168939134810) (Int.ofNat 1) (Int.ofNat 2) utSubNode_178 = true := by decide +kernel

def utSubNode_179 : SegUTree := .split utSubNode_177 utSubNode_178

lemma utSub_179_ok : checkSegUTreeWithE64 (segRef_10_2) (Int.ofNat 128168939032888) (Int.ofNat 128168939134810) (Int.ofNat 0) (Int.ofNat 1) utSubNode_179 = true := checkSegUTreeWithE64_split utSub_177_ok utSub_178_ok

lemma segBarOk_10_2 : checkOneSegBarrier segRef_10_2 utSubNode_179 = true := checkOneSegBarrier_of_parts e64Ok_10_2 utSub_179_ok

def segRef_10_3 : TfSeg := (tfSegChunk10.drop 3).headD segRef_10_0

lemma e64Ok_10_3 : decide (tfExp64SBounds (segRef_10_3).t0Ns = ((Int.ofNat 156973638396153), (Int.ofNat 156973638521088)) ∧ 0 ≤ (segRef_10_3).t0Ns ∧ (segRef_10_3).t0Ns ≤ (segRef_10_3).t1Ns ∧ (segRef_10_3).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 156973638396153)) = true := by decide +kernel

def utSubNode_180 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))) (.split (.split .leaf .leaf) .leaf)))))))

lemma utSub_180_ok : checkSegUTreeWithE64 (segRef_10_3) (Int.ofNat 156973638396153) (Int.ofNat 156973638521088) (Int.negSucc 0) (Int.ofNat 2) utSubNode_180 = true := by decide +kernel

def utSubNode_181 : SegUTree := (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))) (.split (.split .leaf .leaf) .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))))))

lemma utSub_181_ok : checkSegUTreeWithE64 (segRef_10_3) (Int.ofNat 156973638396153) (Int.ofNat 156973638521088) (Int.ofNat 1) (Int.ofNat 2) utSubNode_181 = true := by decide +kernel

def utSubNode_182 : SegUTree := .split utSubNode_180 utSubNode_181

lemma utSub_182_ok : checkSegUTreeWithE64 (segRef_10_3) (Int.ofNat 156973638396153) (Int.ofNat 156973638521088) (Int.ofNat 0) (Int.ofNat 1) utSubNode_182 = true := checkSegUTreeWithE64_split utSub_180_ok utSub_181_ok

lemma segBarOk_10_3 : checkOneSegBarrier segRef_10_3 utSubNode_182 = true := checkOneSegBarrier_of_parts e64Ok_10_3 utSub_182_ok

def segRef_10_4 : TfSeg := (tfSegChunk10.drop 4).headD segRef_10_0

lemma e64Ok_10_4 : decide (tfExp64SBounds (segRef_10_4).t0Ns = ((Int.ofNat 182750963831118), (Int.ofNat 182750963975204)) ∧ 0 ≤ (segRef_10_4).t0Ns ∧ (segRef_10_4).t0Ns ≤ (segRef_10_4).t1Ns ∧ (segRef_10_4).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 182750963831118)) = true := by decide +kernel

def utSubNode_183 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))))

lemma utSub_183_ok : checkSegUTreeWithE64 (segRef_10_4) (Int.ofNat 182750963831118) (Int.ofNat 182750963975204) (Int.negSucc 0) (Int.ofNat 2) utSubNode_183 = true := by decide +kernel

def utSubNode_184 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))))))

lemma utSub_184_ok : checkSegUTreeWithE64 (segRef_10_4) (Int.ofNat 182750963831118) (Int.ofNat 182750963975204) (Int.ofNat 1) (Int.ofNat 2) utSubNode_184 = true := by decide +kernel

def utSubNode_185 : SegUTree := .split utSubNode_183 utSubNode_184

lemma utSub_185_ok : checkSegUTreeWithE64 (segRef_10_4) (Int.ofNat 182750963831118) (Int.ofNat 182750963975204) (Int.ofNat 0) (Int.ofNat 1) utSubNode_185 = true := checkSegUTreeWithE64_split utSub_183_ok utSub_184_ok

lemma segBarOk_10_4 : checkOneSegBarrier segRef_10_4 utSubNode_185 = true := checkOneSegBarrier_of_parts e64Ok_10_4 utSub_185_ok

def tfJumpForChunk10 : List JumpWitness := []

def tfOdeUTreeChunk10 : List SegUTree := [utSubNode_173, utSubNode_176, utSubNode_179, utSubNode_182, utSubNode_185]

lemma checkBarrierChunk10_ok : checkChunkBarriers (Int.ofNat 121) tfSegChunk10 tfOdeUTreeChunk10 tfJumpForChunk10 = some (Int.ofNat 121) := (checkChunkBarriers_cons_nojump (rfl : (segRef_10_0).hasJump = false) segBarOk_10_0 (checkChunkBarriers_cons_nojump (rfl : (segRef_10_1).hasJump = false) segBarOk_10_1 (checkChunkBarriers_cons_nojump (rfl : (segRef_10_2).hasJump = false) segBarOk_10_2 (checkChunkBarriers_cons_nojump (rfl : (segRef_10_3).hasJump = false) segBarOk_10_3 (checkChunkBarriers_cons_nojump (rfl : (segRef_10_4).hasJump = false) segBarOk_10_4 (rfl : checkChunkBarriers (Int.ofNat 121) [] [] [] = some (Int.ofNat 121)))))))

def segRef_11_0 : TfSeg := tfSegChunk11.headD { hasJump := false, tPrevNs := 0, t0Ns := 0, t1Ns := 0, sig100 := 0, is100LoIn := 0, is100HiIn := 0, is100LoOut := 0, is100HiOut := 0, prevW3S := 0, prevPi3S := 0, prevT3S := 0, nextW3S := 0, nextPi3S := 0, nextT3S := 0, rPrevB := 0, rNextB := 0, rCapB := 0, muB := 0, wSqrtB := 0, rhoTubeB := 0, dqBCert := 0, errSBCert := 0, errRh2BCert := 0, sHatBCert := 0, pTHiBCert := 0, pW := [], pPi := [], pT := [], ps := [], ps3 := [], prho := [], prhoInv := [], pq := [] }

lemma e64Ok_11_0 : decide (tfExp64SBounds (segRef_11_0).t0Ns = ((Int.ofNat 229566812074337), (Int.ofNat 229566812259582)) ∧ 0 ≤ (segRef_11_0).t0Ns ∧ (segRef_11_0).t0Ns ≤ (segRef_11_0).t1Ns ∧ (segRef_11_0).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 229566812074337)) = true := by decide +kernel

def utSubNode_186 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))))))

lemma utSub_186_ok : checkSegUTreeWithE64 (segRef_11_0) (Int.ofNat 229566812074337) (Int.ofNat 229566812259582) (Int.ofNat 0) (Int.ofNat 1) utSubNode_186 = true := by decide +kernel

lemma segBarOk_11_0 : checkOneSegBarrier segRef_11_0 utSubNode_186 = true := checkOneSegBarrier_of_parts e64Ok_11_0 utSub_186_ok

def segRef_11_1 : TfSeg := (tfSegChunk11.drop 1).headD segRef_11_0

lemma e64Ok_11_1 : decide (tfExp64SBounds (segRef_11_1).t0Ns = ((Int.ofNat 272393144808800), (Int.ofNat 272393145025884)) ∧ 0 ≤ (segRef_11_1).t0Ns ∧ (segRef_11_1).t0Ns ≤ (segRef_11_1).t1Ns ∧ (segRef_11_1).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 272393144808800)) = true := by decide +kernel

def utSubNode_187 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf))))))) (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))))))

lemma utSub_187_ok : checkSegUTreeWithE64 (segRef_11_1) (Int.ofNat 272393144808800) (Int.ofNat 272393145025884) (Int.ofNat 0) (Int.ofNat 1) utSubNode_187 = true := by decide +kernel

lemma segBarOk_11_1 : checkOneSegBarrier segRef_11_1 utSubNode_187 = true := checkOneSegBarrier_of_parts e64Ok_11_1 utSub_187_ok

def segRef_11_2 : TfSeg := (tfSegChunk11.drop 2).headD segRef_11_0

lemma e64Ok_11_2 : decide (tfExp64SBounds (segRef_11_2).t0Ns = ((Int.ofNat 352068183347509), (Int.ofNat 352068183620647)) ∧ 0 ≤ (segRef_11_2).t0Ns ∧ (segRef_11_2).t0Ns ≤ (segRef_11_2).t1Ns ∧ (segRef_11_2).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 352068183347509)) = true := by decide +kernel

def utSubNode_188 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))))))

lemma utSub_188_ok : checkSegUTreeWithE64 (segRef_11_2) (Int.ofNat 352068183347509) (Int.ofNat 352068183620647) (Int.ofNat 0) (Int.ofNat 1) utSubNode_188 = true := by decide +kernel

lemma segBarOk_11_2 : checkOneSegBarrier segRef_11_2 utSubNode_188 = true := checkOneSegBarrier_of_parts e64Ok_11_2 utSub_188_ok

def segRef_11_3 : TfSeg := (tfSegChunk11.drop 3).headD segRef_11_0

lemma e64Ok_11_3 : decide (tfExp64SBounds (segRef_11_3).t0Ns = ((Int.ofNat 426775749338714), (Int.ofNat 426775749674941)) ∧ 0 ≤ (segRef_11_3).t0Ns ∧ (segRef_11_3).t0Ns ≤ (segRef_11_3).t1Ns ∧ (segRef_11_3).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 426775749338714)) = true := by decide +kernel

def utSubNode_189 : SegUTree := (.split (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) .leaf))) (.split (.split .leaf .leaf) .leaf)) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))))))

lemma utSub_189_ok : checkSegUTreeWithE64 (segRef_11_3) (Int.ofNat 426775749338714) (Int.ofNat 426775749674941) (Int.ofNat 0) (Int.ofNat 1) utSubNode_189 = true := by decide +kernel

lemma segBarOk_11_3 : checkOneSegBarrier segRef_11_3 utSubNode_189 = true := checkOneSegBarrier_of_parts e64Ok_11_3 utSub_189_ok

def segRef_11_4 : TfSeg := (tfSegChunk11.drop 4).headD segRef_11_0

def jwNode_11_4 : JumpWitness := { sLo := (Int.ofNat 2963953637), sHi := (Int.ofNat 2964060429), steps := [((Int.ofNat 793394720), (Int.ofNat 849711010), (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))] }

lemma jwOk_11_4 : checkOneJumpBarrier (Int.ofNat 121) segRef_11_4 jwNode_11_4 = true := by decide +kernel

lemma e64Ok_11_4 : decide (tfExp64SBounds (segRef_11_4).t0Ns = ((Int.ofNat 541783300104199), (Int.ofNat 541783300528004)) ∧ 0 ≤ (segRef_11_4).t0Ns ∧ (segRef_11_4).t0Ns ≤ (segRef_11_4).t1Ns ∧ (segRef_11_4).t1Ns ≤ 10 * tfTDen ∧ 0 < (Int.ofNat 541783300104199)) = true := by decide +kernel

def utSubNode_190 : SegUTree := (.split (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))) (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))))

lemma utSub_190_ok : checkSegUTreeWithE64 (segRef_11_4) (Int.ofNat 541783300104199) (Int.ofNat 541783300528004) (Int.ofNat 0) (Int.ofNat 1) utSubNode_190 = true := by decide +kernel

lemma segBarOk_11_4 : checkOneSegBarrier segRef_11_4 utSubNode_190 = true := checkOneSegBarrier_of_parts e64Ok_11_4 utSub_190_ok

def tfJumpForChunk11 : List JumpWitness := [jwNode_11_4]

def tfOdeUTreeChunk11 : List SegUTree := [utSubNode_186, utSubNode_187, utSubNode_188, utSubNode_189, utSubNode_190]

lemma checkBarrierChunk11_ok : checkChunkBarriers (Int.ofNat 121) tfSegChunk11 tfOdeUTreeChunk11 tfJumpForChunk11 = some (Int.ofNat 122) := (checkChunkBarriers_cons_nojump (rfl : (segRef_11_0).hasJump = false) segBarOk_11_0 (checkChunkBarriers_cons_nojump (rfl : (segRef_11_1).hasJump = false) segBarOk_11_1 (checkChunkBarriers_cons_nojump (rfl : (segRef_11_2).hasJump = false) segBarOk_11_2 (checkChunkBarriers_cons_nojump (rfl : (segRef_11_3).hasJump = false) segBarOk_11_3 (checkChunkBarriers_cons_jump (rfl : (segRef_11_4).hasJump = true) jwOk_11_4 segBarOk_11_4 (rfl : checkChunkBarriers (Int.ofNat 122) [] [] [] = some (Int.ofNat 122)))))))

def tfJumpForChunk12 : List JumpWitness := [
  { sLo := (Int.ofNat 3142311257), sHi := (Int.ofNat 3142442305), steps := [((Int.ofNat 746431768), (Int.ofNat 806051137), (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))] },
  { sLo := (Int.ofNat 3308272542), sHi := (Int.ofNat 3308430224), steps := [((Int.ofNat 714586723), (Int.ofNat 776669748), (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))] }
]

def tfOdeUTreeChunk12 : List SegUTree := [
  (.split (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))))),
  (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))),
  (.split (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))) (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))),
  (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))),
  (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))
]

lemma checkBarrierChunk12_ok : checkChunkBarriers (Int.ofNat 122) tfSegChunk12 tfOdeUTreeChunk12 tfJumpForChunk12 = some (Int.ofNat 124) := by decide +kernel

def tfJumpForChunk13 : List JumpWitness := [
  { sLo := (Int.ofNat 3460572739), sHi := (Int.ofNat 3460759152), steps := [((Int.ofNat 691120684), (Int.ofNat 755150889), (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))] }
]

def tfOdeUTreeChunk13 : List SegUTree := [
  (.split (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))),
  (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))),
  (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))),
  (.split (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))) (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
]

lemma checkBarrierChunk13_ok : checkChunkBarriers (Int.ofNat 124) tfSegChunk13 tfOdeUTreeChunk13 tfJumpForChunk13 = some (Int.ofNat 125) := by decide +kernel

def tfJumpForChunk14 : List JumpWitness := [
  { sLo := (Int.ofNat 3597963574), sHi := (Int.ofNat 3598180332), steps := [((Int.ofNat 672330438), (Int.ofNat 738008318), (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf)))] },
  { sLo := (Int.ofNat 3719694885), sHi := (Int.ofNat 3719942996), steps := [((Int.ofNat 656496915), (Int.ofNat 723628788), (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk14 : List SegUTree := [
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))),
  (.box (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split .leaf .leaf) (.split .leaf .leaf)))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
]

lemma checkBarrierChunk14_ok : checkChunkBarriers (Int.ofNat 125) tfSegChunk14 tfOdeUTreeChunk14 tfJumpForChunk14 = some (Int.ofNat 127) := by decide +kernel

def tfJumpForChunk15 : List JumpWitness := [
  { sLo := (Int.ofNat 3825675595), sHi := (Int.ofNat 3825955324), steps := [((Int.ofNat 642768217), (Int.ofNat 711212067), (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk15 : List SegUTree := [
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf)))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
]

lemma checkBarrierChunk15_ok : checkChunkBarriers (Int.ofNat 127) tfSegChunk15 tfOdeUTreeChunk15 tfJumpForChunk15 = some (Int.ofNat 128) := by decide +kernel

def tfJumpForChunk16 : List JumpWitness := [
  { sLo := (Int.ofNat 3916431088), sHi := (Int.ofNat 3916742050), steps := [((Int.ofNat 630624807), (Int.ofNat 700270589), (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk16 : List SegUTree := [
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split (.split .leaf .leaf) .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))
]

lemma checkBarrierChunk16_ok : checkChunkBarriers (Int.ofNat 128) tfSegChunk16 tfOdeUTreeChunk16 tfJumpForChunk16 = some (Int.ofNat 129) := by decide +kernel

def tfJumpForChunk17 : List JumpWitness := [
  { sLo := (Int.ofNat 3992969151), sHi := (Int.ofNat 3993310234), steps := [((Int.ofNat 619696065), (Int.ofNat 690457841), (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))] },
  { sLo := (Int.ofNat 4056618892), sHi := (Int.ofNat 4056988158), steps := [((Int.ofNat 609701026), (Int.ofNat 681512272), (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk17 : List SegUTree := [
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))
]

lemma checkBarrierChunk17_ok : checkChunkBarriers (Int.ofNat 129) tfSegChunk17 tfOdeUTreeChunk17 tfJumpForChunk17 = some (Int.ofNat 131) := by decide +kernel

def tfJumpForChunk18 : List JumpWitness := [
  { sLo := (Int.ofNat 4108877500), sHi := (Int.ofNat 4109272644), steps := [((Int.ofNat 600423049), (Int.ofNat 673233575), (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk18 : List SegUTree := [
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))
]

lemma checkBarrierChunk18_ok : checkChunkBarriers (Int.ofNat 131) tfSegChunk18 tfOdeUTreeChunk18 tfJumpForChunk18 = some (Int.ofNat 132) := by decide +kernel

def tfJumpForChunk19 : List JumpWitness := [
  { sLo := (Int.ofNat 4151283792), sHi := (Int.ofNat 4151702158), steps := [((Int.ofNat 591694947), (Int.ofNat 665467874), (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk19 : List SegUTree := [
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))
]

lemma checkBarrierChunk19_ok : checkChunkBarriers (Int.ofNat 132) tfSegChunk19 tfOdeUTreeChunk19 tfJumpForChunk19 = some (Int.ofNat 133) := by decide +kernel

def tfJumpForChunk20 : List JumpWitness := [
  { sLo := (Int.ofNat 4185324614), sHi := (Int.ofNat 4185763444), steps := [((Int.ofNat 583387925), (Int.ofNat 658097314), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk20 : List SegUTree := [
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf))),
  (.box (.split (.split .leaf (.split .leaf .leaf)) (.split .leaf .leaf)))
]

lemma checkBarrierChunk20_ok : checkChunkBarriers (Int.ofNat 133) tfSegChunk20 tfOdeUTreeChunk20 tfJumpForChunk20 = some (Int.ofNat 134) := by decide +kernel

def tfJumpForChunk21 : List JumpWitness := [
  { sLo := (Int.ofNat 4212373823), sHi := (Int.ofNat 4212830413), steps := [((Int.ofNat 575403198), (Int.ofNat 651032043), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] },
  { sLo := (Int.ofNat 4233658633), sHi := (Int.ofNat 4234130519), steps := [((Int.ofNat 567665345), (Int.ofNat 644203931), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk21 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk21_ok : checkChunkBarriers (Int.ofNat 134) tfSegChunk21 tfOdeUTreeChunk21 tfJumpForChunk21 = some (Int.ofNat 136) := by decide +kernel

def tfJumpForChunk22 : List JumpWitness := [
  { sLo := (Int.ofNat 4250246832), sHi := (Int.ofNat 4250731858), steps := [((Int.ofNat 560117194), (Int.ofNat 637561672), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk22 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk22_ok : checkChunkBarriers (Int.ofNat 136) tfSegChunk22 tfOdeUTreeChunk22 tfJumpForChunk22 = some (Int.ofNat 137) := by decide +kernel

def tfJumpForChunk23 : List JumpWitness := [
  { sLo := (Int.ofNat 4263048266), sHi := (Int.ofNat 4263544653), steps := [((Int.ofNat 552715646), (Int.ofNat 631066894), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk23 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk23_ok : checkChunkBarriers (Int.ofNat 137) tfSegChunk23 tfOdeUTreeChunk23 tfJumpForChunk23 = some (Int.ofNat 138) := by decide +kernel

def tfJumpForChunk24 : List JumpWitness := [
  { sLo := (Int.ofNat 4272825247), sHi := (Int.ofNat 4273331597), steps := [((Int.ofNat 545428477), (Int.ofNat 624691158), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk24 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk24_ok : checkChunkBarriers (Int.ofNat 138) tfSegChunk24 tfOdeUTreeChunk24 tfJumpForChunk24 = some (Int.ofNat 139) := by decide +kernel

def tfJumpForChunk25 : List JumpWitness := [
  { sLo := (Int.ofNat 4280207750), sHi := (Int.ofNat 4280722891), steps := [((Int.ofNat 538231855), (Int.ofNat 618413512), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk25 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk25_ok : checkChunkBarriers (Int.ofNat 139) tfSegChunk25 tfOdeUTreeChunk25 tfJumpForChunk25 = some (Int.ofNat 140) := by decide +kernel

def tfJumpForChunk26 : List JumpWitness := [
  { sLo := (Int.ofNat 4285710179), sHi := (Int.ofNat 4286233464), steps := [((Int.ofNat 531108102), (Int.ofNat 612218835), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk26 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk26_ok : checkChunkBarriers (Int.ofNat 140) tfSegChunk26 tfOdeUTreeChunk26 tfJumpForChunk26 = some (Int.ofNat 141) := by decide +kernel

def tfJumpForChunk27 : List JumpWitness := [
  { sLo := (Int.ofNat 4289748612), sHi := (Int.ofNat 4290279717), steps := [((Int.ofNat 524044399), (Int.ofNat 606096226), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk27 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk27_ok : checkChunkBarriers (Int.ofNat 141) tfSegChunk27 tfOdeUTreeChunk27 tfJumpForChunk27 = some (Int.ofNat 142) := by decide +kernel

def tfJumpForChunk28 : List JumpWitness := [
  { sLo := (Int.ofNat 4292656637), sHi := (Int.ofNat 4293195503), steps := [((Int.ofNat 517031472), (Int.ofNat 600037947), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk28 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk28_ok : checkChunkBarriers (Int.ofNat 142) tfSegChunk28 tfOdeUTreeChunk28 tfJumpForChunk28 = some (Int.ofNat 143) := by decide +kernel

def tfJumpForChunk29 : List JumpWitness := [
  { sLo := (Int.ofNat 4294699602), sHi := (Int.ofNat 4295246415), steps := [((Int.ofNat 510062709), (Int.ofNat 594038630), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk29 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk29_ok : checkChunkBarriers (Int.ofNat 143) tfSegChunk29 tfOdeUTreeChunk29 tfJumpForChunk29 = some (Int.ofNat 144) := by decide +kernel

def tfJumpForChunk30 : List JumpWitness := [
  { sLo := (Int.ofNat 4296087024), sHi := (Int.ofNat 4296642216), steps := [((Int.ofNat 503133385), (Int.ofNat 588094582), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk30 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk30_ok : checkChunkBarriers (Int.ofNat 144) tfSegChunk30 tfOdeUTreeChunk30 tfJumpForChunk30 = some (Int.ofNat 145) := by decide +kernel

def tfJumpForChunk31 : List JumpWitness := [
  { sLo := (Int.ofNat 4296983193), sHi := (Int.ofNat 4297547381), steps := [((Int.ofNat 496240210), (Int.ofNat 582203365), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk31 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk31_ok : checkChunkBarriers (Int.ofNat 145) tfSegChunk31 tfOdeUTreeChunk31 tfJumpForChunk31 = some (Int.ofNat 146) := by decide +kernel

def tfJumpForChunk32 : List JumpWitness := [
  { sLo := (Int.ofNat 4297516012), sHi := (Int.ofNat 4298089982), steps := [((Int.ofNat 489380872), (Int.ofNat 576363387), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk32 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk32_ok : checkChunkBarriers (Int.ofNat 146) tfSegChunk32 tfOdeUTreeChunk32 tfJumpForChunk32 = some (Int.ofNat 147) := by decide +kernel

def tfJumpForChunk33 : List JumpWitness := [
  { sLo := (Int.ofNat 4297784270), sHi := (Int.ofNat 4298369077), steps := [((Int.ofNat 482545746), (Int.ofNat 570580506), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk33 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk33_ok : checkChunkBarriers (Int.ofNat 147) tfSegChunk33 tfOdeUTreeChunk33 tfJumpForChunk33 = some (Int.ofNat 148) := by decide +kernel

def tfJumpForChunk34 : List JumpWitness := [
  { sLo := (Int.ofNat 4297863666), sHi := (Int.ofNat 4298460688), steps := [((Int.ofNat 475734694), (Int.ofNat 564853086), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk34 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk34_ok : checkChunkBarriers (Int.ofNat 148) tfSegChunk34 tfOdeUTreeChunk34 tfJumpForChunk34 = some (Int.ofNat 149) := by decide +kernel

def tfJumpForChunk35 : List JumpWitness := [
  { sLo := (Int.ofNat 4297811760), sHi := (Int.ofNat 4298422593), steps := [((Int.ofNat 468952628), (Int.ofNat 559176001), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk35 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk35_ok : checkChunkBarriers (Int.ofNat 149) tfSegChunk35 tfOdeUTreeChunk35 tfJumpForChunk35 = some (Int.ofNat 150) := by decide +kernel

def tfJumpForChunk36 : List JumpWitness := [
  { sLo := (Int.ofNat 4297671954), sHi := (Int.ofNat 4298298211), steps := [((Int.ofNat 462198753), (Int.ofNat 553549184), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk36 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk36_ok : checkChunkBarriers (Int.ofNat 150) tfSegChunk36 tfOdeUTreeChunk36 tfJumpForChunk36 = some (Int.ofNat 151) := by decide +kernel

def tfJumpForChunk37 : List JumpWitness := [
  { sLo := (Int.ofNat 4297476314), sHi := (Int.ofNat 4298120076), steps := [((Int.ofNat 455472173), (Int.ofNat 547972877), (.split (.split .leaf .leaf) (.split .leaf .leaf)))] }
]

def tfOdeUTreeChunk37 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk37_ok : checkChunkBarriers (Int.ofNat 151) tfSegChunk37 tfOdeUTreeChunk37 tfJumpForChunk37 = some (Int.ofNat 152) := by decide +kernel

def tfJumpForChunk38 : List JumpWitness := []

def tfOdeUTreeChunk38 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk38_ok : checkChunkBarriers (Int.ofNat 152) tfSegChunk38 tfOdeUTreeChunk38 tfJumpForChunk38 = some (Int.ofNat 152) := by decide +kernel

def tfJumpForChunk39 : List JumpWitness := []

def tfOdeUTreeChunk39 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk39_ok : checkChunkBarriers (Int.ofNat 152) tfSegChunk39 tfOdeUTreeChunk39 tfJumpForChunk39 = some (Int.ofNat 152) := by decide +kernel

def tfJumpForChunk40 : List JumpWitness := []

def tfOdeUTreeChunk40 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk40_ok : checkChunkBarriers (Int.ofNat 152) tfSegChunk40 tfOdeUTreeChunk40 tfJumpForChunk40 = some (Int.ofNat 152) := by decide +kernel

def tfJumpForChunk41 : List JumpWitness := []

def tfOdeUTreeChunk41 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk41_ok : checkChunkBarriers (Int.ofNat 152) tfSegChunk41 tfOdeUTreeChunk41 tfJumpForChunk41 = some (Int.ofNat 152) := by decide +kernel

def tfJumpForChunk42 : List JumpWitness := []

def tfOdeUTreeChunk42 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk42_ok : checkChunkBarriers (Int.ofNat 152) tfSegChunk42 tfOdeUTreeChunk42 tfJumpForChunk42 = some (Int.ofNat 152) := by decide +kernel

def tfJumpForChunk43 : List JumpWitness := []

def tfOdeUTreeChunk43 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf))),
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk43_ok : checkChunkBarriers (Int.ofNat 152) tfSegChunk43 tfOdeUTreeChunk43 tfJumpForChunk43 = some (Int.ofNat 152) := by decide +kernel

def tfJumpForChunk44 : List JumpWitness := []

def tfOdeUTreeChunk44 : List SegUTree := [
  (.box (.split (.split .leaf .leaf) (.split .leaf .leaf)))
]

lemma checkBarrierChunk44_ok : checkChunkBarriers (Int.ofNat 152) tfSegChunk44 tfOdeUTreeChunk44 tfJumpForChunk44 = some (Int.ofNat 152) := by decide +kernel

def tfJumpWitnesses : List JumpWitness :=
  (tfJumpForChunk0 ++ (tfJumpForChunk1 ++ (tfJumpForChunk2 ++ (tfJumpForChunk3 ++ (tfJumpForChunk4 ++ (tfJumpForChunk5 ++ (tfJumpForChunk6 ++ (tfJumpForChunk7 ++ (tfJumpForChunk8 ++ (tfJumpForChunk9 ++ (tfJumpForChunk10 ++ (tfJumpForChunk11 ++ (tfJumpForChunk12 ++ (tfJumpForChunk13 ++ (tfJumpForChunk14 ++ (tfJumpForChunk15 ++ (tfJumpForChunk16 ++ (tfJumpForChunk17 ++ (tfJumpForChunk18 ++ (tfJumpForChunk19 ++ (tfJumpForChunk20 ++ (tfJumpForChunk21 ++ (tfJumpForChunk22 ++ (tfJumpForChunk23 ++ (tfJumpForChunk24 ++ (tfJumpForChunk25 ++ (tfJumpForChunk26 ++ (tfJumpForChunk27 ++ (tfJumpForChunk28 ++ (tfJumpForChunk29 ++ (tfJumpForChunk30 ++ (tfJumpForChunk31 ++ (tfJumpForChunk32 ++ (tfJumpForChunk33 ++ (tfJumpForChunk34 ++ (tfJumpForChunk35 ++ (tfJumpForChunk36 ++ (tfJumpForChunk37 ++ (tfJumpForChunk38 ++ (tfJumpForChunk39 ++ (tfJumpForChunk40 ++ (tfJumpForChunk41 ++ (tfJumpForChunk42 ++ (tfJumpForChunk43 ++ tfJumpForChunk44))))))))))))))))))))))))))))))))))))))))))))

def allTfOdeUTrees : List SegUTree :=
  (tfOdeUTreeChunk0 ++ (tfOdeUTreeChunk1 ++ (tfOdeUTreeChunk2 ++ (tfOdeUTreeChunk3 ++ (tfOdeUTreeChunk4 ++ (tfOdeUTreeChunk5 ++ (tfOdeUTreeChunk6 ++ (tfOdeUTreeChunk7 ++ (tfOdeUTreeChunk8 ++ (tfOdeUTreeChunk9 ++ (tfOdeUTreeChunk10 ++ (tfOdeUTreeChunk11 ++ (tfOdeUTreeChunk12 ++ (tfOdeUTreeChunk13 ++ (tfOdeUTreeChunk14 ++ (tfOdeUTreeChunk15 ++ (tfOdeUTreeChunk16 ++ (tfOdeUTreeChunk17 ++ (tfOdeUTreeChunk18 ++ (tfOdeUTreeChunk19 ++ (tfOdeUTreeChunk20 ++ (tfOdeUTreeChunk21 ++ (tfOdeUTreeChunk22 ++ (tfOdeUTreeChunk23 ++ (tfOdeUTreeChunk24 ++ (tfOdeUTreeChunk25 ++ (tfOdeUTreeChunk26 ++ (tfOdeUTreeChunk27 ++ (tfOdeUTreeChunk28 ++ (tfOdeUTreeChunk29 ++ (tfOdeUTreeChunk30 ++ (tfOdeUTreeChunk31 ++ (tfOdeUTreeChunk32 ++ (tfOdeUTreeChunk33 ++ (tfOdeUTreeChunk34 ++ (tfOdeUTreeChunk35 ++ (tfOdeUTreeChunk36 ++ (tfOdeUTreeChunk37 ++ (tfOdeUTreeChunk38 ++ (tfOdeUTreeChunk39 ++ (tfOdeUTreeChunk40 ++ (tfOdeUTreeChunk41 ++ (tfOdeUTreeChunk42 ++ (tfOdeUTreeChunk43 ++ tfOdeUTreeChunk44))))))))))))))))))))))))))))))))))))))))))))

lemma checkAllChunkBarriers_eq_some : checkChunkBarriers 0 allTfSegs allTfOdeUTrees tfJumpWitnesses = some (Int.ofNat 152) :=
  (checkChunkBarriers_append checkBarrierChunk0_ok (checkChunkBarriers_append checkBarrierChunk1_ok (checkChunkBarriers_append checkBarrierChunk2_ok (checkChunkBarriers_append checkBarrierChunk3_ok (checkChunkBarriers_append checkBarrierChunk4_ok (checkChunkBarriers_append checkBarrierChunk5_ok (checkChunkBarriers_append checkBarrierChunk6_ok (checkChunkBarriers_append checkBarrierChunk7_ok (checkChunkBarriers_append checkBarrierChunk8_ok (checkChunkBarriers_append checkBarrierChunk9_ok (checkChunkBarriers_append checkBarrierChunk10_ok (checkChunkBarriers_append checkBarrierChunk11_ok (checkChunkBarriers_append checkBarrierChunk12_ok (checkChunkBarriers_append checkBarrierChunk13_ok (checkChunkBarriers_append checkBarrierChunk14_ok (checkChunkBarriers_append checkBarrierChunk15_ok (checkChunkBarriers_append checkBarrierChunk16_ok (checkChunkBarriers_append checkBarrierChunk17_ok (checkChunkBarriers_append checkBarrierChunk18_ok (checkChunkBarriers_append checkBarrierChunk19_ok (checkChunkBarriers_append checkBarrierChunk20_ok (checkChunkBarriers_append checkBarrierChunk21_ok (checkChunkBarriers_append checkBarrierChunk22_ok (checkChunkBarriers_append checkBarrierChunk23_ok (checkChunkBarriers_append checkBarrierChunk24_ok (checkChunkBarriers_append checkBarrierChunk25_ok (checkChunkBarriers_append checkBarrierChunk26_ok (checkChunkBarriers_append checkBarrierChunk27_ok (checkChunkBarriers_append checkBarrierChunk28_ok (checkChunkBarriers_append checkBarrierChunk29_ok (checkChunkBarriers_append checkBarrierChunk30_ok (checkChunkBarriers_append checkBarrierChunk31_ok (checkChunkBarriers_append checkBarrierChunk32_ok (checkChunkBarriers_append checkBarrierChunk33_ok (checkChunkBarriers_append checkBarrierChunk34_ok (checkChunkBarriers_append checkBarrierChunk35_ok (checkChunkBarriers_append checkBarrierChunk36_ok (checkChunkBarriers_append checkBarrierChunk37_ok (checkChunkBarriers_append checkBarrierChunk38_ok (checkChunkBarriers_append checkBarrierChunk39_ok (checkChunkBarriers_append checkBarrierChunk40_ok (checkChunkBarriers_append checkBarrierChunk41_ok (checkChunkBarriers_append checkBarrierChunk42_ok (checkChunkBarriers_append checkBarrierChunk43_ok checkBarrierChunk44_ok))))))))))))))))))))))))))))))))))))))))))))

end TruthMines.WeakCosmicCensorship
