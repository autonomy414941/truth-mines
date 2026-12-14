module

public import TruthMines.TsallisMutualInformation.NearOneBase3
public import TruthMines.TsallisMutualInformation.NearOneCSCert0
public import TruthMines.TsallisMutualInformation.NearOneCSCert1
public import TruthMines.TsallisMutualInformation.NearOneCSCert2
public import TruthMines.TsallisMutualInformation.NearOneCSCert3
public import TruthMines.TsallisMutualInformation.NearOneCSCert4
public import TruthMines.TsallisMutualInformation.NearOneCSCert5
public import TruthMines.TsallisMutualInformation.NearOneCSCert6
public import TruthMines.TsallisMutualInformation.NearOneCSCert7

/-!
# Unconditional 12-Band 2D Cauchy–Schwarz Polynomial Step (`GmCSStepBand`) on `|ρ| ∈ [24/25, 1)`

Discharges `GmCSStepBand (nearOneBand k)` across all 12 sub-bands `k : Fin 12` (`NearOne.lean`),
completing both polynomial profile obligations (`GmBase3NearOne` and `GmCSStepBand`) of the
YTable-free geometric-mean near-one engine:

1. **Analytic Small-Step Regime (`0 < x ≤ nearOnePolyProfile m / 10`)**:
   Uses exact even polynomial divided differences (`nearOneEvenByV`, certified across 192 subintervals
   of `u = m² ∈ [0, 1]`) to prove `(S(m + x) + S(m - x)) / 2 ≥ (1 - 4/5 r²) S(m)` for
   `r = x / S(m) ∈ (0, 1/10]`, then certifies the symmetric witness `t₁ = t₂ = 1 - (133/100) r²`
   across all `12 × 16` band/radius subintervals after factoring out `r²` analytically.
2. **Adaptive 2D Jet Bisection Regime (`(h, θ) ∈ (0, 1] × [1/10, 1]`)**:
   Verifies the 12 bisection trees `nearOneCSTree 0 .. nearOneCSTree 11` (`14,553` leaves total)
   via `decide +kernel` using 2nd-order `u`-factored Horner jets (`shJet2UA`) and `bcap` / small-`x`
   pruning.
3. **Streamlined High-Correlation Assembly**:
   Exports `tsallisMI_near_one_24_25_to_1_of_twoPt` and
   `tsallisMI_high_correlation_5_7_to_1_of_pair_and_twoPt` with `GmBase3NearOne` and
   `GmCSStepBand` unconditionally discharged.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BernsteinClosure
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Interval64
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert
open TruthMines.TsallisMutualInformation.HighCorrelation

universe u

/-! ## 1. Lower Bound `1 ≤ nearOnePhat m` and `1 + m ≤ nearOnePolyProfile m` on `(-1, 0]` -/

def nearOnePhatTailPoly : List (List Int) :=
  [[205940967, 263733060, -1448740511, 7618971041,
    -20492673192, 31055943839, -24640713231, 8138614282]]

theorem certNearOnePhatGeOne : checkPT 7 0 nearOnePhatTailPoly 0 1 0 0 .leaf = true := by
  decide +kernel

theorem one_le_nearOnePhat {m : ℝ} (hm : |m| ≤ 1) : 1 ≤ nearOnePhat m := by
  have hu0 : 0 ≤ m ^ 2 := sq_nonneg m
  have hu1 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have hpt := checkPT_sound certNearOnePhatGeOne hu0 hu1 le_rfl zero_le_one
  have harg1 : ((0 : ℤ) : ℝ) + (1 : ℤ) * m ^ 2 = m ^ 2 := by push_cast; ring
  have harg2 : (0 : ℝ) * (((0 : ℤ) : ℝ) + (0 : ℤ) * m ^ 2) = 0 := by push_cast; ring
  rw [harg1, harg2] at hpt
  have hid : m ^ 2 * evalQ nearOnePhatTailPoly (m ^ 2) 0 =
      (10 : ℝ) ^ 9 * (nearOnePhat m - 1) := by
    simp only [nearOnePhatTailPoly, nearOnePhat, nearOneCoefs,
      evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
    norm_num; ring
  have hnn : 0 ≤ m ^ 2 * evalQ nearOnePhatTailPoly (m ^ 2) 0 := mul_nonneg hu0 hpt.le
  rw [hid] at hnn
  have hsub : 0 ≤ nearOnePhat m - 1 := nonneg_of_mul_nonneg_right hnn (by positivity)
  linarith

theorem one_add_le_nearOnePolyProfile {m : ℝ} (hm_gt : -1 < m) (hm_le : m ≤ 0) :
    1 + m ≤ nearOnePolyProfile m := by
  have hm_abs : |m| ≤ 1 := abs_le.mpr ⟨hm_gt.le, by linarith⟩
  have hphat : 1 ≤ nearOnePhat m := one_le_nearOnePhat hm_abs
  have h1m : 1 ≤ 1 - m := by linarith
  have hprod : 1 ≤ (1 - m) * nearOnePhat m := by nlinarith
  have hrew : nearOnePolyProfile m = (1 + m) * ((1 - m) * nearOnePhat m) := by
    unfold nearOnePolyProfile; ring
  rw [hrew]
  nlinarith

theorem nearOnePolyProfile_pos {m : ℝ} (hm : |m| < 1) : 0 < nearOnePolyProfile m := by
  unfold nearOnePolyProfile
  have hm2 : m ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg m]
  exact mul_pos (by linarith) (nearOnePhat_pos hm.le)

theorem certSmallXBand (k : Fin 12) : checkSmallXBand k = true := by
  fin_cases k
  · exact certSmallXBand0
  · exact certSmallXBand1
  · exact certSmallXBand2
  · exact certSmallXBand3
  · exact certSmallXBand4
  · exact certSmallXBand5
  · exact certSmallXBand6
  · exact certSmallXBand7
  · exact certSmallXBand8
  · exact certSmallXBand9
  · exact certSmallXBand10
  · exact certSmallXBand11

theorem certCSTree (k : Fin 12) :
    checkCSTree (csBandPreA ivArith k) (nearOneCSTree k) 0 1 1 1 10 10 = true := by
  fin_cases k
  · exact certCSTree0
  · exact certCSTree1
  · exact certCSTree2
  · exact certCSTree3
  · exact certCSTree4
  · exact certCSTree5
  · exact certCSTree6
  · exact certCSTree7
  · exact certCSTree8
  · exact certCSTree9
  · exact certCSTree10
  · exact certCSTree11

/-! ## 4. Relational Parametricity (`ArithRel`) -/

section Rel

variable {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}

structure CSBandPreRel (R : α → β → Prop) (a : CSBandPre α) (b : CSBandPre β) : Prop where
  sLo : R a.sLo b.sLo
  sHi : R a.sHi b.sHi
  al  : R a.al b.al
  mu  : R a.mu b.mu
  lam : R a.lam b.lam

private lemma sGmA_rel (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') :
    R (sGmA A d) (sGmA B d') :=
  h.mul (h.ofInt 2) (h.sub (h.add (h.sqrt hd) (h.sqrt (h.sub (h.ofInt 1) hd))) (h.ofInt 1))

private lemma csBandPreA_rel (h : ArithRel A B R) (k : Fin 12) :
    CSBandPreRel R (csBandPreA A k) (csBandPreA B k) := by
  unfold csBandPreA
  exact ⟨sGmA_rel h (h.ofRat _ _), sGmA_rel h (h.ofRat _ _),
    h.ofRat _ _, h.ofRat _ _, h.ofRat _ _⟩

private lemma poly1Jet2A_rel (h : ArithRel A B R) {U u0 : α} {U' u0' : β}
    (hU : R U U') (hu0 : R u0 u0') :
    ∀ cs : List Int,
      let p := poly1Jet2A A cs U u0
      let q := poly1Jet2A B cs U' u0'
      R p.1 q.1 ∧ R p.2.1 q.2.1 ∧ R p.2.2 q.2.2
  | [] => ⟨h.ofInt 0, h.ofInt 0, h.ofInt 0⟩
  | c :: rest =>
      let ⟨hr0, hr1, hr2⟩ := poly1Jet2A_rel h hU hu0 rest
      ⟨h.add (h.ofRat c 1000000000) (h.mul hu0 hr0),
       h.add hr0 (h.mul hu0 hr1),
       h.add hr1 (h.mul hU hr2)⟩

private lemma poly1EvalJetA_rel (h : ArithRel A B R) (cs : List Int)
    {U u0 : α} {U' u0' : β} (hU : R U U') (hu0 : R u0 u0') :
    R (poly1EvalJetA A cs U u0) (poly1EvalJetA B cs U' u0') := by
  unfold poly1EvalJetA
  obtain ⟨h0, h1, h2⟩ := poly1Jet2A_rel h hU hu0 cs
  have hdu := h.sub hU hu0
  exact h.add h0 (h.mul hdu (h.add h1 (h.mul hdu h2)))

private lemma foldr_evalJet_rel (h : ArithRel A B R)
    {U u0 V : α} {U' u0' V' : β} (hU : R U U') (hu0 : R u0 u0') (hV : R V V') :
    ∀ rows : List (List Int),
      R (rows.foldr (fun row acc => A.add (poly1EvalJetA A row U u0) (A.mul V acc)) (A.ofInt 0))
        (rows.foldr (fun row acc => B.add (poly1EvalJetA B row U' u0') (B.mul V' acc)) (B.ofInt 0))
  | [] => h.ofInt 0
  | row :: rest =>
      h.add (poly1EvalJetA_rel h row hU hu0) (h.mul hV (foldr_evalJet_rel h hU hu0 hV rest))

private lemma smallXCurvA_rel (h : ArithRel A B R)
    {U u0 W : α} {U' u0' W' : β} (hU : R U U') (hu0 : R u0 u0') (hW : R W W') :
    R (smallXCurvA A U u0 W) (smallXCurvA B U' u0' W') := by
  unfold smallXCurvA
  have hdu := h.sub hU hu0
  obtain ⟨hs0, hs1, hs2⟩ := poly1Jet2A_rel h hU hu0 nearOneSList
  have hsu := h.add hs0 (h.mul hdu (h.add hs1 (h.mul hdu hs2)))
  have hV := h.mul hW (h.sq hsu)
  obtain ⟨he0, he1, he2⟩ := poly1Jet2A_rel h hU hu0 (nearOneEvenByV.headD [])
  have htail := foldr_evalJet_rel h hU hu0 hV (nearOneEvenByV.drop 1)
  have hds := h.add hs1 (h.mul hdu hs2)
  have hprod0 := h.add (h.mul he0 hs0)
    (h.add (h.mul hdu (h.add (h.mul he0 hs1) (h.mul he1 hs0)))
      (h.mul (h.sq hdu) (h.add (h.add (h.mul he0 hs2) (h.mul he2 hsu)) (h.mul he1 hds))))
  exact h.add (h.ofRat 4 5) (h.add hprod0 (h.mul hsu (h.mul hV htail)))

private lemma csC0A_rel (h : ArithRel A B R)
    {mu lam t : α} {mu' lam' t' : β} (hmu : R mu mu') (hlam : R lam lam') (ht : R t t') :
    R (csC0A A mu lam t) (csC0A B mu' lam' t') :=
  h.mul (h.sqrt (h.div hmu hlam)) (h.sqrt (h.sub (h.ofInt 1) (h.sq ht)))

private lemma csC1A_rel (h : ArithRel A B R)
    {al mu lam t s : α} {al' mu' lam' t' s' : β}
    (hal : R al al') (hmu : R mu mu') (hlam : R lam lam') (ht : R t t') (hs : R s s') :
    R (csC1A A al mu lam t s) (csC1A B al' mu' lam' t' s') :=
  h.sub
    (h.sub (h.ofRat 1 2) (h.div (h.mul hal (h.sub (h.ofInt 1) ht)) (h.mul (h.ofInt 2) hlam)))
    (h.mul (h.div hs (h.ofRat 2688 1000)) (csC0A_rel h hmu hlam ht))

private lemma csC2A_rel (h : ArithRel A B R)
    {al mu lam t s : α} {al' mu' lam' t' s' : β}
    (hal : R al al') (hmu : R mu mu') (hlam : R lam lam') (ht : R t t') (hs : R s s') :
    R (csC2A A al mu lam t s) (csC2A B al' mu' lam' t' s') :=
  h.add
    (h.sub (h.ofRat 1 2)
      (h.div (h.mul (h.sub (h.ofInt 1) hal) (h.sub (h.ofInt 1) ht)) (h.mul (h.ofInt 2) hlam)))
    (h.mul (h.div hs (h.ofRat 2688 1000)) (csC0A_rel h hmu hlam ht))

private lemma smallXPhiSA_rel (h : ArithRel A B R)
    {al lam r r2 gamma s : α} {al' lam' r' r2' gamma' s' : β}
    (hal : R al al') (hlam : R lam lam') (hr : R r r') (hr2 : R r2 r2')
    (hg : R gamma gamma') (hs : R s s') :
    R (smallXPhiSA A al lam r r2 gamma s) (smallXPhiSA B al' lam' r' r2' gamma' s') := by
  unfold smallXPhiSA
  have hbeta := h.ofRat 133 100
  have hbol := h.div hbeta hlam
  have hhbol := h.div hbeta (h.mul (h.ofInt 2) hlam)
  have hdAvg := h.mul (h.sub (h.mul (h.ofInt 2) hal) (h.ofInt 1)) hhbol
  have hks := h.div hs (h.ofRat 1344 1000)
  have hdiff := h.add (h.mul hdAvg hr) (h.mul hks hg)
  have hQs := h.add (h.sub hbol (h.mul (h.sq hhbol) hr2)) (h.sq hdiff)
  have hfac := h.sub (h.ofInt 1) (h.mul (h.ofRat 4 5) hr2)
  exact h.sub
    (h.sub
      (h.add (h.sub (h.mul (h.ofInt 2) hg) (h.ofRat 8 5)) (h.mul (h.ofRat 16 25) hr2))
      (h.mul hQs (h.sq hfac)))
    (h.mul hr2 (h.sq hg))

private lemma smallXBandA_rel (h : ArithRel A B R)
    {bp : CSBandPre α} {bp' : CSBandPre β} (hbp : CSBandPreRel R bp bp')
    {r : α} {r' : β} (hr : R r r') :
    let p := smallXBandA A bp r
    let q := smallXBandA B bp' r'
    R p.1 q.1 ∧ R p.2.1 q.2.1 ∧ R p.2.2.1 q.2.2.1 ∧ R p.2.2.2.1 q.2.2.2.1 ∧ R p.2.2.2.2 q.2.2.2.2 := by
  unfold smallXBandA
  have hbeta := h.ofRat 133 100
  have hr2 := h.sq hr
  have ht := h.sub (h.ofInt 1) (h.mul hbeta hr2)
  have hrml := h.sqrt (h.div hbp.mu hbp.lam)
  have hg := h.mul hrml (h.sqrt (h.mul hbeta (h.sub (h.ofInt 2) (h.mul hbeta hr2))))
  exact ⟨csC1A_rel h hbp.al hbp.mu hbp.lam ht hbp.sHi,
         csC2A_rel h hbp.al hbp.mu hbp.lam ht hbp.sLo,
         h.sub (h.ofInt 1) (h.mul hr2 hg),
         smallXPhiSA_rel h hbp.al hbp.lam hr hr2 hg hbp.sLo,
         smallXPhiSA_rel h hbp.al hbp.lam hr hr2 hg hbp.sHi⟩

private lemma shJet2UA_rel (h : ArithRel A B R)
    {W w0 : α} {W' w0' : β} (hW : R W W') (hw0 : R w0 w0') :
    let p := shJet2UA A W w0
    let q := shJet2UA B W' w0'
    R p.1 q.1 ∧ R p.2.1 q.2.1 ∧ R p.2.2 q.2.2 := by
  unfold shJet2UA
  have hM := h.add (h.ofInt (-1)) hW
  have hm0 := h.add (h.ofInt (-1)) hw0
  obtain ⟨hp0, hp1, hp2⟩ := poly1Jet2A_rel h (h.sq hM) (h.sq hm0) csPhatList
  have htw0 := h.sub (h.ofInt 2) hw0
  have htwoM0 := h.mul (h.ofInt 2) hm0
  exact ⟨h.mul htw0 hp0,
         h.sub (h.mul htwoM0 (h.mul htw0 hp1)) hp0,
         h.sub (h.mul (h.sub (h.ofInt 2) hW) (h.add hp1 (h.mul (h.sq (h.add hM hm0)) hp2)))
           (h.mul htwoM0 hp1)⟩

private lemma shEvalA_rel (h : ArithRel A B R)
    {H h0 : α} {H' h0' : β} (hH : R H H') (hh0 : R h0 h0') :
    R (shEvalA A H h0) (shEvalA B H' h0') := by
  unfold shEvalA
  obtain ⟨hv0, hv1, hv2⟩ := shJet2UA_rel h hH hh0
  have hdh := h.sub hH hh0
  exact h.add hv0 (h.mul hdh (h.add hv1 (h.mul hdh hv2)))

private lemma smallXPruneA_rel (h : ArithRel A B R)
    {H h0 tb : α} {H' h0' tb' : β} (hH : R H H') (hh0 : R h0 h0') (htb : R tb tb') :
    R (smallXPruneA A H h0 tb) (smallXPruneA B H' h0' tb') :=
  h.sub (shEvalA_rel h hH hh0) (h.mul (h.ofInt 10) htb)

private lemma csBoxValSA_rel (h : ArithRel A B R)
    {bp : CSBandPre α} {bp' : CSBandPre β} (hbp : CSBandPreRel R bp bp')
    {H h0 th th0 t1 t2 C0 s : α} {H' h0' th' th0' t1' t2' C0' s' : β}
    (hH : R H H') (hh0 : R h0 h0') (hth : R th th') (hth0 : R th0 th0')
    (ht1 : R t1 t1') (ht2 : R t2 t2') (hC0 : R C0 C0') (hs : R s s') :
    R (csBoxValSA A bp H h0 th th0 t1 t2 C0 s)
      (csBoxValSA B bp' H' h0' th' th0' t1' t2' C0' s') := by
  unfold csBoxValSA
  have hdh := h.sub hH hh0
  have hdth := h.sub hth hth0
  have hsp := h.add (h.ofInt 1) hth
  have hsp0 := h.add (h.ofInt 1) hth0
  have hsm := h.sub (h.ofInt 1) hth
  have hsm0 := h.sub (h.ofInt 1) hth0
  have hWp := h.mul hH hsp
  have hwp0 := h.mul hh0 hsp0
  have hdwp := h.add (h.mul hsp0 hdh) (h.mul hH hdth)
  have hWm := h.mul hH hsm
  have hwm0 := h.mul hh0 hsm0
  have hdwm := h.sub (h.mul hsm0 hdh) (h.mul hH hdth)
  obtain ⟨hvp0, hvp1, hddp2⟩ := shJet2UA_rel h hWp hwp0
  obtain ⟨hvm0, hvm1, hddm2⟩ := shJet2UA_rel h hWm hwm0
  obtain ⟨hv00, hv01, hdd02⟩ := shJet2UA_rel h hH hh0
  have hc1_1 := csC1A_rel h hbp.al hbp.mu hbp.lam ht1 hs
  have hc1_2 := csC1A_rel h hbp.al hbp.mu hbp.lam ht2 hs
  have hc2_1 := csC2A_rel h hbp.al hbp.mu hbp.lam ht1 hs
  have hc2_2 := csC2A_rel h hbp.al hbp.mu hbp.lam ht2 hs
  have hAval := h.sqrt (h.mul hc1_1 hc2_2)
  have hBval := h.sqrt (h.mul hc2_1 hc1_2)
  have hcVal := h.sub
    (h.add (h.add (h.mul hAval (h.mul hsp0 hvp0)) (h.mul hBval (h.mul hsm0 hvm0))) (h.mul hC0 hth0))
    hv00
  have hcDh := h.sub
    (h.add (h.mul hAval (h.mul (h.sq hsp0) hvp1)) (h.mul hBval (h.mul (h.sq hsm0) hvm1)))
    hv01
  have hgpTh := h.add hvp0 (h.mul hvp1 (h.add (h.mul hsp0 hH) hdwp))
  have hgmTh := h.add hvm0 (h.mul hvm1 (h.add (h.mul hsm0 hH) hdwm))
  have hcDth := h.sub (h.add hC0 (h.mul hAval hgpTh)) (h.mul hBval hgmTh)
  have hrem2 := h.sub
    (h.add (h.mul hAval (h.mul hsp (h.mul (h.sq hdwp) hddp2)))
           (h.mul hBval (h.mul hsm (h.mul (h.sq hdwm) hddm2))))
    (h.mul (h.sq hdh) hdd02)
  exact h.add (h.add hcVal (h.add (h.mul hdh hcDh) (h.mul hdth hcDth))) hrem2

private lemma csBoxJetA_rel (h : ArithRel A B R)
    {bp : CSBandPre α} {bp' : CSBandPre β} (hbp : CSBandPreRel R bp bp')
    {H h0 th th0 t1 t2 : α} {H' h0' th' th0' t1' t2' : β}
    (hH : R H H') (hh0 : R h0 h0') (hth : R th th') (hth0 : R th0 th0')
    (ht1 : R t1 t1') (ht2 : R t2 t2') :
    let p := csBoxJetA A bp H h0 th th0 t1 t2
    let q := csBoxJetA B bp' H' h0' th' th0' t1' t2'
    R p.1 q.1 ∧ R p.2.1 q.2.1 ∧ R p.2.2.1 q.2.2.1 ∧
    R p.2.2.2.1 q.2.2.2.1 ∧ R p.2.2.2.2.1 q.2.2.2.2.1 ∧ R p.2.2.2.2.2 q.2.2.2.2.2 := by
  unfold csBoxJetA
  have hC0 := h.sqrt (h.mul (csC0A_rel h hbp.mu hbp.lam ht1) (csC0A_rel h hbp.mu hbp.lam ht2))
  exact ⟨csC1A_rel h hbp.al hbp.mu hbp.lam ht1 hbp.sHi,
         csC1A_rel h hbp.al hbp.mu hbp.lam ht2 hbp.sHi,
         csC2A_rel h hbp.al hbp.mu hbp.lam ht1 hbp.sLo,
         csC2A_rel h hbp.al hbp.mu hbp.lam ht2 hbp.sLo,
         csBoxValSA_rel h hbp hH hh0 hth hth0 ht1 ht2 hC0 hbp.sLo,
         csBoxValSA_rel h hbp hH hh0 hth hth0 ht1 ht2 hC0 hbp.sHi⟩

end Rel

private lemma csIvSpan_mem {n1 : Int} {d1 : Nat} {n2 : Int} {d2 : Nat} {x : ℝ}
    (h1 : (n1 : ℝ) / (d1 : ℝ) ≤ x) (h2 : x ≤ (n2 : ℝ) / (d2 : ℝ)) :
    (csIvSpan n1 d1 n2 d2).mem x :=
  ivSpan_mem h1 h2

/-! ## 5. Real Semantics, Grid Covering & Small-Step Regime (`0 < x ≤ nearOnePolyProfile m / 10`) -/

private lemma exists_unit_grid {N : Nat} (hN : 0 < N) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ j < N, (j : ℝ) / (N : ℝ) ≤ u ∧ u ≤ ((j + 1 : Nat) : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases hu1.eq_or_lt with rfl | hlt
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
    · rw [div_le_one hN_pos]
      exact_mod_cast Nat.sub_le N 1
    · have h1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
      rw [h1, div_self hN_pos.ne']
  · refine ⟨⌊(N : ℝ) * u⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (mul_nonneg hN_pos.le hu0)]
      nlinarith
    · rw [div_le_iff₀ hN_pos, mul_comm u (N : ℝ)]
      exact Nat.floor_le (mul_nonneg hN_pos.le hu0)
    · rw [le_div_iff₀ hN_pos, mul_comm u (N : ℝ)]
      have hlt' := Nat.lt_floor_add_one ((N : ℝ) * u)
      push_cast
      exact hlt'.le

private lemma sGmA_real (d : ℝ) : sGmA realArith d = s_gm d := by
  unfold sGmA s_gm b_kern tsallisHalf s1
  simp only [rA_mul, rA_sub, rA_add, rA_sqrt, rA_ofInt]
  push_cast
  ring

private lemma csBandPreA_real (k : Fin 12) :
    (csBandPreA realArith k).sLo = s_gm ((nearOneBand k).dLo : ℝ) ∧
    (csBandPreA realArith k).sHi = s_gm ((nearOneBand k).dHi : ℝ) ∧
    (csBandPreA realArith k).al  = ((nearOneBand k).al : ℝ) ∧
    (csBandPreA realArith k).mu  = ((nearOneBand k).mu : ℝ) ∧
    (csBandPreA realArith k).lam = ((nearOneBand k).lam : ℝ) := by
  fin_cases k <;>
    simp only [csBandPreA, csBandRat, nearOneBand, sGmA_real, rA_ofRat] <;>
    refine ⟨congrArg s_gm (by norm_num), congrArg s_gm (by norm_num),
      by norm_num, by norm_num, by norm_num⟩

private lemma csC0A_real (mu lam t : ℝ) :
    csC0A realArith mu lam t = cs_c0_gm mu lam t := by
  unfold csC0A cs_c0_gm
  simp only [rA_mul, rA_sqrt, rA_div, rA_sub, rA_sq, rA_ofInt]
  push_cast; ring_nf

private lemma csC1A_real (al mu lam t s : ℝ) :
    csC1A realArith al mu lam t s = cs_c1_gm al mu lam t s := by
  unfold csC1A cs_c1_gm cL_gm
  rw [csC0A_real]
  simp only [rA_sub, rA_div, rA_mul, rA_ofRat, rA_ofInt]
  push_cast; norm_num

private lemma csC2A_real (al mu lam t s : ℝ) :
    csC2A realArith al mu lam t s = cs_c2_gm al mu lam t s := by
  unfold csC2A cs_c2_gm cL_gm
  rw [csC0A_real]
  simp only [rA_add, rA_sub, rA_div, rA_mul, rA_ofRat, rA_ofInt]
  push_cast; norm_num

private lemma poly1Jet2A_real (cs : List Int) (U u0 : ℝ) :
    let (v0, v1, dd2) := poly1Jet2A realArith cs U u0
    csHorner realArith cs U = v0 + (U - u0) * (v1 + (U - u0) * dd2) := by
  induction cs with
  | nil => simp [poly1Jet2A, csHorner, rA_ofInt]
  | cons c rest ih =>
    simp only [poly1Jet2A, csHorner, List.foldr, rA_add, rA_mul, rA_ofRat] at ih ⊢
    rw [ih]
    ring

private lemma poly1EvalJetA_real (cs : List Int) (U u0 : ℝ) :
    poly1EvalJetA realArith cs U u0 = csHorner realArith cs U := by
  unfold poly1EvalJetA
  have h := poly1Jet2A_real cs U u0
  rcases hEq : poly1Jet2A realArith cs U u0 with ⟨q0, q1, q2⟩
  rw [hEq] at h
  simp only [rA_add, rA_sub, rA_mul]
  linarith

private lemma horner_csPhatList_real (m : ℝ) :
    csHorner realArith csPhatList (m ^ 2) = nearOnePhat m := by
  have h0 : nearOneCoefs 0 = 205940967 := rfl
  have h1 : nearOneCoefs 1 = 263733060 := rfl
  have h2 : nearOneCoefs 2 = -1448740511 := rfl
  have h3 : nearOneCoefs 3 = 7618971041 := rfl
  have h4 : nearOneCoefs 4 = -20492673192 := rfl
  have h5 : nearOneCoefs 5 = 31055943839 := rfl
  have h6 : nearOneCoefs 6 = -24640713231 := rfl
  have h7 : nearOneCoefs 7 = 8138614282 := rfl
  unfold csHorner csPhatList nearOnePhat
  simp only [List.foldr, rA_add, rA_mul, rA_ofRat, rA_ofInt,
    h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast; ring

private lemma horner_nearOneSList_real (m : ℝ) :
    csHorner realArith nearOneSList (m ^ 2) = nearOnePolyProfile m := by
  have h0 : nearOneCoefs 0 = 205940967 := rfl
  have h1 : nearOneCoefs 1 = 263733060 := rfl
  have h2 : nearOneCoefs 2 = -1448740511 := rfl
  have h3 : nearOneCoefs 3 = 7618971041 := rfl
  have h4 : nearOneCoefs 4 = -20492673192 := rfl
  have h5 : nearOneCoefs 5 = 31055943839 := rfl
  have h6 : nearOneCoefs 6 = -24640713231 := rfl
  have h7 : nearOneCoefs 7 = 8138614282 := rfl
  unfold csHorner nearOneSList nearOnePolyProfile nearOnePhat
  simp only [List.foldr, rA_add, rA_mul, rA_ofRat, rA_ofInt,
    h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast; ring

private lemma evenDDA_real (m x : ℝ) :
    (nearOnePolyProfile (m + x) + nearOnePolyProfile (m - x)) / 2 - nearOnePolyProfile m =
      x ^ 2 * evenDDA realArith (m ^ 2) (x ^ 2) := by
  have h0 : nearOneCoefs 0 = 205940967 := rfl
  have h1 : nearOneCoefs 1 = 263733060 := rfl
  have h2 : nearOneCoefs 2 = -1448740511 := rfl
  have h3 : nearOneCoefs 3 = 7618971041 := rfl
  have h4 : nearOneCoefs 4 = -20492673192 := rfl
  have h5 : nearOneCoefs 5 = 31055943839 := rfl
  have h6 : nearOneCoefs 6 = -24640713231 := rfl
  have h7 : nearOneCoefs 7 = 8138614282 := rfl
  unfold evenDDA nearOneEvenByV csHorner nearOnePolyProfile nearOnePhat
  simp only [List.foldr, rA_add, rA_mul, rA_ofRat, rA_ofInt,
    h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast; ring

private lemma foldr_evalJet_real (U u0 V : ℝ) :
    ∀ rows : List (List Int),
      rows.foldr (fun row acc =>
        realArith.add (poly1EvalJetA realArith row U u0) (realArith.mul V acc))
        (realArith.ofInt 0) =
      rows.foldr (fun row acc =>
        realArith.add (csHorner realArith row U) (realArith.mul V acc))
        (realArith.ofInt 0)
  | [] => rfl
  | row :: rest => by
      rw [List.foldr, List.foldr, poly1EvalJetA_real, foldr_evalJet_real U u0 V rest]

private lemma smallXCurvA_real (m u0 W : ℝ) :
    smallXCurvA realArith (m ^ 2) u0 W =
      4 / 5 + nearOnePolyProfile m *
        evenDDA realArith (m ^ 2) (W * nearOnePolyProfile m ^ 2) := by
  unfold smallXCurvA
  dsimp only
  have hs := poly1Jet2A_real nearOneSList (m ^ 2) u0
  rw [horner_nearOneSList_real] at hs
  rcases hsEq : poly1Jet2A realArith nearOneSList (m ^ 2) u0 with ⟨s0, s1, s2⟩
  rw [hsEq] at hs
  have he := poly1Jet2A_real (nearOneEvenByV.headD []) (m ^ 2) u0
  rcases heEq : poly1Jet2A realArith (nearOneEvenByV.headD []) (m ^ 2) u0 with ⟨e0, e1, e2⟩
  rw [heEq] at he
  dsimp only at hs he ⊢
  rw [foldr_evalJet_real]
  have hlist : nearOneEvenByV = (nearOneEvenByV.headD []) :: (nearOneEvenByV.drop 1) := rfl
  unfold evenDDA
  conv_rhs => rw [hlist, List.foldr]
  simp only [rA_add, rA_sub, rA_mul, rA_sq, rA_ofRat, rA_ofInt]
  push_cast
  have hsu : s0 + (m ^ 2 - u0) * (s1 + (m ^ 2 - u0) * s2) = nearOnePolyProfile m := hs.symm
  have hV : W * (s0 + (m ^ 2 - u0) * (s1 + (m ^ 2 - u0) * s2)) ^ 2 =
      W * nearOnePolyProfile m ^ 2 := by rw [hsu]
  rw [hV, he, ← hsu]
  ring

private lemma smallX_even_avg_gt {m x : ℝ} (hm : |m| < 1) (hx0 : 0 < x)
    (hx_le : x ≤ nearOnePolyProfile m / 10) :
    let r := x / nearOnePolyProfile m
    (1 - 4 / 5 * r ^ 2) * nearOnePolyProfile m <
      (nearOnePolyProfile (m + x) + nearOnePolyProfile (m - x)) / 2 := by
  dsimp only
  set S := nearOnePolyProfile m
  have hS_pos : 0 < S := nearOnePolyProfile_pos hm
  set r := x / S
  have hr0 : 0 < r := div_pos hx0 hS_pos
  have hr_le : r ≤ 1 / 10 := by
    dsimp [r]; rw [div_le_iff₀ hS_pos]; linarith
  have hu0 : 0 ≤ m ^ 2 := sq_nonneg m
  have hu1 : m ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg m]
  obtain ⟨j, hjLt, hjLo, hjHi⟩ := exists_unit_grid (N := 192) (by decide) hu0 hu1
  have hposB : Iv.posB (smallXCurvA ivArith
      (csIvSpan (Int.ofNat j) 192 (Int.ofNat (j + 1)) 192)
      (ivOfRat (Int.ofNat (2 * j + 1)) 384)
      (csIvSpan 0 1 1 100)) = true :=
    List.all_eq_true.mp certSmallXCurv j (List.mem_range.mpr hjLt)
  have hU_mem : (csIvSpan (Int.ofNat j) 192 (Int.ofNat (j + 1)) 192).mem (m ^ 2) :=
    csIvSpan_mem (by simpa using hjLo) (by simpa using hjHi)
  have hu0_mem := ivOfRat_mem (Int.ofNat (2 * j + 1)) 384
  have hW0 : (0 : ℝ) / 1 ≤ r ^ 2 := by norm_num; exact sq_nonneg r
  have hW1 : r ^ 2 ≤ (1 : ℝ) / 100 := by nlinarith
  have hW_mem : (csIvSpan 0 1 1 100).mem (r ^ 2) :=
    csIvSpan_mem (by simpa using hW0) (by simpa using hW1)
  have hcurv_pos : 0 < smallXCurvA realArith (m ^ 2)
      (((Int.ofNat (2 * j + 1) : Int) : ℝ) / (384 : ℝ)) (r ^ 2) :=
    Iv.pos_of_posB hposB (smallXCurvA_rel ivArith_rel hU_mem hu0_mem hW_mem)
  rw [smallXCurvA_real] at hcurv_pos
  have hrS : r ^ 2 * S ^ 2 = x ^ 2 := by
    dsimp [r]; field_simp [hS_pos.ne']
  change 0 < 4 / 5 + S * evenDDA realArith (m ^ 2) (r ^ 2 * S ^ 2) at hcurv_pos
  rw [hrS] at hcurv_pos
  have hmul := mul_pos (sq_pos_of_pos hr0) (mul_pos hS_pos hcurv_pos)
  have hid := evenDDA_real m x
  have hrew : r ^ 2 * (S * (4 / 5 + S * evenDDA realArith (m ^ 2) (x ^ 2))) =
      4 / 5 * r ^ 2 * S + x ^ 2 * evenDDA realArith (m ^ 2) (x ^ 2) := by
    calc r ^ 2 * (S * (4 / 5 + S * evenDDA realArith (m ^ 2) (x ^ 2)))
        = 4 / 5 * r ^ 2 * S + (r ^ 2 * S ^ 2) * evenDDA realArith (m ^ 2) (x ^ 2) := by ring
      _ = 4 / 5 * r ^ 2 * S + x ^ 2 * evenDDA realArith (m ^ 2) (x ^ 2) := by rw [hrS]
  rw [hrew, ← hid] at hmul
  linarith

private lemma lt_of_sq_lt_sq_pos {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

private lemma smallX_combine {S Sp Sm A r gamma : ℝ}
    (hmulS : (1 - r ^ 2 * gamma) * S < 2 * A * (1 - 4 / 5 * r ^ 2) * S)
    (hstep2 : 2 * A * ((1 - 4 / 5 * r ^ 2) * S) < 2 * A * ((Sp + Sm) / 2)) :
    S < A * Sp + A * Sm + r * gamma * (r * S) := by
  have h1 : S - r * gamma * (r * S) = (1 - r ^ 2 * gamma) * S := by ring
  have h2 : 2 * A * (1 - 4 / 5 * r ^ 2) * S = 2 * A * ((1 - 4 / 5 * r ^ 2) * S) := by ring
  have h3 : 2 * A * ((Sp + Sm) / 2) = A * Sp + A * Sm := by ring
  linarith

private lemma smallX_step_sound (k : Fin 12) {m x : ℝ} (hm : |m| < 1)
    (hx0 : 0 < x) (hx_le : x ≤ nearOnePolyProfile m / 10) :
    let b := nearOneBand k
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dHi : ℝ)) ∧
      0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dHi : ℝ)) ∧
      0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dLo : ℝ)) ∧
      0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dLo : ℝ)) ∧
      nearOnePolyProfile m <
        min (cs_A_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m + x) +
              cs_B_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m - x) +
              cs_C0_gm b t1 t2 * x)
            (cs_A_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m + x) +
              cs_B_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m - x) +
              cs_C0_gm b t1 t2 * x) := by
  dsimp only
  set b := nearOneBand k
  have hb := nearOneBand_valid k
  obtain ⟨hdLo_nn, hdLo_lt, hdHi_max, _, _, hmu, hmu_lam⟩ := hb
  have hlam : 0 < (b.lam : ℝ) := lt_trans hmu hmu_lam
  set S := nearOnePolyProfile m
  have hS_pos : 0 < S := nearOnePolyProfile_pos hm
  set r := x / S
  have hr0 : 0 < r := div_pos hx0 hS_pos
  have hr_le : r ≤ 1 / 10 := by
    dsimp [r]; rw [div_le_iff₀ hS_pos]; linarith
  have hx_eq : x = r * S := by dsimp [r]; field_simp [hS_pos.ne']
  set beta : ℝ := 133 / 100
  set t : ℝ := 1 - beta * r ^ 2
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [t, beta]
    exact ⟨by nlinarith, by nlinarith [sq_pos_of_pos hr0]⟩
  obtain ⟨jr, hjrLt, hjrLo, hjrHi⟩ :=
    exists_unit_grid (N := 16) (by decide) (u := 10 * r) (by linarith) (by linarith)
  have hr_lo : ((Int.ofNat jr : Int) : ℝ) / (160 : ℝ) ≤ r := by
    have : (jr : ℝ) / 16 ≤ 10 * r := by simpa using hjrLo
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    linarith
  have hr_hi : r ≤ ((Int.ofNat (jr + 1) : Int) : ℝ) / (160 : ℝ) := by
    have : 10 * r ≤ ((jr + 1 : Nat) : ℝ) / 16 := by simpa using hjrHi
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast at this ⊢; linarith
  have hr_mem : (csIvSpan (Int.ofNat jr) 160 (Int.ofNat (jr + 1)) 160).mem r :=
    csIvSpan_mem hr_lo hr_hi
  have hchk : checkSmallXBandOne (csBandPreA ivArith k) jr = true :=
    List.all_eq_true.mp (certSmallXBand k) jr (List.mem_range.mpr hjrLt)
  unfold checkSmallXBandOne at hchk
  dsimp only at hchk
  rcases hIvEq : smallXBandA ivArith (csBandPreA ivArith k)
      (csIvSpan (Int.ofNat jr) 160 (Int.ofNat (jr + 1)) 160) with ⟨q1, q2, q3, q4, q5⟩
  rw [hIvEq] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hrel := smallXBandA_rel ivArith_rel (csBandPreA_rel ivArith_rel k) hr_mem
  rw [hIvEq] at hrel
  have hp1 := Iv.pos_of_posB hchk.1.1.1.1 hrel.1
  have hp2 := Iv.pos_of_posB hchk.1.1.1.2 hrel.2.1
  have hp3 := Iv.pos_of_posB hchk.1.1.2 hrel.2.2.1
  have hp4 := Iv.pos_of_posB hchk.1.2 hrel.2.2.2.1
  have hp5 := Iv.pos_of_posB hchk.2 hrel.2.2.2.2
  obtain ⟨hsLo_eq, hsHi_eq, hal_eq, hmu_eq, hlam_eq⟩ := csBandPreA_real k
  unfold smallXBandA at hp1 hp2 hp3 hp4 hp5
  dsimp only at hp1 hp2 hp3 hp4 hp5
  rw [csC1A_real, hsHi_eq, hal_eq, hmu_eq, hlam_eq] at hp1
  rw [csC2A_real, hsLo_eq, hal_eq, hmu_eq, hlam_eq] at hp2
  rw [hal_eq, hmu_eq, hlam_eq, hsLo_eq] at hp4
  rw [hal_eq, hmu_eq, hlam_eq, hsHi_eq] at hp5
  rw [hmu_eq, hlam_eq] at hp3
  have ht_real : realArith.sub (realArith.ofInt 1)
      (realArith.mul (realArith.ofRat 133 100) (realArith.sq r)) = t := by
    simp only [rA_sub, rA_mul, rA_sq, rA_ofInt, rA_ofRat]; push_cast; dsimp [t, beta]
  rw [ht_real] at hp1 hp2
  set gamma : ℝ := Real.sqrt ((b.mu : ℝ) / (b.lam : ℝ)) *
    Real.sqrt (beta * (2 - beta * r ^ 2))
  have hgamma_real : realArith.mul
      (realArith.sqrt (realArith.div (b.mu : ℝ) (b.lam : ℝ)))
      (realArith.sqrt (realArith.mul (realArith.ofRat 133 100)
        (realArith.sub (realArith.ofInt 2)
          (realArith.mul (realArith.ofRat 133 100) (realArith.sq r))))) = gamma := by
    simp only [rA_mul, rA_sqrt, rA_div, rA_sub, rA_sq, rA_ofInt, rA_ofRat]
    push_cast; dsimp [gamma, beta]
  rw [hgamma_real] at hp3 hp4 hp5
  have hp3' : 0 < 1 - r ^ 2 * gamma := by
    simp only [rA_sub, rA_mul, rA_sq, rA_ofInt] at hp3; push_cast at hp3
    simpa [pow_two] using hp3
  have hc0_eq : cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t = r * gamma := by
    unfold cs_c0_gm
    have h1mt2 : 1 - t ^ 2 = r ^ 2 * (beta * (2 - beta * r ^ 2)) := by
      dsimp [t, beta]; ring
    rw [h1mt2, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
    dsimp [gamma]; ring
  have hC0_eq : cs_C0_gm b t t = r * gamma := by
    unfold cs_C0_gm
    rw [hc0_eq, Real.sqrt_mul_self (mul_nonneg hr0.le (by dsimp [gamma]; positivity))]
  have hsLo_lt_sHi : s_gm (b.dLo : ℝ) < s_gm (b.dHi : ℝ) :=
    s_gm_strictMonoOn ⟨hdLo_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hdLo_lt
  have hcL_pos : (0 : ℝ) < 4 * cL_gm := by unfold cL_gm; norm_num
  have hc0_nn : 0 ≤ cs_c0_gm (b.mu : ℝ) (b.lam : ℝ) t := by rw [hc0_eq]; dsimp [gamma]; positivity
  have hc1_lo : 0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t (s_gm (b.dLo : ℝ)) := by
    refine lt_of_lt_of_le hp1 ?_
    unfold cs_c1_gm
    have := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsLo_lt_sHi.le hcL_pos.le) hc0_nn
    linarith
  have hc2_hi : 0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t (s_gm (b.dHi : ℝ)) := by
    refine lt_of_lt_of_le hp2 ?_
    unfold cs_c2_gm
    have := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsLo_lt_sHi.le hcL_pos.le) hc0_nn
    linarith
  have hfac_pos : 0 < 1 - 4 / 5 * r ^ 2 := by nlinarith
  have havg_gt := smallX_even_avg_gt hm hx0 hx_le
  change (1 - 4 / 5 * r ^ 2) * S < (nearOnePolyProfile (m + x) + nearOnePolyProfile (m - x)) / 2 at havg_gt
  have hendpt : ∀ s : ℝ,
      0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s →
      0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s →
      0 < smallXPhiSA realArith (b.al : ℝ) (b.lam : ℝ) r (realArith.sq r) gamma s →
      S < cs_A_gm b t t s * nearOnePolyProfile (m + x) +
            cs_B_gm b t t s * nearOnePolyProfile (m - x) +
            cs_C0_gm b t t * x := by
    intro s hc1s hc2s hphis
    have hAB : cs_B_gm b t t s = cs_A_gm b t t s := by
      unfold cs_A_gm cs_B_gm; rw [mul_comm]
    have hA_pos : 0 < cs_A_gm b t t s := by
      unfold cs_A_gm; exact Real.sqrt_pos.mpr (mul_pos hc1s hc2s)
    have h2A_pos : 0 < 2 * cs_A_gm b t t s := mul_pos zero_lt_two hA_pos
    have h4A2 : (2 * cs_A_gm b t t s) ^ 2 =
        4 * cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s *
          cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t s := by
      unfold cs_A_gm
      rw [mul_pow, Real.sq_sqrt (mul_pos hc1s hc2s).le]; ring
    have hid_phi :
        (2 * cs_A_gm b t t s * (1 - 4 / 5 * r ^ 2)) ^ 2 - (1 - r ^ 2 * gamma) ^ 2 =
          r ^ 2 * smallXPhiSA realArith (b.al : ℝ) (b.lam : ℝ) r (realArith.sq r) gamma s := by
      rw [mul_pow, h4A2]
      unfold cs_c1_gm cs_c2_gm cL_gm smallXPhiSA
      rw [hc0_eq]
      simp only [rA_add, rA_sub, rA_mul, rA_div, rA_sq, rA_ofRat, rA_ofInt]
      push_cast
      dsimp [t, beta]
      field_simp [hlam.ne']
      ring
    have hsq_gt : (1 - r ^ 2 * gamma) ^ 2 <
        (2 * cs_A_gm b t t s * (1 - 4 / 5 * r ^ 2)) ^ 2 := by
      have hr2phi : 0 < r ^ 2 * smallXPhiSA realArith (b.al : ℝ) (b.lam : ℝ) r (realArith.sq r) gamma s :=
        mul_pos (sq_pos_of_pos hr0) hphis
      linarith
    have hlin_gt : 1 - r ^ 2 * gamma < 2 * cs_A_gm b t t s * (1 - 4 / 5 * r ^ 2) :=
      lt_of_sq_lt_sq_pos (mul_pos h2A_pos hfac_pos).le hsq_gt
    have hmulS := mul_lt_mul_of_pos_right hlin_gt hS_pos
    have hstep2 := mul_lt_mul_of_pos_left havg_gt h2A_pos
    have hC0x : cs_C0_gm b t t * x = r * gamma * (r * S) := by rw [hC0_eq, hx_eq]
    rw [hAB, hC0x]
    exact smallX_combine hmulS hstep2
  refine ⟨t, ht_mem, t, ht_mem, hp1, hp1, hp2, hp2, lt_min ?_ ?_⟩
  · exact hendpt (s_gm (b.dLo : ℝ)) hc1_lo hp2 hp4
  · exact hendpt (s_gm (b.dHi : ℝ)) hp1 hc2_hi hp5

/-! ## 6. 2D Jet Bisection Soundness (`checkCSTree_sound`) & `gmCSStepBand_holds` -/

private lemma shJet2UA_real (W w0 : ℝ) :
    let (v0, v1, dd2) := shJet2UA realArith W w0
    (2 - W) * nearOnePhat (-1 + W) = v0 + (W - w0) * (v1 + (W - w0) * dd2) := by
  unfold shJet2UA
  dsimp only
  have hp := poly1Jet2A_real csPhatList ((-1 + W) ^ 2) ((-1 + w0) ^ 2)
  rw [horner_csPhatList_real (-1 + W)] at hp
  have hsq1 : realArith.sq (realArith.add (realArith.ofInt (-1)) W) = (-1 + W) ^ 2 := by
    simp only [rA_sq, rA_add, rA_ofInt]; push_cast; ring
  have hsq0 : realArith.sq (realArith.add (realArith.ofInt (-1)) w0) = (-1 + w0) ^ 2 := by
    simp only [rA_sq, rA_add, rA_ofInt]; push_cast; ring
  rw [hsq1, hsq0]
  rcases hpEq : poly1Jet2A realArith csPhatList ((-1 + W) ^ 2) ((-1 + w0) ^ 2) with ⟨p0, p1, p2⟩
  rw [hpEq] at hp
  dsimp only at hp ⊢
  simp only [rA_add, rA_sub, rA_mul, rA_sq, rA_ofInt]
  push_cast
  rw [hp]
  ring

private lemma shEvalA_real (H h0 : ℝ) :
    shEvalA realArith H h0 = (2 - H) * nearOnePhat (-1 + H) := by
  unfold shEvalA
  dsimp only
  have h := shJet2UA_real H h0
  rcases hEq : shJet2UA realArith H h0 with ⟨v0, v1, dd2⟩
  rw [hEq] at h
  dsimp only at h ⊢
  simp only [rA_add, rA_sub, rA_mul]
  linarith

private lemma isBcapPruned_false_of_bcap {ha hd ta td : Nat} (hhd : 0 < hd) (htd : 0 < td)
    {h θ : ℝ} (hh0 : 0 < h) (hha : (ha : ℝ) / (hd : ℝ) ≤ h) (hta : (ta : ℝ) / (td : ℝ) ≤ θ)
    (hb2 : 8 * h * (2 * θ - 1) ≤ 1) (hb3 : 8 * h * θ ≤ 3) :
    isBcapPruned ha hd ta td = false := by
  by_contra htr
  simp only [Bool.not_eq_false, isBcapPruned, Bool.or_eq_true, Bool.and_eq_true,
    Nat.blt_eq] at htr
  have hhdR : (0 : ℝ) < (hd : ℝ) := by exact_mod_cast hhd
  have htdR : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hha' : (ha : ℝ) ≤ h * (hd : ℝ) := (div_le_iff₀ hhdR).mp hha
  have hta' : (ta : ℝ) ≤ θ * (td : ℝ) := (div_le_iff₀ htdR).mp hta
  rcases htr with ⟨htd_lt, hmul_lt⟩ | hmul3_lt
  · have hsub_cast : ((2 * ta - td : Nat) : ℝ) = 2 * (ta : ℝ) - (td : ℝ) := by
      rw [Nat.cast_sub htd_lt.le]; push_cast; ring
    have hltR : (hd : ℝ) * (td : ℝ) < 8 * (ha : ℝ) * (2 * (ta : ℝ) - (td : ℝ)) := by
      have : ((hd * td : Nat) : ℝ) < ((8 * ha * (2 * ta - td) : Nat) : ℝ) := by
        exact_mod_cast hmul_lt
      simpa [hsub_cast, mul_assoc] using this
    have hpos_sub : 0 < 2 * (ta : ℝ) - (td : ℝ) := by
      have : (td : ℝ) < 2 * (ta : ℝ) := by exact_mod_cast htd_lt
      linarith
    have hsub_le : 2 * (ta : ℝ) - (td : ℝ) ≤ (2 * θ - 1) * (td : ℝ) := by linarith
    have h2th_pos : 0 < 2 * θ - 1 := by nlinarith
    have hprod_le : 8 * (ha : ℝ) * (2 * (ta : ℝ) - (td : ℝ)) ≤
        (8 * h * (2 * θ - 1)) * ((hd : ℝ) * (td : ℝ)) := by
      have h1 : (ha : ℝ) * (2 * (ta : ℝ) - (td : ℝ)) ≤
          (h * (hd : ℝ)) * ((2 * θ - 1) * (td : ℝ)) :=
        mul_le_mul hha' hsub_le hpos_sub.le (by positivity)
      linarith
    nlinarith [mul_pos hhdR htdR]
  · have hltR : 3 * (hd : ℝ) * (td : ℝ) < 8 * (ha : ℝ) * (ta : ℝ) := by
      have : ((3 * hd * td : Nat) : ℝ) < ((8 * ha * ta : Nat) : ℝ) := by
        exact_mod_cast hmul3_lt
      simpa [mul_assoc] using this
    have hprod_le : 8 * (ha : ℝ) * (ta : ℝ) ≤ (8 * h * θ) * ((hd : ℝ) * (td : ℝ)) := by
      have h1 : (ha : ℝ) * (ta : ℝ) ≤ (h * (hd : ℝ)) * (θ * (td : ℝ)) :=
        mul_le_mul hha' hta' (Nat.cast_nonneg ta) (by positivity)
      linarith
    nlinarith [mul_pos hhdR htdR]

private lemma isSmallXPruned_sound {ha hb hd tb td : Nat}
    (his : isSmallXPruned ha hb hd tb td = true)
    {h θ : ℝ} (hh0 : 0 < h)
    (hha : (ha : ℝ) / (hd : ℝ) ≤ h) (hhb : h ≤ (hb : ℝ) / (hd : ℝ))
    (htb : θ ≤ (tb : ℝ) / (td : ℝ)) :
    h * θ ≤ nearOnePolyProfile (-1 + h) / 10 := by
  unfold isSmallXPruned at his
  have hH_mem : (csIvSpan (Int.ofNat ha) hd (Int.ofNat hb) hd).mem h :=
    csIvSpan_mem (by simpa using hha) (by simpa using hhb)
  have hh0_mem := ivOfRat_mem (Int.ofNat (ha + hb)) (hd * 2)
  have htb_mem := ivOfRat_mem (Int.ofNat tb) td
  have hpos := Iv.pos_of_posB his (smallXPruneA_rel ivArith_rel hH_mem hh0_mem htb_mem)
  unfold smallXPruneA at hpos
  rw [shEvalA_real] at hpos
  simp only [rA_sub, rA_mul, rA_ofInt, Int.ofNat_eq_natCast, Int.cast_natCast] at hpos
  push_cast at hpos
  have hprof : h * ((2 - h) * nearOnePhat (-1 + h)) = nearOnePolyProfile (-1 + h) := by
    unfold nearOnePolyProfile; ring
  have h10 : 10 * θ ≤ (2 - h) * nearOnePhat (-1 + h) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h10 hh0.le
  rw [hprof] at hmul
  linarith

private lemma csBoxValSA_real (k : Fin 12) (H h0 th th0 t1 t2 s : ℝ) :
    H * csBoxValSA realArith (csBandPreA realArith k) H h0 th th0 t1 t2
        (cs_C0_gm (nearOneBand k) t1 t2) s =
      cs_A_gm (nearOneBand k) t1 t2 s * nearOnePolyProfile (-1 + H + H * th) +
        cs_B_gm (nearOneBand k) t1 t2 s * nearOnePolyProfile (-1 + H - H * th) +
        cs_C0_gm (nearOneBand k) t1 t2 * (H * th) - nearOnePolyProfile (-1 + H) := by
  obtain ⟨_, _, hal_eq, hmu_eq, hlam_eq⟩ := csBandPreA_real k
  unfold csBoxValSA
  dsimp only
  rw [csC1A_real, csC1A_real, csC2A_real, csC2A_real, hal_eq, hmu_eq, hlam_eq]
  have hp := shJet2UA_real (H * (1 + th)) (h0 * (1 + th0))
  have hm := shJet2UA_real (H * (1 - th)) (h0 * (1 - th0))
  have h0j := shJet2UA_real H h0
  have hWp : realArith.mul H (realArith.add (realArith.ofInt 1) th) = H * (1 + th) := by
    simp [rA_mul, rA_add, rA_ofInt]
  have hwp0 : realArith.mul h0 (realArith.add (realArith.ofInt 1) th0) = h0 * (1 + th0) := by
    simp [rA_mul, rA_add, rA_ofInt]
  have hWm : realArith.mul H (realArith.sub (realArith.ofInt 1) th) = H * (1 - th) := by
    simp [rA_mul, rA_sub, rA_ofInt]
  have hwm0 : realArith.mul h0 (realArith.sub (realArith.ofInt 1) th0) = h0 * (1 - th0) := by
    simp [rA_mul, rA_sub, rA_ofInt]
  rw [hWp, hwp0, hWm, hwm0]
  rcases hpEq : shJet2UA realArith (H * (1 + th)) (h0 * (1 + th0)) with ⟨vp0, vp1, ddp2⟩
  rcases hmEq : shJet2UA realArith (H * (1 - th)) (h0 * (1 - th0)) with ⟨vm0, vm1, ddm2⟩
  rcases h0Eq : shJet2UA realArith H h0 with ⟨v00, v01, dd02⟩
  rw [hpEq] at hp
  rw [hmEq] at hm
  rw [h0Eq] at h0j
  dsimp only at hp hm h0j ⊢
  have hA : realArith.sqrt (realArith.mul
      (cs_c1_gm ((nearOneBand k).al : ℝ) ((nearOneBand k).mu : ℝ) ((nearOneBand k).lam : ℝ) t1 s)
      (cs_c2_gm ((nearOneBand k).al : ℝ) ((nearOneBand k).mu : ℝ) ((nearOneBand k).lam : ℝ) t2 s)) =
      cs_A_gm (nearOneBand k) t1 t2 s := by
    unfold cs_A_gm; simp [rA_sqrt, rA_mul]
  have hB : realArith.sqrt (realArith.mul
      (cs_c2_gm ((nearOneBand k).al : ℝ) ((nearOneBand k).mu : ℝ) ((nearOneBand k).lam : ℝ) t1 s)
      (cs_c1_gm ((nearOneBand k).al : ℝ) ((nearOneBand k).mu : ℝ) ((nearOneBand k).lam : ℝ) t2 s)) =
      cs_B_gm (nearOneBand k) t1 t2 s := by
    unfold cs_B_gm; simp [rA_sqrt, rA_mul]
  rw [hA, hB]
  simp only [rA_add, rA_sub, rA_mul, rA_sq, rA_ofInt]
  push_cast
  have hProfP : nearOnePolyProfile (-1 + H + H * th) =
      H * (1 + th) * ((2 - H * (1 + th)) * nearOnePhat (-1 + H * (1 + th))) := by
    have : -1 + H + H * th = -1 + H * (1 + th) := by ring
    rw [this]; unfold nearOnePolyProfile; ring
  have hProfM : nearOnePolyProfile (-1 + H - H * th) =
      H * (1 - th) * ((2 - H * (1 - th)) * nearOnePhat (-1 + H * (1 - th))) := by
    have : -1 + H - H * th = -1 + H * (1 - th) := by ring
    rw [this]; unfold nearOnePolyProfile; ring
  have hProf0 : nearOnePolyProfile (-1 + H) = H * ((2 - H) * nearOnePhat (-1 + H)) := by
    unfold nearOnePolyProfile; ring
  rw [hProfP, hProfM, hProf0, hp, hm, h0j]
  ring

private lemma checkCSBoxJet_sound (k : Fin 12) {ha hb hd ta tb td n1 n2 : Nat}
    (hn1 : n1 < 1000000) (hn2 : n2 < 1000000)
    (hchk : checkCSBoxJet (csBandPreA ivArith k) ha hb hd ta tb td n1 n2 = true)
    {h θ : ℝ} (hh0 : 0 < h)
    (hha : (ha : ℝ) / (hd : ℝ) ≤ h) (hhb : h ≤ (hb : ℝ) / (hd : ℝ))
    (hta : (ta : ℝ) / (td : ℝ) ≤ θ) (htb : θ ≤ (tb : ℝ) / (td : ℝ)) :
    let b := nearOneBand k
    let m := -1 + h
    let x := h * θ
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dHi : ℝ)) ∧
      0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dHi : ℝ)) ∧
      0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dLo : ℝ)) ∧
      0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dLo : ℝ)) ∧
      nearOnePolyProfile m <
        min (cs_A_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m + x) +
              cs_B_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m - x) +
              cs_C0_gm b t1 t2 * x)
            (cs_A_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m + x) +
              cs_B_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m - x) +
              cs_C0_gm b t1 t2 * x) := by
  dsimp only
  unfold checkCSBoxJet at hchk
  dsimp only at hchk
  rw [csBoxJetAFast_eq] at hchk
  rcases hIvEq : csBoxJetA ivArith (csBandPreA ivArith k)
      (csIvSpan (Int.ofNat ha) hd (Int.ofNat hb) hd)
      (ivOfRat (Int.ofNat (ha + hb)) (hd * 2))
      (csIvSpan (Int.ofNat ta) td (Int.ofNat tb) td)
      (ivOfRat (Int.ofNat (ta + tb)) (td * 2))
      (ivOfRat (Int.ofNat n1) 1000000)
      (ivOfRat (Int.ofNat n2) 1000000) with ⟨c1_1, c1_2, c2_1, c2_2, vLo, vHi⟩
  rw [hIvEq] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hH_mem : (csIvSpan (Int.ofNat ha) hd (Int.ofNat hb) hd).mem h :=
    csIvSpan_mem (by simpa using hha) (by simpa using hhb)
  have hh0_mem := ivOfRat_mem (Int.ofNat (ha + hb)) (hd * 2)
  have hth_mem : (csIvSpan (Int.ofNat ta) td (Int.ofNat tb) td).mem θ :=
    csIvSpan_mem (by simpa using hta) (by simpa using htb)
  have hth0_mem := ivOfRat_mem (Int.ofNat (ta + tb)) (td * 2)
  have ht1_mem := ivOfRat_mem (Int.ofNat n1) 1000000
  have ht2_mem := ivOfRat_mem (Int.ofNat n2) 1000000
  have hrel := csBoxJetA_rel ivArith_rel (csBandPreA_rel ivArith_rel k)
    hH_mem hh0_mem hth_mem hth0_mem ht1_mem ht2_mem
  rw [hIvEq] at hrel
  have hp1 := Iv.pos_of_posB hchk.1.1.1.1.1 hrel.1
  have hp2 := Iv.pos_of_posB hchk.1.1.1.1.2 hrel.2.1
  have hp3 := Iv.pos_of_posB hchk.1.1.1.2 hrel.2.2.1
  have hp4 := Iv.pos_of_posB hchk.1.1.2 hrel.2.2.2.1
  have hpLo := Iv.pos_of_posB hchk.1.2 hrel.2.2.2.2.1
  have hpHi := Iv.pos_of_posB hchk.2 hrel.2.2.2.2.2
  obtain ⟨hsLo_eq, hsHi_eq, hal_eq, hmu_eq, hlam_eq⟩ := csBandPreA_real k
  set t1 : ℝ := ((Int.ofNat n1 : Int) : ℝ) / ((1000000 : Nat) : ℝ)
  set t2 : ℝ := ((Int.ofNat n2 : Int) : ℝ) / ((1000000 : Nat) : ℝ)
  have ht1_Ico : t1 ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [t1]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    simp only [Int.cast_natCast]
    exact_mod_cast hn1
  have ht2_Ico : t2 ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [t2]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    simp only [Int.cast_natCast]
    exact_mod_cast hn2
  unfold csBoxJetA at hp1 hp2 hp3 hp4 hpLo hpHi
  dsimp only at hp1 hp2 hp3 hp4 hpLo hpHi
  rw [csC1A_real, hsHi_eq, hal_eq, hmu_eq, hlam_eq] at hp1 hp2
  rw [csC2A_real, hsLo_eq, hal_eq, hmu_eq, hlam_eq] at hp3 hp4
  have hC0_real : realArith.sqrt (realArith.mul
      (csC0A realArith (csBandPreA realArith k).mu (csBandPreA realArith k).lam t1)
      (csC0A realArith (csBandPreA realArith k).mu (csBandPreA realArith k).lam t2)) =
      cs_C0_gm (nearOneBand k) t1 t2 := by
    unfold cs_C0_gm
    rw [csC0A_real, csC0A_real, hmu_eq, hlam_eq]
    simp [rA_sqrt, rA_mul]
  rw [hC0_real, hsLo_eq] at hpLo
  rw [hC0_real, hsHi_eq] at hpHi
  have hmLo := mul_pos hh0 hpLo
  have hmHi := mul_pos hh0 hpHi
  rw [csBoxValSA_real] at hmLo hmHi
  exact ⟨t1, ht1_Ico, t2, ht2_Ico, hp1, hp2, hp3, hp4, lt_min (by linarith) (by linarith)⟩

private lemma checkCSTree_sound (k : Fin 12) :
    ∀ (tr : CSTree) (ha hb hd ta tb td : Nat),
      0 < hd → 0 < td →
      checkCSTree (csBandPreA ivArith k) tr ha hb hd ta tb td = true →
      ∀ {h θ : ℝ}, 0 < h → h ≤ 1 → 0 < θ →
        8 * h * (2 * θ - 1) ≤ 1 → 8 * h * θ ≤ 3 →
        (ha : ℝ) / (hd : ℝ) ≤ h → h ≤ (hb : ℝ) / (hd : ℝ) →
        (ta : ℝ) / (td : ℝ) ≤ θ → θ ≤ (tb : ℝ) / (td : ℝ) →
        let b := nearOneBand k
        let m := -1 + h
        let x := h * θ
        ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
          0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dHi : ℝ)) ∧
          0 < cs_c1_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dHi : ℝ)) ∧
          0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t1 (s_gm (b.dLo : ℝ)) ∧
          0 < cs_c2_gm (b.al : ℝ) (b.mu : ℝ) (b.lam : ℝ) t2 (s_gm (b.dLo : ℝ)) ∧
          nearOnePolyProfile m <
            min (cs_A_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m + x) +
                  cs_B_gm b t1 t2 (s_gm (b.dLo : ℝ)) * nearOnePolyProfile (m - x) +
                  cs_C0_gm b t1 t2 * x)
                (cs_A_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m + x) +
                  cs_B_gm b t1 t2 (s_gm (b.dHi : ℝ)) * nearOnePolyProfile (m - x) +
                  cs_C0_gm b t1 t2 * x)
  | .pr, ha, hb, hd, ta, tb, td, hhd, htd, htr, h, θ, hh0, hh1, hθ0, hb2, hb3, hha, hhb, hta, htb => by
      simp only [checkCSTree, Bool.or_eq_true] at htr
      have hbf := isBcapPruned_false_of_bcap hhd htd hh0 hha hta hb2 hb3
      rw [hbf] at htr
      rcases htr with hfalse | his
      · cases hfalse
      · have hx_le := isSmallXPruned_sound his hh0 hha hhb htb
        have hm_abs : |-1 + h| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact smallX_step_sound k hm_abs (mul_pos hh0 hθ0) hx_le
  | .sh l r, ha, hb, hd, ta, tb, td, hhd, htd, htr, h, θ, hh0, hh1, hθ0, hb2, hb3, hha, hhb, hta, htb => by
      simp only [checkCSTree, Bool.and_eq_true] at htr
      have hhd2 : 0 < hd * 2 := by omega
      have hhdR : (0 : ℝ) < (hd : ℝ) := by exact_mod_cast hhd
      rcases le_total h (((ha + hb : Nat) : ℝ) / ((hd * 2 : Nat) : ℝ)) with hmid | hmid
      · refine checkCSTree_sound k l (ha * 2) (ha + hb) (hd * 2) ta tb td hhd2 htd htr.1
          hh0 hh1 hθ0 hb2 hb3 ?_ hmid hta htb
        push_cast
        have : ((ha : ℝ) * 2) / ((hd : ℝ) * 2) = (ha : ℝ) / (hd : ℝ) :=
          mul_div_mul_right (ha : ℝ) (hd : ℝ) two_ne_zero
        rw [this]; exact hha
      · refine checkCSTree_sound k r (ha + hb) (hb * 2) (hd * 2) ta tb td hhd2 htd htr.2
          hh0 hh1 hθ0 hb2 hb3 hmid ?_ hta htb
        push_cast
        have : ((hb : ℝ) * 2) / ((hd : ℝ) * 2) = (hb : ℝ) / (hd : ℝ) :=
          mul_div_mul_right (hb : ℝ) (hd : ℝ) two_ne_zero
        rw [this]; exact hhb
  | .st l r, ha, hb, hd, ta, tb, td, hhd, htd, htr, h, θ, hh0, hh1, hθ0, hb2, hb3, hha, hhb, hta, htb => by
      simp only [checkCSTree, Bool.and_eq_true] at htr
      have htd2 : 0 < td * 2 := by omega
      rcases le_total θ (((ta + tb : Nat) : ℝ) / ((td * 2 : Nat) : ℝ)) with hmid | hmid
      · refine checkCSTree_sound k l ha hb hd (ta * 2) (ta + tb) (td * 2) hhd htd2 htr.1
          hh0 hh1 hθ0 hb2 hb3 hha hhb ?_ hmid
        push_cast
        have : ((ta : ℝ) * 2) / ((td : ℝ) * 2) = (ta : ℝ) / (td : ℝ) :=
          mul_div_mul_right (ta : ℝ) (td : ℝ) two_ne_zero
        rw [this]; exact hta
      · refine checkCSTree_sound k r ha hb hd (ta + tb) (tb * 2) (td * 2) hhd htd2 htr.2
          hh0 hh1 hθ0 hb2 hb3 hha hhb hmid ?_
        push_cast
        have : ((tb : ℝ) * 2) / ((td : ℝ) * 2) = (tb : ℝ) / (td : ℝ) :=
          mul_div_mul_right (tb : ℝ) (td : ℝ) two_ne_zero
        rw [this]; exact htb
  | .lf n1 n2, ha, hb, hd, ta, tb, td, _, _, htr, _, _, hh0, _, _, _, _, hha, hhb, hta, htb => by
      simp only [checkCSTree, Bool.and_eq_true, Nat.blt_eq] at htr
      exact checkCSBoxJet_sound k htr.1.1 htr.1.2 htr.2 hh0 hha hhb hta htb

/-- **Unconditional 12-Band 2D Cauchy–Schwarz Polynomial Step (`gmCSStepBand_holds`)**:
discharges `GmCSStepBand (nearOneBand k)` across all 12 sub-bands `k : Fin 12`. -/
theorem gmCSStepBand_holds (k : Fin 12) : GmCSStepBand (nearOneBand k) := by
  intro m x hm_gt hm_le hx0 hxCap
  set h : ℝ := 1 + m
  have hh0 : 0 < h := by dsimp [h]; linarith
  have hh1 : h ≤ 1 := by dsimp [h]; linarith
  have hm_eq : m = -1 + h := by dsimp [h]; ring
  set θ : ℝ := x / h
  have hθ0 : 0 < θ := div_pos hx0 hh0
  have hx_eq : x = h * θ := by dsimp [θ]; field_simp [hh0.ne']
  have hm_abs_eq : |m| = 1 - h := by
    rw [abs_of_nonpos hm_le]; dsimp [h]; ring
  have hcap1 : x ≤ 1 - |m| := hxCap.trans (min_le_right _ _)
  have hcap2 : x ≤ 9 / 16 - |m| / 2 :=
    hxCap.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcap3 : x ≤ 3 / 8 :=
    hxCap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]; rw [div_le_one hh0]; rw [hm_abs_eq] at hcap1; linarith
  have hb2 : 8 * h * (2 * θ - 1) ≤ 1 := by
    rw [hm_abs_eq, hx_eq] at hcap2; linarith
  have hb3 : 8 * h * θ ≤ 3 := by
    rw [hx_eq] at hcap3; linarith
  rcases lt_or_ge θ (1 / 10) with hsmall | hlarge
  · have hm_lt1 : |m| < 1 := abs_lt.mpr ⟨hm_gt, by linarith⟩
    have hS_ge : h ≤ nearOnePolyProfile m := by
      dsimp [h]; exact one_add_le_nearOnePolyProfile hm_gt hm_le
    have hx_small : x ≤ nearOnePolyProfile m / 10 := by
      rw [hx_eq]; nlinarith
    exact smallX_step_sound k hm_lt1 hx0 hx_small
  · have hres := checkCSTree_sound k (nearOneCSTree k) 0 1 1 1 10 10
      zero_lt_one (by decide) (certCSTree k) hh0 hh1 hθ0 hb2 hb3
      (by norm_num; exact hh0.le) (by norm_num; exact hh1)
      (by norm_num; exact hlarge) (by norm_num; exact hθ1)
    simpa only [← hm_eq, ← hx_eq] using hres

/-- **Near-One Closure (`24/25 ≤ |ρ| ≤ 1`) Reduced Purely to the Two-Point Kernel Contract**:
both polynomial profile obligations `GmBase3NearOne` and `GmCSStepBand` are now unconditionally
discharged by `gmBase3NearOne_holds` and `gmCSStepBand_holds`. -/
theorem tsallisMI_near_one_24_25_to_1_of_twoPt {ι : Type u} [Fintype ι] [DecidableEq ι]
    (h2pt : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k))
    {ρ : ℝ} (hlo : 24 / 25 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) :=
  tsallisMI_near_one_24_25_to_1 h2pt gmBase3NearOne_holds gmCSStepBand_holds hlo hhi hg

/-- **Full High-Correlation Closure (`5/7 ≤ |ρ| ≤ 1`) Reduced Purely to Two-Point Pair Certificates**:
both polynomial profile obligations `GmBase3NearOne` and `GmCSStepBand` are unconditionally
discharged. -/
theorem tsallisMI_high_correlation_5_7_to_1_of_pair_and_twoPt {ι : Type u}
    [Fintype ι] [DecidableEq ι]
    (hpair : ∀ k : Fin 9, PairBoxCert (hcCell k))
    (h2pt : ∀ k : Fin 12, GmTwoPtBand (nearOneBand k))
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g)) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (|ρ| < 1 →
      (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) ↔ IsZeroOneDictator g)) :=
  tsallisMI_high_correlation_5_7_to_1 hpair h2pt gmBase3NearOne_holds gmCSStepBand_holds hlo hhi hg

end TruthMines.TsallisMutualInformation
end
