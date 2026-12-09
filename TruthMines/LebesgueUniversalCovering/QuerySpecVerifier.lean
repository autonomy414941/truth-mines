import TruthMines.LebesgueUniversalCovering.PlacementVerifier

/-!
# Rational Interval Verifier for Pre-Certified Side Query Specifications

This module provides a decidable rational-interval checker `verifySideChoicesTable` certifying
`List.Forall₂ ValidSideChoices stagePlanes sideTable` once per stage polygon. All `Real.sqrt`
norms (`‖(h.nx, h.ny)‖`, `‖r‖`, and `√3`) are verified via rational square-bracket inequalities,
so the per-stage side table is validated by `decide` in milliseconds while keeping the branch-and-
bound tree verifier 100% pure `Int`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open scoped RealInnerProductSpace

/-- Rational interval `[lo, hi]` enclosing a real quantity. -/
def InRatIv (x : ℝ) (iv : ℚ × ℚ) : Prop :=
  (iv.1 : ℝ) ≤ x ∧ x ≤ (iv.2 : ℝ)

def ivAdd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 - b.2, a.2 - b.1)

def ivScale (c : ℚ) (a : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

def ivDivPos (a : ℚ × ℚ) (dLo dHi : ℚ) : ℚ × ℚ :=
  let lo := if 0 ≤ a.1 then a.1 / dHi else a.1 / dLo
  let hi := if 0 ≤ a.2 then a.2 / dLo else a.2 / dHi
  (lo, hi)

def ivSq (a : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ a.1 then (a.1 * a.1, a.2 * a.2)
  else if a.2 ≤ 0 then (a.2 * a.2, a.1 * a.1)
  else (0, max (a.1 * a.1) (a.2 * a.2))

def s3LoQ : ℚ := (s3Lo19 : ℚ) / (scale19 : ℚ)
def s3HiQ : ℚ := (s3Hi19 : ℚ) / (scale19 : ℚ)

def s3MulIv (a : ℚ × ℚ) : ℚ × ℚ :=
  let lo := if 0 ≤ a.1 then s3LoQ * a.1 else s3HiQ * a.1
  let hi := if 0 ≤ a.2 then s3HiQ * a.2 else s3LoQ * a.2
  (lo, hi)

def hexNormIv (m : Fin 6) : (ℚ × ℚ) × (ℚ × ℚ) :=
  match m.val with
  | 0 => ((1, 1), (0, 0))
  | 1 => ((1 / 2, 1 / 2), (s3LoQ / 2, s3HiQ / 2))
  | 2 => ((-1 / 2, -1 / 2), (s3LoQ / 2, s3HiQ / 2))
  | 3 => ((-1, -1), (0, 0))
  | 4 => ((-1 / 2, -1 / 2), (-s3HiQ / 2, -s3LoQ / 2))
  | _ => ((1 / 2, 1 / 2), (-s3HiQ / 2, -s3LoQ / 2))

lemma ivAdd_sound {x y : ℝ} {a b : ℚ × ℚ} (hx : InRatIv x a) (hy : InRatIv y b) :
    InRatIv (x + y) (ivAdd a b) := by
  unfold InRatIv ivAdd at *; push_cast; constructor <;> linarith

lemma ivSub_sound {x y : ℝ} {a b : ℚ × ℚ} (hx : InRatIv x a) (hy : InRatIv y b) :
    InRatIv (x - y) (ivSub a b) := by
  unfold InRatIv ivSub at *; push_cast; constructor <;> linarith

lemma ivScale_sound (c : ℚ) {x : ℝ} {a : ℚ × ℚ} (hx : InRatIv x a) :
    InRatIv ((c : ℝ) * x) (ivScale c a) := by
  unfold InRatIv ivScale at *
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]; push_cast
    have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hcR, mul_le_mul_of_nonneg_left hx.2 hcR⟩
  · simp only [hc, ↓reduceIte]; push_cast; push Not at hc
    have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc.le
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hcR, mul_le_mul_of_nonpos_left hx.1 hcR⟩

lemma ivDivPos_sound {x d : ℝ} {a : ℚ × ℚ} {dLo dHi : ℚ}
    (hx : InRatIv x a) (hd0 : 0 < dLo)
    (hd : (dLo : ℝ) ≤ d ∧ d ≤ (dHi : ℝ)) :
    InRatIv (x / d) (ivDivPos a dLo dHi) := by
  have hdLoR : (0 : ℝ) < (dLo : ℝ) := by exact_mod_cast hd0
  have hdR : (0 : ℝ) < d := lt_of_lt_of_le hdLoR hd.1
  have hdHiR : (0 : ℝ) < (dHi : ℝ) := lt_of_lt_of_le hdR hd.2
  unfold InRatIv ivDivPos at *
  dsimp only
  constructor
  · by_cases ha1 : 0 ≤ a.1
    · simp only [ha1, ↓reduceIte]; push_cast
      have ha1R : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast ha1
      calc (a.1 : ℝ) / (dHi : ℝ) ≤ (a.1 : ℝ) / d :=
            div_le_div_of_nonneg_left ha1R hdR hd.2
        _ ≤ x / d := div_le_div_of_nonneg_right hx.1 hdR.le
    · simp only [ha1, ↓reduceIte]; push_cast; push Not at ha1
      have ha1R : (a.1 : ℝ) ≤ 0 := by exact_mod_cast ha1.le
      have h1 : (a.1 : ℝ) / (dLo : ℝ) ≤ (a.1 : ℝ) / d := by
        rw [div_le_div_iff₀ hdLoR hdR]; nlinarith [hd.1]
      exact le_trans h1 (div_le_div_of_nonneg_right hx.1 hdR.le)
  · by_cases ha2 : 0 ≤ a.2
    · simp only [ha2, ↓reduceIte]; push_cast
      have ha2R : (0 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha2
      calc x / d ≤ (a.2 : ℝ) / d := div_le_div_of_nonneg_right hx.2 hdR.le
        _ ≤ (a.2 : ℝ) / (dLo : ℝ) := div_le_div_of_nonneg_left ha2R hdLoR hd.1
    · simp only [ha2, ↓reduceIte]; push_cast; push Not at ha2
      have ha2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast ha2.le
      have h2 : (a.2 : ℝ) / d ≤ (a.2 : ℝ) / (dHi : ℝ) := by
        rw [div_le_div_iff₀ hdR hdHiR]; nlinarith [hd.2]
      exact le_trans (div_le_div_of_nonneg_right hx.2 hdR.le) h2

lemma ivSq_sound {x : ℝ} {a : ℚ × ℚ} (hx : InRatIv x a) :
    InRatIv (x ^ 2) (ivSq a) := by
  unfold InRatIv ivSq at *
  by_cases h1 : 0 ≤ a.1
  · simp only [h1, ↓reduceIte]; push_cast
    have ha1R : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h1
    have hx0 : 0 ≤ x := le_trans ha1R hx.1
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.2 ≤ 0
    · simp only [h2, ↓reduceIte]; push_cast
      have ha2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
      have hx0 : x ≤ 0 := le_trans hx.2 ha2R
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [h2, ↓reduceIte]; push_cast
      refine ⟨sq_nonneg x, ?_⟩
      rcases le_or_gt 0 x with hxp | hxn
      · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
      · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)

lemma s3Q_bounds : (s3LoQ : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (s3HiQ : ℝ) ∧ (0 : ℚ) < s3LoQ := by
  rcases s3_bounds19 with ⟨hlo, hhi⟩
  have hs19 : (0 : ℝ) < (scale19 : ℝ) := scale19_real_pos
  refine ⟨?_, ?_, by unfold s3LoQ s3Lo19 scale19; norm_num⟩
  · unfold s3LoQ; push_cast; rw [div_le_iff₀ hs19]; linarith
  · unfold s3HiQ; push_cast; rw [le_div_iff₀ hs19]; linarith

lemma s3MulIv_sound {x : ℝ} {a : ℚ × ℚ} (hx : InRatIv x a) :
    InRatIv (Real.sqrt 3 * x) (s3MulIv a) := by
  rcases s3Q_bounds with ⟨hlo, hhi, hpos⟩
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold InRatIv s3MulIv at *; dsimp only
  constructor
  · by_cases ha1 : 0 ≤ a.1
    · simp only [ha1, ↓reduceIte]; push_cast
      have ha1R : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast ha1
      exact le_trans (mul_le_mul_of_nonneg_right hlo ha1R) (mul_le_mul_of_nonneg_left hx.1 hs3_pos.le)
    · simp only [ha1, ↓reduceIte]; push_cast; push Not at ha1
      have ha1R : (a.1 : ℝ) ≤ 0 := by exact_mod_cast ha1.le
      exact le_trans (mul_le_mul_of_nonpos_right hhi ha1R) (mul_le_mul_of_nonneg_left hx.1 hs3_pos.le)
  · by_cases ha2 : 0 ≤ a.2
    · simp only [ha2, ↓reduceIte]; push_cast
      have ha2R : (0 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha2
      exact le_trans (mul_le_mul_of_nonneg_left hx.2 hs3_pos.le) (mul_le_mul_of_nonneg_right hhi ha2R)
    · simp only [ha2, ↓reduceIte]; push_cast; push Not at ha2
      have ha2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast ha2.le
      exact le_trans (mul_le_mul_of_nonneg_left hx.2 hs3_pos.le) (mul_le_mul_of_nonpos_right hlo ha2R)

lemma hexNormIv_sound (m : Fin 6) :
    InRatIv ((hexNorm m) 0) (hexNormIv m).1 ∧
    InRatIv ((hexNorm m) 1) (hexNormIv m).2 := by
  rcases s3Q_bounds with ⟨hlo, hhi, _⟩
  fin_cases m
  · unfold hexNormIv InRatIv; simp [hexNorm, mkPt]
  · unfold hexNormIv InRatIv; simp [hexNorm, mkPt]; constructor <;> linarith
  · unfold hexNormIv InRatIv; simp [hexNorm, mkPt]; constructor <;> linarith
  · unfold hexNormIv InRatIv; simp [hexNorm, mkPt]
  · unfold hexNormIv InRatIv; simp [hexNorm, mkPt]; constructor <;> linarith
  · unfold hexNormIv InRatIv; simp [hexNorm, mkPt]; constructor <;> linarith

/-- Rational norm-bracket witness certifying one `(side, choice)` `QuerySpec`. -/
structure QueryWitness where
  factor : ℤ
  mHex : Fin 6
  lhLo : ℚ
  lhHi : ℚ
  lrLo : ℚ
  lrHi : ℚ
  deriving DecidableEq, Repr

/-- Four `QueryWitness` certificates (`choice = 0..3`) for a single target half-plane `h`. -/
structure SideChoicesWitness where
  w0 : QueryWitness
  w1 : QueryWitness
  w2 : QueryWitness
  w3 : QueryWitness
  deriving DecidableEq, Repr

def SideChoicesWitness.get (sw : SideChoicesWitness) (c : Fin 4) : QueryWitness :=
  match c.val with
  | 0 => sw.w0
  | 1 => sw.w1
  | 2 => sw.w2
  | _ => sw.w3

def verifyQuerySpecRow (h : RatHalfPlane) (qw : QueryWitness) (qs : QuerySpec) : Bool :=
  let nsq : ℚ := h.nx * h.nx + h.ny * h.ny
  if !((1 ≤ qw.factor) && (0 < qw.lhLo) && (qw.lhLo ≤ qw.lhHi) &&
       (0 < qw.lrLo) && (qw.lrLo ≤ qw.lrHi) &&
       (qw.lhLo * qw.lhLo ≤ nsq) && (nsq ≤ qw.lhHi * qw.lhHi)) then
    false
  else
    let nh0 := ivDivPos (h.nx, h.nx) qw.lhLo qw.lhHi
    let nh1 := ivDivPos (h.ny, h.ny) qw.lhLo qw.lhHi
    let hx := hexNormIv qw.mHex
    let r0 := ivSub (ivScale (qw.factor : ℚ) nh0) (ivScale ((qw.factor - 1 : ℤ) : ℚ) hx.1)
    let r1 := ivSub (ivScale (qw.factor : ℚ) nh1) (ivScale ((qw.factor - 1 : ℤ) : ℚ) hx.2)
    let rsq := ivAdd (ivSq r0) (ivSq r1)
    if !((qw.lrLo * qw.lrLo ≤ rsq.1) && (rsq.2 ≤ qw.lrHi * qw.lrHi)) then
      false
    else
      let q0 := ivDivPos r0 qw.lrLo qw.lrHi
      let q1 := ivDivPos r1 qw.lrLo qw.lrHi
      let s19Q : ℚ := (scale19 : ℚ)
      let gSQ : ℚ := (gridS : ℚ)
      let c0Iv := ivScale (-2 / 3) q0
      let c1Iv := ivAdd (ivScale (1 / 3) q0) (ivScale (-1 / 3) (s3MulIv q1))
      let c2Iv := ivAdd (ivScale (1 / 3) q0) (ivScale (1 / 3) (s3MulIv q1))
      let bh := ivDivPos (h.rhs, h.rhs) qw.lhLo qw.lhHi
      let fSub : ℚ := ((qw.factor - 1 : ℤ) : ℚ) / 2
      let numBeta := ivSub (ivScale (qw.factor : ℚ) bh) (fSub, fSub)
      let betaIv := ivDivPos numBeta qw.lrLo qw.lrHi
      ((qs.qx19 - 12 : ℚ) ≤ s19Q * q0.1) && (s19Q * q0.2 ≤ (qs.qx19 + 12 : ℚ)) &&
      ((qs.qy19 - 12 : ℚ) ≤ s19Q * q1.1) && (s19Q * q1.2 ≤ (qs.qy19 + 12 : ℚ)) &&
      ((qs.c0Lo : ℚ) ≤ gSQ * c0Iv.1) && (gSQ * c0Iv.2 ≤ (qs.c0Hi : ℚ)) &&
      ((qs.c1Lo : ℚ) ≤ gSQ * c1Iv.1) && (gSQ * c1Iv.2 ≤ (qs.c1Hi : ℚ)) &&
      ((qs.c2Lo : ℚ) ≤ gSQ * c2Iv.1) && (gSQ * c2Iv.2 ≤ (qs.c2Hi : ℚ)) &&
      ((qs.offLo : ℚ) ≤ gSQ * betaIv.1)

theorem verifyQuerySpecRow_sound (h : RatHalfPlane) (qw : QueryWitness) (qs : QuerySpec)
    (hok : verifyQuerySpecRow h qw qs = true) :
    ValidQuerySpec h qs := by
  unfold verifyQuerySpecRow at hok
  dsimp only at hok
  set nsq : ℚ := h.nx * h.nx + h.ny * h.ny
  by_cases hg1 : ((1 ≤ qw.factor) && (0 < qw.lhLo) && (qw.lhLo ≤ qw.lhHi) &&
       (0 < qw.lrLo) && (qw.lrLo ≤ qw.lrHi) &&
       (qw.lhLo * qw.lhLo ≤ nsq) && (nsq ≤ qw.lhHi * qw.lhHi)) = true
  · simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1
    rcases hg1 with ⟨⟨⟨⟨⟨⟨hf1, hlh0⟩, hlh_le⟩, hlr0⟩, hlr_le⟩, hlh_sq1⟩, hlh_sq2⟩
    set Lh : ℝ := Real.sqrt ((h.nx : ℝ) ^ 2 + (h.ny : ℝ) ^ 2)
    have hnsqR : (nsq : ℝ) = (h.nx : ℝ) ^ 2 + (h.ny : ℝ) ^ 2 := by dsimp [nsq]; push_cast; ring
    have hLh_nn : 0 ≤ Lh := Real.sqrt_nonneg _
    have hnsq_nn : 0 ≤ (h.nx : ℝ) ^ 2 + (h.ny : ℝ) ^ 2 := by positivity
    have hLh_sq : Lh ^ 2 = (nsq : ℝ) := by dsimp [Lh]; rw [Real.sq_sqrt hnsq_nn, hnsqR]
    have hlhLoR_pos : (0 : ℝ) < (qw.lhLo : ℝ) := by exact_mod_cast hlh0
    have hLh_bounds : (qw.lhLo : ℝ) ≤ Lh ∧ Lh ≤ (qw.lhHi : ℝ) := by
      have hhi_nn : (0 : ℝ) ≤ (qw.lhHi : ℝ) := le_trans hlhLoR_pos.le (by exact_mod_cast hlh_le)
      constructor
      · rw [← sq_le_sq₀ hlhLoR_pos.le hLh_nn, hLh_sq]
        have : (qw.lhLo * qw.lhLo : ℝ) ≤ (nsq : ℝ) := by exact_mod_cast hlh_sq1
        linarith [show (qw.lhLo : ℝ) ^ 2 = (qw.lhLo * qw.lhLo : ℝ) by ring]
      · rw [← sq_le_sq₀ hLh_nn hhi_nn, hLh_sq]
        have : (nsq : ℝ) ≤ (qw.lhHi * qw.lhHi : ℝ) := by exact_mod_cast hlh_sq2
        linarith [show (qw.lhHi : ℝ) ^ 2 = (qw.lhHi * qw.lhHi : ℝ) by ring]
    have hLh_pos : 0 < Lh := lt_of_lt_of_le hlhLoR_pos hLh_bounds.1
    set nh : Plane := mkPt ((h.nx : ℝ) / Lh) ((h.ny : ℝ) / Lh)
    set bhR : ℝ := (h.rhs : ℝ) / Lh
    set r : Plane := (qw.factor : ℝ) • nh - ((qw.factor - 1 : ℤ) : ℝ) • hexNorm qw.mHex
    set nh0 := ivDivPos (h.nx, h.nx) qw.lhLo qw.lhHi
    set nh1 := ivDivPos (h.ny, h.ny) qw.lhLo qw.lhHi
    set hx := hexNormIv qw.mHex
    set r0 := ivSub (ivScale (qw.factor : ℚ) nh0) (ivScale ((qw.factor - 1 : ℤ) : ℚ) hx.1)
    set r1 := ivSub (ivScale (qw.factor : ℚ) nh1) (ivScale ((qw.factor - 1 : ℤ) : ℚ) hx.2)
    set rsq := ivAdd (ivSq r0) (ivSq r1)
    by_cases hg2 : ((qw.lrLo * qw.lrLo ≤ rsq.1) && (rsq.2 ≤ qw.lrHi * qw.lrHi)) = true
    · simp only [hg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg2 hok
      rcases hg2 with ⟨hlr_sq1, hlr_sq2⟩
      have hnh0 : InRatIv (nh 0) nh0 := by
        have : nh 0 = (h.nx : ℝ) / Lh := by simp [nh, mkPt]
        rw [this]; exact ivDivPos_sound ⟨le_rfl, le_rfl⟩ hlh0 hLh_bounds
      have hnh1 : InRatIv (nh 1) nh1 := by
        have : nh 1 = (h.ny : ℝ) / Lh := by simp [nh, mkPt]
        rw [this]; exact ivDivPos_sound ⟨le_rfl, le_rfl⟩ hlh0 hLh_bounds
      rcases hexNormIv_sound qw.mHex with ⟨hhx0, hhx1⟩
      have hr0_iv : InRatIv (r 0) r0 := by
        have : r 0 = ((qw.factor : ℚ) : ℝ) * nh 0 - (((qw.factor - 1 : ℤ) : ℚ) : ℝ) * (hexNorm qw.mHex) 0 := by
          simp [r]
        rw [this]; exact ivSub_sound (ivScale_sound _ hnh0) (ivScale_sound _ hhx0)
      have hr1_iv : InRatIv (r 1) r1 := by
        have : r 1 = ((qw.factor : ℚ) : ℝ) * nh 1 - (((qw.factor - 1 : ℤ) : ℚ) : ℝ) * (hexNorm qw.mHex) 1 := by
          simp [r]
        rw [this]; exact ivSub_sound (ivScale_sound _ hnh1) (ivScale_sound _ hhx1)
      have hrsq_iv : InRatIv (‖r‖ ^ 2) rsq := by
        rw [norm_sq_eq_coords]; exact ivAdd_sound (ivSq_sound hr0_iv) (ivSq_sound hr1_iv)
      have hlrLoR_pos : (0 : ℝ) < (qw.lrLo : ℝ) := by exact_mod_cast hlr0
      have hLr_bounds : (qw.lrLo : ℝ) ≤ ‖r‖ ∧ ‖r‖ ≤ (qw.lrHi : ℝ) := by
        have hhi_nn : (0 : ℝ) ≤ (qw.lrHi : ℝ) := le_trans hlrLoR_pos.le (by exact_mod_cast hlr_le)
        constructor
        · rw [← sq_le_sq₀ hlrLoR_pos.le (norm_nonneg r)]
          have : ((qw.lrLo * qw.lrLo : ℚ) : ℝ) ≤ (rsq.1 : ℝ) := by exact_mod_cast hlr_sq1
          push_cast at this; linarith [hrsq_iv.1]
        · rw [← sq_le_sq₀ (norm_nonneg r) hhi_nn]
          have : (rsq.2 : ℝ) ≤ ((qw.lrHi * qw.lrHi : ℚ) : ℝ) := by exact_mod_cast hlr_sq2
          push_cast at this; linarith [hrsq_iv.2]
      have hLr_pos : 0 < ‖r‖ := lt_of_lt_of_le hlrLoR_pos hLr_bounds.1
      set q : Plane := (1 / ‖r‖) • r
      set β : ℝ := ((qw.factor : ℝ) * bhR - ((qw.factor - 1 : ℤ) : ℝ) * (1 / 2)) / ‖r‖
      have hq_norm : ‖q‖ = 1 := by
        dsimp [q]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel (ne_of_gt hLr_pos)]
      set q0 := ivDivPos r0 qw.lrLo qw.lrHi
      set q1 := ivDivPos r1 qw.lrLo qw.lrHi
      have hq0_iv : InRatIv (q 0) q0 := by
        have : q 0 = r 0 / ‖r‖ := by simp [q, div_eq_inv_mul]
        rw [this]; exact ivDivPos_sound hr0_iv hlr0 hLr_bounds
      have hq1_iv : InRatIv (q 1) q1 := by
        have : q 1 = r 1 / ‖r‖ := by simp [q, div_eq_inv_mul]
        rw [this]; exact ivDivPos_sound hr1_iv hlr0 hLr_bounds
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqxL, hqxH⟩, hqyL⟩, hqyH⟩, hc0L⟩, hc0H⟩, hc1L⟩, hc1H⟩, hc2L⟩, hc2H⟩, hoffL⟩
      have hqx_err : |(scale19 : ℝ) * q 0 - (qs.qx19 : ℝ)| ≤ 12 := by
        have h1 : ((qs.qx19 - 12 : ℚ) : ℝ) ≤ ((scale19 : ℚ) : ℝ) * (q0.1 : ℝ) := by exact_mod_cast hqxL
        have h2 : ((scale19 : ℚ) : ℝ) * (q0.2 : ℝ) ≤ ((qs.qx19 + 12 : ℚ) : ℝ) := by exact_mod_cast hqxH
        have hm1 := mul_le_mul_of_nonneg_left hq0_iv.1 scale19_real_pos.le
        have hm2 := mul_le_mul_of_nonneg_left hq0_iv.2 scale19_real_pos.le
        push_cast at h1 h2; rw [abs_le]; constructor <;> linarith
      have hqy_err : |(scale19 : ℝ) * q 1 - (qs.qy19 : ℝ)| ≤ 12 := by
        have h1 : ((qs.qy19 - 12 : ℚ) : ℝ) ≤ ((scale19 : ℚ) : ℝ) * (q1.1 : ℝ) := by exact_mod_cast hqyL
        have h2 : ((scale19 : ℚ) : ℝ) * (q1.2 : ℝ) ≤ ((qs.qy19 + 12 : ℚ) : ℝ) := by exact_mod_cast hqyH
        have hm1 := mul_le_mul_of_nonneg_left hq1_iv.1 scale19_real_pos.le
        have hm2 := mul_le_mul_of_nonneg_left hq1_iv.2 scale19_real_pos.le
        push_cast at h1 h2; rw [abs_le]; constructor <;> linarith
      have hc0_iv : InRatIv ((-2 / 3) * ⟪q, hexNorm 0⟫) (ivScale (-2 / 3) q0) := by
        have : (-2 / 3 : ℝ) * ⟪q, hexNorm 0⟫ = ((-2 / 3 : ℚ) : ℝ) * q 0 := by
          rw [inner_eq_coords]; simp [hexNorm, mkPt]
        rw [this]; exact ivScale_sound (-2 / 3) hq0_iv
      have hc1_iv : InRatIv ((-2 / 3) * ⟪q, hexNorm 2⟫)
          (ivAdd (ivScale (1 / 3) q0) (ivScale (-1 / 3) (s3MulIv q1))) := by
        have : (-2 / 3 : ℝ) * ⟪q, hexNorm 2⟫ =
            ((1 / 3 : ℚ) : ℝ) * q 0 + ((-1 / 3 : ℚ) : ℝ) * (Real.sqrt 3 * q 1) := by
          rw [inner_eq_coords]; simp [hexNorm, mkPt]; ring
        rw [this]
        exact ivAdd_sound (ivScale_sound (1 / 3) hq0_iv) (ivScale_sound (-1 / 3) (s3MulIv_sound hq1_iv))
      have hc2_iv : InRatIv ((-2 / 3) * ⟪q, hexNorm 4⟫)
          (ivAdd (ivScale (1 / 3) q0) (ivScale (1 / 3) (s3MulIv q1))) := by
        have : (-2 / 3 : ℝ) * ⟪q, hexNorm 4⟫ =
            ((1 / 3 : ℚ) : ℝ) * q 0 + ((1 / 3 : ℚ) : ℝ) * (Real.sqrt 3 * q 1) := by
          rw [inner_eq_coords]; simp [hexNorm, mkPt]; ring
        rw [this]
        exact ivAdd_sound (ivScale_sound (1 / 3) hq0_iv) (ivScale_sound (1 / 3) (s3MulIv_sound hq1_iv))
      have hS_nn : (0 : ℝ) ≤ (gridS : ℝ) := gridS_real_pos.le
      have hbh_iv : InRatIv bhR (ivDivPos (h.rhs, h.rhs) qw.lhLo qw.lhHi) :=
        ivDivPos_sound ⟨le_rfl, le_rfl⟩ hlh0 hLh_bounds
      have hbeta_iv : InRatIv β
          (ivDivPos (ivSub (ivScale (qw.factor : ℚ) (ivDivPos (h.rhs, h.rhs) qw.lhLo qw.lhHi))
            (((qw.factor - 1 : ℤ) : ℚ) / 2, ((qw.factor - 1 : ℤ) : ℚ) / 2)) qw.lrLo qw.lrHi) := by
        have hnum : ((qw.factor : ℝ) * bhR - ((qw.factor - 1 : ℤ) : ℝ) * (1 / 2)) =
            ((qw.factor : ℚ) : ℝ) * bhR - ((((qw.factor - 1 : ℤ) : ℚ) / 2 : ℚ) : ℝ) := by
          push_cast; ring
        dsimp [β]; rw [hnum]
        exact ivDivPos_sound (ivSub_sound (ivScale_sound _ hbh_iv) ⟨le_rfl, le_rfl⟩) hlr0 hLr_bounds
      refine ⟨q, β, hq_norm, hqx_err, hqy_err, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : ((qs.c0Lo : ℚ) : ℝ) ≤ ((gridS : ℚ) : ℝ) * ((ivScale (-2 / 3) q0).1 : ℝ) := by exact_mod_cast hc0L
        push_cast at h1; linarith [mul_le_mul_of_nonneg_left hc0_iv.1 hS_nn]
      · have h2 : ((gridS : ℚ) : ℝ) * ((ivScale (-2 / 3) q0).2 : ℝ) ≤ ((qs.c0Hi : ℚ) : ℝ) := by exact_mod_cast hc0H
        push_cast at h2; linarith [mul_le_mul_of_nonneg_left hc0_iv.2 hS_nn]
      · have h1 : ((qs.c1Lo : ℚ) : ℝ) ≤ (((gridS : ℚ) * (ivAdd (ivScale (1 / 3) q0) (ivScale (-1 / 3) (s3MulIv q1))).1 : ℚ) : ℝ) := by exact_mod_cast hc1L
        push_cast at h1; linarith [mul_le_mul_of_nonneg_left hc1_iv.1 hS_nn]
      · have h2 : (((gridS : ℚ) * (ivAdd (ivScale (1 / 3) q0) (ivScale (-1 / 3) (s3MulIv q1))).2 : ℚ) : ℝ) ≤ ((qs.c1Hi : ℚ) : ℝ) := by exact_mod_cast hc1H
        push_cast at h2; linarith [mul_le_mul_of_nonneg_left hc1_iv.2 hS_nn]
      · have h1 : ((qs.c2Lo : ℚ) : ℝ) ≤ (((gridS : ℚ) * (ivAdd (ivScale (1 / 3) q0) (ivScale (1 / 3) (s3MulIv q1))).1 : ℚ) : ℝ) := by exact_mod_cast hc2L
        push_cast at h1; linarith [mul_le_mul_of_nonneg_left hc2_iv.1 hS_nn]
      · have h2 : (((gridS : ℚ) * (ivAdd (ivScale (1 / 3) q0) (ivScale (1 / 3) (s3MulIv q1))).2 : ℚ) : ℝ) ≤ ((qs.c2Hi : ℚ) : ℝ) := by exact_mod_cast hc2H
        push_cast at h2; linarith [mul_le_mul_of_nonneg_left hc2_iv.2 hS_nn]
      · set bIv := ivDivPos (ivSub (ivScale (qw.factor : ℚ) (ivDivPos (h.rhs, h.rhs) qw.lhLo qw.lhHi))
            (((qw.factor - 1 : ℤ) : ℚ) / 2, ((qw.factor - 1 : ℤ) : ℚ) / 2)) qw.lrLo qw.lrHi
        have hb1 : (bIv.1 : ℝ) ≤ β := hbeta_iv.1
        have h1 : (qs.offLo : ℝ) ≤ (gridS : ℝ) * (bIv.1 : ℝ) := by
          have hq : (qs.offLo : ℚ) ≤ (gridS : ℚ) * bIv.1 := hoffL
          have hR : ((qs.offLo : ℚ) : ℝ) ≤ (((gridS : ℚ) * bIv.1 : ℚ) : ℝ) := by exact_mod_cast hq
          simpa only [Rat.cast_intCast, Rat.cast_mul] using hR
        linarith [mul_le_mul_of_nonneg_left hb1 hS_nn]
      · intro K' hne hcomp hhexK' hsup_q p hp
        have hf_pos : (0 : ℝ) < (qw.factor : ℝ) := by
          have : (1 : ℝ) ≤ (qw.factor : ℝ) := by exact_mod_cast hf1
          linarith
        have hf1_nn : (0 : ℝ) ≤ ((qw.factor - 1 : ℤ) : ℝ) := by
          have : (0 : ℤ) ≤ qw.factor - 1 := by omega
          exact_mod_cast this
        have hr_decomp : (qw.factor : ℝ) • nh =
            ((qw.factor - 1 : ℤ) : ℝ) • hexNorm qw.mHex + ‖r‖ • q := by
          dsimp [q, r]
          rw [smul_smul, mul_one_div_cancel (ne_of_gt hLr_pos), one_smul, add_sub_cancel]
        have hsup_f : (qw.factor : ℝ) * supportFun K' nh ≤ (qw.factor : ℝ) * bhR := by
          have h1 : (qw.factor : ℝ) * supportFun K' nh = supportFun K' ((qw.factor : ℝ) • nh) :=
            (supportFun_smul hne hcomp hf_pos.le _).symm
          rw [h1, hr_decomp]
          calc supportFun K' (((qw.factor - 1 : ℤ) : ℝ) • hexNorm qw.mHex + ‖r‖ • q)
            _ ≤ supportFun K' (((qw.factor - 1 : ℤ) : ℝ) • hexNorm qw.mHex) + supportFun K' (‖r‖ • q) :=
              supportFun_add_le hne hcomp _ _
            _ = ((qw.factor - 1 : ℤ) : ℝ) * supportFun K' (hexNorm qw.mHex) + ‖r‖ * supportFun K' q := by
              rw [supportFun_smul hne hcomp hf1_nn, supportFun_smul hne hcomp hLr_pos.le]
            _ ≤ ((qw.factor - 1 : ℤ) : ℝ) * (1 / 2) + ‖r‖ * β := by
              rw [hhexK' qw.mHex]
              exact add_le_add_right (mul_le_mul_of_nonneg_left hsup_q hLr_pos.le) _
            _ = (qw.factor : ℝ) * bhR := by
              dsimp [β]; field_simp [ne_of_gt hLr_pos]; ring
        have hsup_nh : supportFun K' nh ≤ bhR := le_of_mul_le_mul_left hsup_f hf_pos
        have hp_nh : ⟪p, nh⟫ ≤ bhR := le_trans (le_supportFun hcomp hp nh) hsup_nh
        rw [inner_eq_coords] at hp_nh
        have hp_eq : p 0 * ((h.nx : ℝ) / Lh) + p 1 * ((h.ny : ℝ) / Lh) ≤ (h.rhs : ℝ) / Lh := by
          simpa [nh, mkPt, bhR] using hp_nh
        have hmul := mul_le_mul_of_nonneg_right hp_eq hLh_pos.le
        have hcancel : (p 0 * ((h.nx : ℝ) / Lh) + p 1 * ((h.ny : ℝ) / Lh)) * Lh = evalHalfPlane h p := by
          unfold evalHalfPlane; field_simp [ne_of_gt hLh_pos]
        have hrhs_c : ((h.rhs : ℝ) / Lh) * Lh = (h.rhs : ℝ) := div_mul_cancel₀ _ (ne_of_gt hLh_pos)
        linarith
    · have hf : ((qw.lrLo * qw.lrLo ≤ rsq.1) && (rsq.2 ≤ qw.lrHi * qw.lrHi)) = false :=
        Bool.eq_false_iff.mpr hg2
      simp [hf] at hok
  · have hf : ((1 ≤ qw.factor) && (0 < qw.lhLo) && (qw.lhLo ≤ qw.lhHi) &&
       (0 < qw.lrLo) && (qw.lrLo ≤ qw.lrHi) &&
       (qw.lhLo * qw.lhLo ≤ nsq) && (nsq ≤ qw.lhHi * qw.lhHi)) = false :=
      Bool.eq_false_iff.mpr hg1
    simp [hf] at hok

def verifySideChoicesRow (h : RatHalfPlane) (sw : SideChoicesWitness) (sc : SideChoices) : Bool :=
  verifyQuerySpecRow h sw.w0 sc.ch0 &&
  verifyQuerySpecRow h sw.w1 sc.ch1 &&
  verifyQuerySpecRow h sw.w2 sc.ch2 &&
  verifyQuerySpecRow h sw.w3 sc.ch3

def verifySideChoicesTable : List RatHalfPlane → List SideChoicesWitness → List SideChoices → Bool
  | [], [], [] => true
  | h :: hs, sw :: sws, sc :: scs =>
    verifySideChoicesRow h sw sc && verifySideChoicesTable hs sws scs
  | _, _, _ => false

theorem verifySideChoicesTable_sound
    (planes : List RatHalfPlane) (wits : List SideChoicesWitness) (table : List SideChoices)
    (hok : verifySideChoicesTable planes wits table = true) :
    List.Forall₂ ValidSideChoices planes table := by
  induction planes generalizing wits table with
  | nil =>
    cases wits with
    | nil =>
      cases table with
      | nil => exact List.Forall₂.nil
      | cons _ _ => simp [verifySideChoicesTable] at hok
    | cons _ _ => simp [verifySideChoicesTable] at hok
  | cons h hs ih =>
    cases wits with
    | nil => simp [verifySideChoicesTable] at hok
    | cons sw sws =>
      cases table with
      | nil => simp [verifySideChoicesTable] at hok
      | cons sc scs =>
        unfold verifySideChoicesTable verifySideChoicesRow at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, htail⟩
        refine List.Forall₂.cons ?_ (ih sws scs htail)
        intro c; fin_cases c
        · exact verifyQuerySpecRow_sound h sw.w0 sc.ch0 h0
        · exact verifyQuerySpecRow_sound h sw.w1 sc.ch1 h1
        · exact verifyQuerySpecRow_sound h sw.w2 sc.ch2 h2
        · exact verifyQuerySpecRow_sound h sw.w3 sc.ch3 h3

end TruthMines.LebesgueUniversalCovering
