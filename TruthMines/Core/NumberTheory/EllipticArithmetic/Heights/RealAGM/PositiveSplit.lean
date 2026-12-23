/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.Transport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.Sequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bost–Mestre’s inverse AGM chain and a certified interval on the positive real chart -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

open WeierstrassCurve
open Filter
open scoped Matrix Topology BigOperators NNReal
open TateKummer

noncomputable section

private theorem split_gauge_exact (s t : ℝ) (X : Fin 2 → ℝ) :
    (duplicationLift (rootModel (s+t) (s*t)) X) 0 +
      s * (duplicationLift (rootModel (s+t) (s*t)) X) 1 =
      ((X 0 + s * X 1) ^ 2 - s * (s-t) * X 1 ^ 2) ^ 2 := by
  rw [rootModel_duplication]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

private def splitLinGauge (s : ℝ) (X : Fin 2 → ℝ) : ℝ := X 0 + s*X 1

private theorem splitLinGauge_pos (s : ℝ) (hs : 0 < s) (X : Fin 2 → ℝ)
    (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) (hn : X ≠ 0) : 0 < splitLinGauge s X := by
  unfold splitLinGauge
  by_cases H : X 0 = 0
  · have hP : 0 < X 1 := lt_of_le_of_ne h1 (by
      intro hh
      apply hn
      ext j
      fin_cases j <;> simp [H,hh.symm])
    rw [H,zero_add]
    exact mul_pos hs hP
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne h0 (Ne.symm H)) (mul_nonneg hs.le h1)

/-- The entire nonnegative coordinate cone, not only representatives of
curve points, is stable under the quartics. -/
private theorem splitDup_nonnegative (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (X : Fin 2 → ℝ) (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) :
    0 ≤ (duplicationLift (rootModel (s+t) (s*t)) X) 0 ∧
    0 ≤ (duplicationLift (rootModel (s+t) (s*t)) X) 1 := by
  rw [rootModel_duplication]
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
  exact ⟨sq_nonneg _, by positivity⟩

private theorem splitGauge_distortion (s t : ℝ) (ht : 0 < t) (hst : t ≤ s)
    (X : Fin 2 → ℝ) (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) (hn : X ≠ 0) :
    2 * Real.log (t/s) + 4 * Real.log (splitLinGauge s X) ≤
      Real.log (splitLinGauge s (duplicationLift (rootModel (s+t) (s*t)) X)) ∧
    Real.log (splitLinGauge s (duplicationLift (rootModel (s+t) (s*t)) X)) ≤
      4 * Real.log (splitLinGauge s X) := by
  have hs : 0 < s := ht.trans_le hst
  have hp := splitLinGauge_pos s hs X h0 h1 hn
  let A := splitLinGauge s X ^ 2
  let B := s*(s-t)*(X 1)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : (s*X 1)^2 ≤ A := by
    dsimp [A]
    gcongr
    unfold splitLinGauge
    linarith
  have hBB : B ≤ (1-t/s)*A := by
    have hC : 0 ≤ 1-t/s := sub_nonneg.mpr ((div_le_one hs).mpr hst)
    calc
      B = (1-t/s)*(s*X 1)^2 := by dsimp [B]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hA hC
  have hLo : (t/s)*A ≤ A-B := by linarith
  have hHi : A-B ≤ A := by linarith
  have hLoPos : 0 < (t/s)*A := by dsimp [A]; positivity
  have heq : splitLinGauge s (duplicationLift (rootModel (s+t) (s*t)) X) = (A-B)^2 :=
    split_gauge_exact s t X
  rw [heq]
  have hl := Real.log_le_log (show 0 < ((t/s)*A)^2 by positivity)
    (pow_le_pow_left₀ hLoPos.le hLo 2)
  have hu := Real.log_le_log (show 0 < (A-B)^2 by
    exact pow_pos (hLoPos.trans_le hLo) _) (pow_le_pow_left₀ (hLoPos.le.trans hLo) hHi 2)
  dsimp only [A] at hl hu
  rw [Real.log_pow, Real.log_mul (div_pos ht hs).ne' (pow_pos hp 2).ne',
      Real.log_pow] at hl
  have hr : Real.log ((splitLinGauge s X ^ 2)^2) = 4 * Real.log (splitLinGauge s X) := by
    simp only [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hr] at hu
  exact ⟨by linarith only [hl], hu⟩

private theorem gauge_radius_bounds (s : ℝ) (hs : 0 < s) (X : Fin 2 → ℝ)
    (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) :
    (min 1 s) * radius (NormedField.toAbsoluteValue ℝ) X ≤ splitLinGauge s X ∧
      splitLinGauge s X ≤ (1+s) * radius (NormedField.toAbsoluteValue ℝ) X := by
  rw [radius_fin_two]
  change min 1 s * max ‖X 0‖ ‖X 1‖ ≤ splitLinGauge s X ∧ splitLinGauge s X ≤ (1+s)* max ‖X 0‖ ‖X 1‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg h1]
  constructor
  · by_cases H : X 0 ≤ X 1
    · rw [max_eq_right H]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h1).trans (by
        unfold splitLinGauge
        linarith)
    · rw [max_eq_left (le_of_not_ge H)]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h0).trans (by
        unfold splitLinGauge
        nlinarith [mul_nonneg hs.le h1])
  · calc
      splitLinGauge s X ≤ max (X 0) (X 1) + s * max (X 0) (X 1) :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le)
      _ = _ := by ring

/-- The real nonnegative x-coordinate of the point lifted through one Bost–Mestre stage. -/
def agmPreimage (a b x : ℝ) : ℝ :=
  (x-a*b+Real.sqrt ((x+a^2)*(x+b^2)))/2

private theorem agmPreimage_nonneg_eval (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) :
    0 ≤ agmPreimage a b x ∧
    agmPreimage a b x*(agmPreimage a b x+a*b)/(agmPreimage a b x+((a+b)/2)^2) = x := by
  let w := Real.sqrt ((x+a^2)*(x+b^2))
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have heq : w^2 = (x+a^2)*(x+b^2) := Real.sq_sqrt (by positivity)
  have hd : (x+a^2)*(x+b^2) = (x-a*b)^2+4*((a+b)/2)^2*x := by ring
  have hwLo : 0 ≤ x-a*b+w := by
    by_contra! h
    have hprod : 0 < (a*b-x-w)*(a*b-x+w) :=
      mul_pos (by linarith) (by linarith)
    have hnn : 0 ≤ 4*((a+b)/2)^2*x := by positivity
    nlinarith only [heq,hd,hprod,hnn]
  have hy : 0 ≤ agmPreimage a b x := div_nonneg hwLo (by norm_num)
  refine ⟨hy,?_⟩
  have hden : 0 < agmPreimage a b x+((a+b)/2)^2 := by positivity
  apply (div_eq_iff hden.ne').mpr
  change ((x-a*b+w)/2)*((x-a*b+w)/2+a*b) =
    x*((x-a*b+w)/2+((a+b)/2)^2)
  nlinarith only [heq,hd]

private theorem splitGauge_log_radius (s : ℝ) (hs : 0 < s) (X : Fin 2 → ℝ)
    (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) (hn : X ≠ 0) :
    |Real.log (splitLinGauge s X) -
        Real.log (radius (NormedField.toAbsoluteValue ℝ) X)| ≤
      max (-Real.log (min 1 s)) (Real.log (1+s)) := by
  obtain ⟨hl,hu⟩ := gauge_radius_bounds s hs X h0 h1
  have hp := radius_pos (NormedField.toAbsoluteValue ℝ) hn
  have hm := lt_min zero_lt_one hs
  have h1s : 0 < 1+s := by positivity
  have hl' := Real.log_le_log (mul_pos hm hp) hl
  have hu' := Real.log_le_log (splitLinGauge_pos s hs X h0 h1 hn) hu
  rw [Real.log_mul hm.ne' hp.ne'] at hl'
  rw [Real.log_mul h1s.ne' hp.ne'] at hu'
  rw [abs_le]
  exact ⟨by linarith only [hl', le_max_left (-Real.log (min 1 s)) (Real.log (1+s))],
    by linarith only [hu', le_max_right (-Real.log (min 1 s)) (Real.log (1+s))]⟩

private theorem realSplit_localTateBounds (s t : ℝ) (ht : 0 < t) (hst : t ≤ s)
    [hw : (rootModel (s+t) (s*t)).IsElliptic]
    (P : (rootModel (s+t) (s*t)).toAffine.Point)
    (h0 : 0 ≤ P.xRep 0) (h1 : 0 ≤ P.xRep 1) :
    Real.log (splitLinGauge s P.xRep) + (2/3 : ℝ)*Real.log (t/s) ≤
        2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ P ∧
      2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ P ≤
        Real.log (splitLinGauge s P.xRep) := by
  let v := NormedField.toAbsoluteValue ℝ
  let W := rootModel (s+t) (s*t)
  have hs : 0 < s := ht.trans_le hst
  let R (n : ℕ) := (duplicationLift W)^[n] P.xRep
  have hR (n : ℕ) : R (n+1) = duplicationLift W (R n) := Function.iterate_succ_apply' _ _ _
  have hRcone (n : ℕ) : 0 ≤ R n 0 ∧ 0 ≤ R n 1 := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      rw [hR]
      exact splitDup_nonnegative s t hs.le ht.le _ ih.1 ih.2
  let F (n : ℕ) := (1/4 : ℝ)^n*Real.log (splitLinGauge s (R n))
  let G (n : ℕ) := (1/4 : ℝ)^n*Real.log (radius v (R n))
  have hG : Tendsto G atTop (𝓝 (2*localNumberFieldNeronTateHeight v W P)) :=
    orbitLog_tendsto v W P
  have hF0 : F 0 = Real.log (splitLinGauge s P.xRep) := by simp [F,R]
  have hE := scaled_error_tendsto_zero (g := fun n ↦
    Real.log (splitLinGauge s (R n)) - Real.log (radius v (R n)))
    (C := max (-Real.log (min 1 s)) (Real.log (1+s))) (fun n ↦
      splitGauge_log_radius s hs _ (hRcone n).1 (hRcone n).2
        (iterate_duplicationLift_xRep_ne_zero W P n))
  have hDiff : Tendsto (fun n ↦ F n - G n) atTop (𝓝 0) := by
    convert hE using 1
    funext n
    unfold F G orbitFactor
    ring
  have hF : Tendsto F atTop (𝓝 (2*localNumberFieldNeronTateHeight v W P)) := by
    have h := hDiff.add hG
    change Tendsto (fun n ↦ (F n-G n)+G n) atTop (𝓝 (0+2*localNumberFieldNeronTateHeight v W P)) at h
    simpa only [sub_add_cancel,zero_add] using h
  have hStep (n : ℕ) :
      F n + 2*(1/4 : ℝ)^(n+1)*Real.log (t/s) ≤ F (n+1) ∧ F (n+1) ≤ F n := by
    have hD := splitGauge_distortion s t ht hst _ (hRcone n).1 (hRcone n).2 (iterate_duplicationLift_xRep_ne_zero W P n)
    unfold F
    rw [hR]
    have hq : (1/4 : ℝ)^n = 4*(1/4 : ℝ)^(n+1) := by rw [pow_succ]; ring
    constructor
    · rw [hq]
      calc
        _ = (1/4 : ℝ)^(n+1)*(2*Real.log (t/s)+4*Real.log (splitLinGauge s (R n))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hD.1 (by positivity)
    · rw [hq]
      calc
        _ ≤ (1/4 : ℝ)^(n+1)*(4*Real.log (splitLinGauge s (R n))) :=
          mul_le_mul_of_nonneg_left hD.2 (by positivity)
        _ = _ := by ring
  have hRange (n : ℕ) : F 0 + (2/3 : ℝ)*(1-(1/4 : ℝ)^n)*Real.log (t/s) ≤ F n ∧
      F n ≤ F 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨?_,(hStep n).2.trans ih.2⟩
      calc
        _ = F 0 +(2/3 : ℝ)*(1-(1/4 : ℝ)^n)*Real.log (t/s) +
              2*(1/4 : ℝ)^(n+1)*Real.log (t/s) := by rw [pow_succ]; ring
        _ ≤ F n + 2*(1/4 : ℝ)^(n+1)*Real.log (t/s) := add_le_add ih.1 le_rfl
        _ ≤ _ := (hStep n).1
  have hlog : Real.log (t/s) ≤ 0 := Real.log_nonpos (div_pos ht hs).le ((div_le_one hs).mpr hst)
  have hlo (n : ℕ) : Real.log (splitLinGauge s P.xRep)+(2/3:ℝ)*Real.log (t/s) ≤ F n := by
    rw [← hF0]
    have hn : 0 ≤ (1/4:ℝ)^n := by positivity
    exact (show F 0 + (2/3:ℝ)*Real.log (t/s) ≤
      F 0+(2/3:ℝ)*(1-(1/4:ℝ)^n)*Real.log (t/s) by
        nlinarith only [mul_nonneg hn (neg_nonneg.mpr hlog)]).trans (hRange n).1
  exact ⟨ge_of_tendsto hF (.of_forall hlo), le_of_tendsto hF (.of_forall (fun n ↦
    (hRange n).2.trans hF0.le))⟩

private def splitShift (s : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ := ![X 0+s*X 1,X 1]

private def splitQuot (s t : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  rootQuot (t-2*s) (s*(s-t)) (splitShift s X)

private theorem splitQuot_eval (s t : ℝ) (X : Fin 2 → ℝ) :
    splitQuot s t X = ![X 0*(X 0+t*X 1),X 1*(X 0+s*X 1)] := by
  funext i
  fin_cases i <;> simp [splitQuot,rootQuot,splitShift] <;> ring

private theorem splitShift_ne_zero (s : ℝ) {X : Fin 2 → ℝ} (hX : X ≠ 0) :
    splitShift s X ≠ 0 := by
  intro hZ
  have h1 : X 1 = 0 := by simpa [splitShift] using congrFun hZ (1:Fin 2)
  have h0 : X 0 = 0 := by simpa [splitShift,h1] using congrFun hZ (0:Fin 2)
  exact hX (by ext i; fin_cases i <;> simp [h0,h1])

private theorem splitQuot_semiconjugate (s t : ℝ) (X : Fin 2 → ℝ) :
    splitQuot s t (duplicationLift (rootModel (s+t) (s*t)) X) =
      duplicationLift (rootModel (4*s-2*t) (t^2)) (splitQuot s t X) := by
  have hS : splitShift s (duplicationLift (rootModel (s+t) (s*t)) X) =
      duplicationLift (rootModel (t-2*s) (s*(s-t))) (splitShift s X) :=
    split_translate_semiconjugate s t X
  rw [splitQuot,hS,rootQuot_semiconjugate]
  have h0 : -2*(t-2*s) = 4*s-2*t := by ring
  have h1 : (t-2*s)^2-4*(s*(s-t))=t^2 := by ring
  rw [h0,h1]
  rfl

private theorem splitQuot_log_distortion (s t : ℝ) (ht : 0 < t) (hst : t < s) :
    ∃ C : ℝ, ∀ X, X ≠ 0 →
      |Real.log (radius (NormedField.toAbsoluteValue ℝ) (splitQuot s t X)) -
        (2:ℝ)*Real.log (radius (NormedField.toAbsoluteValue ℝ) X)| ≤ C := by
  refine homMap_log_distortion (splitQuot s t) 2 ?_ ?_ ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [splitQuot_eval] <;> fun_prop
  · intro X hX
    exact rootQuot_ne_zero _ _ (mul_ne_zero (ht.trans hst).ne' (sub_pos.mpr hst).ne')
      (splitShift_ne_zero s hX)
  · intro c X
    rw [splitQuot_eval,splitQuot_eval]
    ext i
    fin_cases i <;> simp <;> ring

private theorem agm_target_model (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    rootModel (4*((a+b)/2)^2 - 2*(Real.sqrt (a*b))^2) (((Real.sqrt (a*b))^2)^2) =
      splitModel a b := by
  rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]
  unfold splitModel
  congr 1 <;> ring

private theorem agm_one_step_native (a b x : ℝ) (hb : 0 < b) (hba : b < a) (hx : 0 ≤ x)
    (P : (splitModel a b).toAffine.Point)
    (Q : (splitModel ((a+b)/2) (Real.sqrt (a*b))).toAffine.Point)
    (hP : P.xRep = ![x,1]) (hQ : Q.xRep = ![agmPreimage a b x,1]) :
    2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ P =
      2*(2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ Q) -
        Real.log (agmPreimage a b x+((a+b)/2)^2) := by
  have ha := hb.trans hba
  let A := (a+b)/2
  let B := Real.sqrt (a*b)
  let Y := agmPreimage a b x
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hBA : B < A := by
    have hb2 : B^2 = a*b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
    have ha2 : A^2 = (a+b)^2/4 := by dsimp [A]; ring
    by_contra! h
    have hh := pow_le_pow_left₀ hA.le h 2
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hba.ne')]
  let s := A^2
  let t := B^2
  have ht : 0 < t := sq_pos_of_pos hB
  have hst : t < s := pow_lt_pow_left₀ hBA hB.le (by decide)
  let _ : (splitModel a b).IsElliptic := splitProper a b hb hba
  let _ : (splitModel A B).IsElliptic := splitProper A B hB hBA
  obtain ⟨hn,hx'⟩ := agmPreimage_nonneg_eval a b x ha hb hx
  let c := Y+s
  have hc : 0 < c := add_pos_of_nonneg_of_pos hn (sq_pos_of_pos hA)
  have hEq : Y*(Y+t) = x*c := by
    have ht' : t = a*b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
    rw [ht']
    exact (div_eq_iff hc.ne').mp hx'
  have hQP : splitQuot s t Q.xRep = c • P.xRep := by
    rw [hP,hQ,splitQuot_eval]
    ext i
    fin_cases i
    · simpa [show x*c = c*x by ring] using hEq
    · simp [c,Y]
  have hΦ (X : Fin 2 → ℝ) :
      splitQuot s t (duplicationLift (splitModel A B) X) =
        duplicationLift (splitModel a b) (splitQuot s t X) := by
    change splitQuot s t (duplicationLift (rootModel (s+t) (s*t)) X) = _
    rw [splitQuot_semiconjugate, agm_target_model a b ha hb]
  obtain ⟨C,hC⟩ := splitQuot_log_distortion s t ht hst
  have hT := tateHeight_semiconjugacy (NormedField.toAbsoluteValue ℝ) (splitModel A B)
    (splitModel a b) Q P (splitQuot s t) 2 C c hc.ne' hQP hΦ hC
  change Real.log ‖c‖ + _ = _ at hT
  rw [Real.norm_eq_abs,abs_of_pos hc] at hT
  change _ = _ - Real.log c
  linarith only [hT]

/-- The real x-coordinate along the Bost–Mestre inverse chain. -/
def xStage (b a : ℝ≥0) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => agmPreimage (aStage b a n) (bStage b a n) (xStage b a x n)

private theorem xStage_nonneg (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ xStage b a x n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h := bStage_pos_lt b a hb hba n
    exact (agmPreimage_nonneg_eval _ _ _ (h.1.trans h.2) h.1 ih).1

private def stagePoint (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (stageModel b a n).toAffine.Point := by
  letI : (rootModel (aStage b a n ^ 2 + bStage b a n ^ 2)
      (aStage b a n ^ 2 * bStage b a n ^ 2)).IsElliptic := stageModel_isElliptic b a hb hba n
  have h := bStage_pos_lt b a hb hba n
  exact splitPoint _ _ _ (sq_pos_of_pos (h.1.trans h.2)) (sq_pos_of_pos h.1)
    (xStage_nonneg b a hb hba x hx n)

private theorem stagePoint_rep (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (stagePoint b a hb hba x hx n).xRep = ![xStage b a x n,1] := rfl

/-- The log of the shifted real x-coordinate used by the Bost–Mestre finite sum. -/
def stageLog (b a : ℝ≥0) (x : ℝ) (n : ℕ) : ℝ :=
  Real.log (xStage b a x n+(aStage b a n)^2)

private def stageHeight (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : ℝ :=
  2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _
    (stagePoint b a hb hba x hx n)

private theorem stageHeight_succ (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    stageHeight b a hb hba x hx n =
      2*stageHeight b a hb hba x hx (n+1) - stageLog b a x (n+1) := by
  let A := aStage b a n
  let B := bStage b a n
  let X := xStage b a x n
  have hW : stageModel b a (n+1) = splitModel ((A+B)/2) (Real.sqrt (A*B)) := by
    unfold stageModel
    rw [aStage_succ,bStage_succ]
  let P := stagePoint b a hb hba x hx n
  let Q := affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hW)
    (stagePoint b a hb hba x hx (n+1))
  have hP : P.xRep = ![X,1] := stagePoint_rep b a hb hba x hx n
  have hQ : Q.xRep = ![agmPreimage A B X,1] := by
    change (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hW) _).xRep = _
    rw [xRep_affineCurveEqPointEquiv hW,stagePoint_rep]
    rfl
  have h := bStage_pos_lt b a hb hba n
  have hE := agm_one_step_native A B X h.1 h.2
    (xStage_nonneg b a hb hba x hx n) P Q hP hQ
  change _ = 2*(2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _
    (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hW) (stagePoint b a hb hba x hx (n+1)))) - _ at hE
  rw [localHeight_affineCurveEqPointEquiv _ hW] at hE
  unfold stageHeight stageLog
  rw [aStage_succ]
  exact hE

/-- The finite Bost–Mestre logarithmic expression on the positive split chart.
For `N ≥ 1`, collecting the final summand gives
`2^(N-1) * L_N - ∑_{j=1}^{N-1} 2^(j-1) * L_j`, with `L_j = stageLog … j`. -/
def agmApprox (b a : ℝ≥0) (x : ℝ) (N : ℕ) : ℝ :=
  (2:ℝ)^N * stageLog b a x N -
    ∑ j ∈ Finset.range N, (2:ℝ)^j * stageLog b a x (j+1)

private theorem stageHeight_telescope (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    stageHeight b a hb hba x hx 0 =
      (2:ℝ)^n * stageHeight b a hb hba x hx n -
        ∑ j ∈ Finset.range n, (2:ℝ)^j * stageLog b a x (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Finset.sum_range_succ]
    have h := stageHeight_succ b a hb hba x hx n
    linear_combination ih + (2:ℝ)^n * h

private theorem stageHeight_bounds (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    stageLog b a x n - (4/3:ℝ)*(stageRatio b a n-1) ≤ stageHeight b a hb hba x hx n ∧
      stageHeight b a hb hba x hx n ≤ stageLog b a x n := by
  let A := aStage b a n
  let B := bStage b a n
  let P := stagePoint b a hb hba x hx n
  have h := bStage_pos_lt b a hb hba n
  have hA : 0 < A := h.1.trans h.2
  have hB : 0 < B := h.1
  have hBA : B < A := h.2
  let _ : (rootModel (A^2+B^2) (A^2*B^2)).IsElliptic := splitProper A B hB hBA
  have h0 : 0 ≤ P.xRep 0 := by simpa [P,stagePoint_rep] using xStage_nonneg b a hb hba x hx n
  have h1 : 0 ≤ P.xRep 1 := by simp [P,stagePoint_rep]
  have hLo := realSplit_localTateBounds (A^2) (B^2) (sq_pos_of_pos hB)
    (pow_le_pow_left₀ hB.le hBA.le 2) P h0 h1
  have hlg : splitLinGauge (A^2) P.xRep = xStage b a x n+A^2 := by simp [splitLinGauge,P,stagePoint_rep]
  change
    Real.log (splitLinGauge (A^2) P.xRep) + (2/3:ℝ)*Real.log (B^2/A^2) ≤
      2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) (stageModel b a n) P ∧
    2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) (stageModel b a n) P ≤
      Real.log (splitLinGauge (A^2) P.xRep) at hLo
  rw [hlg] at hLo
  have hL : Real.log (B^2/A^2) = -2*Real.log (A/B) := by
    rw [← div_pow,show B/A = (A/B)⁻¹ by simp,Real.log_pow,Real.log_inv]
    ring
  rw [hL] at hLo
  have hLog := Real.log_le_sub_one_of_pos (div_pos hA hB)
  unfold stageLog stageHeight stageRatio
  change Real.log (xStage b a x n+A^2) - (4/3 : ℝ)*(A/B-1) ≤
      2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ P ∧
    2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ P ≤
      Real.log (xStage b a x n+A^2)
  have hleft : Real.log (xStage b a x n+A^2)+(2/3:ℝ)*(-2*Real.log (A/B)) ≤
      2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) (stageModel b a n) P := hLo.1
  exact ⟨by linarith only [hleft,hLog], hLo.2⟩

/-- The finite Bost–Mestre expression on a positive split chart encloses the actual local height with the stated error. -/
theorem agm_certified_positive_split (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (x : ℝ) (hx : 0 ≤ x) (P : (stageModel b a 0).toAffine.Point) (hPX : P.xRep = ![x,1])
    (N : ℕ) :
    agmApprox b a x N - agmError b a N ≤
      2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ P ∧
    2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ P ≤ agmApprox b a x N := by
  let _ : (stageModel b a 0).IsElliptic := stageModel_isElliptic b a hb hba 0
  have hRep : P.xRep = (stagePoint b a hb hba x hx 0).xRep := by rw [stagePoint_rep,hPX]; rfl
  rw [tateHeight_same_xRep _ P _ hRep]
  change _ ≤ stageHeight b a hb hba x hx 0 ∧ stageHeight b a hb hba x hx 0 ≤ _
  rw [stageHeight_telescope b a hb hba x hx N]
  obtain ⟨hl,hu⟩ := stageHeight_bounds b a hb hba x hx N
  have hN : 0 ≤ (2:ℝ)^N := by positivity
  have hle := mul_le_mul_of_nonneg_left hl hN
  have hge := mul_le_mul_of_nonneg_left hu hN
  unfold agmApprox agmError
  exact ⟨by linarith only [hle], by linarith only [hge]⟩

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

end
