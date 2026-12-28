-- SPDX-License-Identifier: MIT
module
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticChartMoment4

/-! # Five genuine ordered root chambers covering all real quartic signatures -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4→ℝ

def quarticRootBox4 (R : ℝ) : Set V4 :=
  Icc (fun _=> -R) (fun _=>R)

def quarticRootOrder4 (j : Fin 5) : Set V4 :=
  if j=0 then {x | x 0≤x 1 ∧ x 1≤x 2 ∧ x 2≤x 3}
  else if j=1 then {x | x 2≤x 0 ∧ x 0≤x 1 ∧ 0≤x 3}
  else if j=2 then {x | x 0≤x 2 ∧ x 2≤x 1 ∧ 0≤x 3}
  else if j=3 then {x | x 0≤x 1 ∧ x 1≤x 2 ∧ 0≤x 3}
  else {x | 0≤x 1 ∧ x 1≤x 3}

def quarticRootChamber4 (j : Fin 5) (R : ℝ) : Set V4 :=
  quarticRootBox4 R ∩ quarticRootOrder4 j

theorem isClosed_quarticRootOrder4 (j : Fin 5) : IsClosed (quarticRootOrder4 j) := by
  have hle (i k : Fin 4) : IsClosed {x : V4 | x i≤x k} :=
    isClosed_le (continuous_apply i) (continuous_apply k)
  have hpos (i : Fin 4) : IsClosed {x : V4 | 0≤x i} :=
    isClosed_le continuous_const (continuous_apply i)
  fin_cases j
  · exact (hle 0 1).inter ((hle 1 2).inter (hle 2 3))
  · exact (hle 2 0).inter ((hle 0 1).inter (hpos 3))
  · exact (hle 0 2).inter ((hle 2 1).inter (hpos 3))
  · exact (hle 0 1).inter ((hle 1 2).inter (hpos 3))
  · exact (hpos 1).inter (hle 1 3)

theorem isCompact_quarticRootChamber4 (j : Fin 5) (R : ℝ) :
    IsCompact (quarticRootChamber4 j R) :=
  isCompact_Icc.inter_right (isClosed_quarticRootOrder4 j)

def quarticChamberVieta4 (j : Fin 5) : V4→V4 :=
  fullQuarticVieta4 (decide (j=4)) (decide (j≠0))

def quarticChamberVietaDiff4 (j : Fin 5) : V4→(V4→L[ℝ]V4) :=
  fullQuarticVietaDiff4 (decide (j=4)) (decide (j≠0))

theorem quarticChamberVieta_hasFDerivAt4 (j : Fin 5) (x : V4) :
    HasFDerivAt (quarticChamberVieta4 j) (quarticChamberVietaDiff4 j x) x :=
  fullQuarticVieta_hasFDerivAt4 _ _ x

theorem quarticChamberVieta_continuous4 (j : Fin 5) : Continuous (quarticChamberVieta4 j) :=
  continuous_iff_continuousAt.mpr fun x=>(quarticChamberVieta_hasFDerivAt4 j x).continuousAt

def quarticChamberVandermonde4 (j : Fin 5) (x : V4) : ℝ :=
  if j=0 then |splitVandermonde4 x|
  else if j=4 then
    4*|x 1| * |x 3| * ((x 0-x 2)^2+(x 1-x 3)^2)*((x 0-x 2)^2+(x 1+x 3)^2)
  else 2*|x 3| * |x 0-x 1| * ((x 0-x 2)^2+x 3^2)*((x 1-x 2)^2+x 3^2)

def quarticChamberJacConst4 (j : Fin 5) : ℝ :=
  if j=0 then 1 else if j=4 then 4 else 2

theorem quarticChamberJacConst4_nonneg (j : Fin 5) : 0≤quarticChamberJacConst4 j := by
  unfold quarticChamberJacConst4
  split_ifs <;> norm_num

theorem quarticChamberVandermonde4_nonneg (j : Fin 5) (x : V4) :
    0≤quarticChamberVandermonde4 j x := by
  unfold quarticChamberVandermonde4
  split_ifs <;> positivity

theorem quarticChamberVandermonde4_continuous (j : Fin 5) :
    Continuous (quarticChamberVandermonde4 j) := by
  unfold quarticChamberVandermonde4
  split_ifs <;> (try unfold splitVandermonde4) <;> fun_prop

theorem quarticChamber_weight4 (j : Fin 5) (x : V4) :
    |fullDisc4 (quarticChamberVieta4 j x)| =(quarticChamberVandermonde4 j x)^2 ∧
    |(quarticChamberVietaDiff4 j x).det| =
      quarticChamberJacConst4 j*|quarticChamberVandermonde4 j x| := by
  have hx : x=![x 0,x 1,x 2,x 3] := by funext i; fin_cases i <;> rfl
  by_cases h0 : j=0
  · subst j
    change |fullDisc4 (fullQuarticVieta4 false false x)| =(|splitVandermonde4 x|)^2 ∧
      |(fullQuarticVietaDiff4 false false x).det| =1 * abs (abs (splitVandermonde4 x))
    rw [show fullQuarticVieta4 false false x=fullQuarticVieta4 false false ![x 0,x 1,x 2,x 3] from congrArg _ hx,
      show fullQuarticVietaDiff4 false false x=fullQuarticVietaDiff4 false false ![x 0,x 1,x 2,x 3] from congrArg _ hx,
      fullQuarticDisc_split4,fullQuarticVietaDiff_split4,←hx,abs_of_nonneg (sq_nonneg _),sq_abs,abs_abs,one_mul]
    exact ⟨rfl,rfl⟩
  · by_cases h4 : j=4
    · subst j
      simp only [quarticChamberVieta4,quarticChamberVietaDiff4,quarticChamberVandermonde4,
        quarticChamberJacConst4,show (4:Fin 5)≠0 by decide,ite_false,ite_true,decide_true]
      change |fullDisc4 (fullQuarticVieta4 true true x)| =_ ∧ |(fullQuarticVietaDiff4 true true x).det| =_
      rw [show fullQuarticVieta4 true true x=fullQuarticVieta4 true true ![x 0,x 1,x 2,x 3] from congrArg _ hx,
        show fullQuarticVietaDiff4 true true x=fullQuarticVietaDiff4 true true ![x 0,x 1,x 2,x 3] from congrArg _ hx,
        fullQuarticDisc_elliptic4,fullQuarticVietaDiff_elliptic4]
      constructor
      · rw [abs_of_nonneg (sq_nonneg _)]
        simp only [mul_pow,sq_abs]
      · rw [abs_of_nonneg (by positivity : 0≤4*|x 1| * |x 3| * 
          ((x 0-x 2)^2+(x 1-x 3)^2)*((x 0-x 2)^2+(x 1+x 3)^2))]
        simp only [abs_mul,show |(16:ℝ)| =16 by norm_num,
          abs_of_nonneg (by positivity : 0≤(x 0-x 2)^2+(x 1-x 3)^2),
          abs_of_nonneg (by positivity : 0≤(x 0-x 2)^2+(x 1+x 3)^2)]
        ring
    · simp only [quarticChamberVieta4,quarticChamberVietaDiff4,quarticChamberVandermonde4,
        quarticChamberJacConst4,h0,h4,ite_false,decide_false,decide_true,not_false_eq_true]
      rw [show decide (j≠0)=true from decide_eq_true h0]
      change |fullDisc4 (fullQuarticVieta4 false true x)| =_ ∧ |(fullQuarticVietaDiff4 false true x).det| =_
      rw [show fullQuarticVieta4 false true x=fullQuarticVieta4 false true ![x 0,x 1,x 2,x 3] from congrArg _ hx,
        show fullQuarticVietaDiff4 false true x=fullQuarticVietaDiff4 false true ![x 0,x 1,x 2,x 3] from congrArg _ hx,
        fullQuarticDisc_mixed4,fullQuarticVietaDiff_mixed4]
      constructor
      · rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
        simp only [mul_pow,sq_abs]
      · rw [abs_of_nonneg (by positivity : 0≤2*|x 3| * |x 0-x 1| * 
          ((x 0-x 2)^2+x 3^2)*((x 1-x 2)^2+x 3^2))]
        simp only [abs_mul,show |(4:ℝ)| =4 by norm_num,abs_of_nonneg (by positivity : 0≤(x 0-x 2)^2+x 3^2),
          abs_of_nonneg (by positivity : 0≤(x 1-x 2)^2+x 3^2)]
        ring

def quarticGapMatrix4 (j : Fin 5) : Matrix (Fin 4) (Fin 4) ℝ :=
  if j=0 then !![1,0,0,0;-1,1,0,0;0,-1,1,0;0,0,-1,1]
  else if j=1 then !![1,0,0,0;1,0,-1,0;-1,1,0,0;0,0,0,1]
  else if j=2 then !![1,0,0,0;-1,0,1,0;0,1,-1,0;0,0,0,1]
  else if j=3 then !![1,0,0,0;0,-1,1,0;-1,1,0,0;0,0,0,1]
  else !![1,0,0,0;0,1,0,0;1,0,-1,0;0,1,0,-1]

theorem quarticGapMatrix4_det_ne_zero (j : Fin 5) : (quarticGapMatrix4 j).det≠0 := by
  fin_cases j <;> norm_num [quarticGapMatrix4,Matrix.det_succ_row_zero,Fin.sum_univ_four,
    Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.sum_univ_three]

theorem quarticGapMatrix4_box (j : Fin 5) (R : ℝ) (hR : 0≤R)
    (x : V4) (hx : x∈quarticRootBox4 R) (i : Fin 4) :
    |(quarticGapMatrix4 j*ᵥx) i| ≤2*R := by
  have hab (i : Fin 4) : |x i| ≤R := abs_le.mpr ⟨hx.1 i,hx.2 i⟩
  have h0 := abs_le.mp (hab 0)
  have h1 := abs_le.mp (hab 1)
  have h2 := abs_le.mp (hab 2)
  have h3 := abs_le.mp (hab 3)
  fin_cases j <;> fin_cases i <;>
    simp [quarticGapMatrix4,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;>
    rw [abs_le] <;> constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem quarticChamber_gap_bound4 (j : Fin 5) (R : ℝ) (x : V4) (hx : x∈quarticRootChamber4 j R) :
    (|(quarticGapMatrix4 j*ᵥx) 1| * |(quarticGapMatrix4 j*ᵥx) 2| * 
      |(quarticGapMatrix4 j*ᵥx) 3|)^2≤|quarticChamberVandermonde4 j x| := by
  have hv := quarticChamberVandermonde4_nonneg j x
  rw [abs_of_nonneg hv]
  have h := hx.2
  fin_cases j
  all_goals simp only [quarticRootOrder4,Fin.isValue,Fin.reduceEq,ite_true,ite_false,mem_setOf_eq] at h
  all_goals simp [quarticGapMatrix4,Matrix.mulVec,dotProduct,Fin.sum_univ_four,quarticChamberVandermonde4]
  · rcases h with ⟨h₁,h₂,h₃⟩
    let a := x 1-x 0
    let b := x 2-x 1
    let c := x 3-x 2
    have ha : 0≤a := sub_nonneg.mpr h₁
    have hb : 0≤b := sub_nonneg.mpr h₂
    have hc : 0≤c := sub_nonneg.mpr h₃
    have hv : splitVandermonde4 x=a*b*c*(a+b)*(b+c)*(a+b+c) := by
      unfold splitVandermonde4 a b c
      ring
    rw [hv,abs_of_nonneg (by positivity : 0≤a*b*c*(a+b)*(b+c)*(a+b+c))]
    convert splitRootGap_bound4 a b c ha hb hc using 1
    rw [show -x 0+x 1=a by dsimp [a]; ring,show -x 1+x 2=b by dsimp [b]; ring,
      show -x 2+x 3=c by dsimp [c]; ring,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  · rcases h with ⟨h₁,h₂,hy⟩
    have ha : 0≤x 0-x 2 := sub_nonneg.mpr h₁
    have hb : 0≤x 1-x 0 := sub_nonneg.mpr h₂
    rw [show x 0 + -x 2=x 0-x 2 by ring,show -x 0+x 1=x 1-x 0 by ring,
      abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr h₂)]
    convert mixedRootGap_outside_bound4 (x 0-x 2) (x 1-x 0) (x 3) ha hb hy using 1
    ring
  · rcases h with ⟨h₁,h₂,hy⟩
    have ha : 0≤x 2-x 0 := sub_nonneg.mpr h₁
    have hb : 0≤x 1-x 2 := sub_nonneg.mpr h₂
    have h₃ : x 0≤x 1 := h₁.trans h₂
    rw [show -x 0+x 2=x 2-x 0 by ring,show x 1 + -x 2=x 1-x 2 by ring,
      abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr h₃)]
    convert mixedRootGap_middle_bound4 (x 2-x 0) (x 1-x 2) (x 3) ha hb hy using 1
    ring
  · rcases h with ⟨h₁,h₂,hy⟩
    have ha : 0≤x 2-x 1 := sub_nonneg.mpr h₂
    have hb : 0≤x 1-x 0 := sub_nonneg.mpr h₁
    rw [show -x 1+x 2=x 2-x 1 by ring,show -x 0+x 1=x 1-x 0 by ring,
      abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr h₁)]
    convert mixedRootGap_outside_bound4 (x 2-x 1) (x 1-x 0) (x 3) ha hb hy using 1
    ring
  · rcases h with ⟨hy,hyv⟩
    have hv : 0≤x 3 := hy.trans hyv
    rw [show x 0 + -x 2=x 0-x 2 by ring,show x 1 + -x 3=x 1-x 3 by ring,
      abs_of_nonneg hy,abs_of_nonneg hv]
    have h := ellipticRootGap_bound4 (x 0-x 2) (x 1) (x 3) hy hv
    rw [min_eq_left hyv] at h
    simpa only [mul_pow,sq_abs] using h

/-- The complete discriminant power is integrable over every bounded
real coefficient image of a genuine root chamber. -/
theorem quarticChamberMoment_finite4 (j : Fin 5) (R w : ℝ) (hR : 0≤R) (hw : -(3:ℝ)/4<w) :
    (∫⁻ y in quarticChamberVieta4 j '' quarticRootChamber4 j R,
      ENNReal.ofReal (regularRpow4 (fullDisc4 y) w))<⊤ := by
  let S := quarticRootChamber4 j R
  let A := quarticChamberVandermonde4 j
  let f := quarticChamberVieta4 j
  let df := quarticChamberVietaDiff4 j
  let c := quarticChamberJacConst4 j
  have hS := isCompact_quarticRootChamber4 j R
  have hA := integrableOn_quarticGapPower4 A (quarticChamberVandermonde4_continuous j)
    S hS (quarticGapMatrix4 j) (quarticGapMatrix4_det_ne_zero j) (2*R) (2*w+1) (by positivity)
    (by linarith) (fun x hx=>quarticGapMatrix4_box j R hR x hx.1)
    (quarticChamber_gap_bound4 j R)
  have hJ : Measurable (fun x=>ENNReal.ofReal |(df x).det|) := by
    have he : (fun x=>ENNReal.ofReal |(df x).det|)=fun x=>ENNReal.ofReal (c*|A x|) :=
      funext fun x=>congrArg ENNReal.ofReal (quarticChamber_weight4 j x).2
    rw [he]
    exact (continuous_const.mul (quarticChamberVandermonde4_continuous j).abs).measurable.ennreal_ofReal
  have hF : Measurable (fun x : V4=>ENNReal.ofReal (regularRpow4 (fullDisc4 x) w)) := by
    have h : Continuous fullDisc4 := by unfold fullDisc4 quarticDiscPoly; fun_prop
    exact ((measurable_regularRpow4 w).comp h.measurable).ennreal_ofReal
  exact (polynomialAreaMajorant4_lintegral f df (quarticChamberVieta_continuous4 j)
    (quarticChamberVieta_hasFDerivAt4 j) hJ S hS _ hF).trans_lt
    (quarticChartMoment_weighted4 f df A S hS.measurableSet c w (quarticChamberJacConst4_nonneg j)
      (fun x _=>(quarticChamber_weight4 j x).1) (fun x _=>(quarticChamber_weight4 j x).2) hA)

end TruthMines.Results.GL4BeyondEndoscopy
