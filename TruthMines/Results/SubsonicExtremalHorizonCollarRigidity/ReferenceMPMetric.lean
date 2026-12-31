/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPShell
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.GaussianNullGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Literal Myers–Perry reference covectors

These names extract the terms of the frozen Cartesian metric, without changing
the metric. The angular covectors are the differentials of the normalized
spatial direction on the punctured collar.
-/

@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology Real

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def mpN (x : E) : E := mpRadialDir x

def mpDN (x : E) (k : I) : E :=
  fun l => if k = 0 then 0 else ((if l = k then 1 else 0) - mpN x k * mpN x l) / rho4 x

def mpW1 (x : E) : E := fun l => mpN x 1 * mpDN x 2 l - mpN x 2 * mpDN x 1 l
def mpW2 (x : E) : E := fun l => mpN x 3 * mpDN x 4 l - mpN x 4 * mpDN x 3 l

def mpY1 (x : E) : ℝ := mpN x 1^2+mpN x 2^2
def mpY2 (x : E) : ℝ := mpN x 3^2+mpN x 4^2

def mpU (a b : ℝ) (x : E) : ℝ := a*mpY2 x+b*mpY1 x
def mpGamma (a b : ℝ) (x : E) : ℝ := (a+b)*mpU a b x/4

def mpDGamma (a b : ℝ) (x : E) : E := fun l =>
  ((a+b)/2)*(a*(mpN x 3*mpDN x 3 l+mpN x 4*mpDN x 4 l)
    +b*(mpN x 1*mpDN x 1 l+mpN x 2*mpDN x 2 l))

def mpKFlat (a b : ℝ) (x : E) : E := fun l =>
  ((a+b)*Real.sqrt (a*b)/(2*mpU a b x))*
    ((mpU a b x+a)*mpW1 x l+(mpU a b x+b)*mpW2 x l)

def mpH (a b : ℝ) (x : E) : E := fun l => (mpKFlat a b x l-mpDGamma a b x l)/mpGamma a b x

def mpKK (a b : ℝ) (x : E) : ℝ :=
  ((a+b)/(4*mpU a b x))*
    ((mpU a b x+a)*b*mpY1 x+(mpU a b x+b)*a*mpY2 x)

def mpF (a b : ℝ) (x : E) : ℝ := (mpKK a b x-mpGamma a b x)/(mpGamma a b x)^2

def mpAW (a b : ℝ) (x : E) : E := fun l => a*mpW1 x l+b*mpW2 x l

lemma mpMetric_eq (a b : ℝ) (x : E) (i j : I) :
    referenceMP a b x i j =
      e 0 i*mpN x j+mpN x i*e 0 j+
      (mpSignedRad x)^2*mpF a b x*e 0 i*e 0 j+
      mpSignedRad x*(e 0 i*mpH a b x j+mpH a b x i*e 0 j)+
      (a+b)*a*(mpDN x 1 i*mpDN x 1 j+mpDN x 2 i*mpDN x 2 j)+
      (a+b)*b*(mpDN x 3 i*mpDN x 3 j+mpDN x 4 i*mpDN x 4 j)+
      ((a+b)/mpU a b x)*mpAW a b x i*mpAW a b x j := rfl

lemma mpN_time (x : E) : mpN x 0 = 0 := by simp [mpN, mpRadialDir]

lemma mpN_spatial (x : E) (i : I4) : mpN x i.succ = x i.succ / rho4 x := by
  simp [mpN, mpRadialDir]

lemma mpNormSums {x : E} (hx : 0 < rho4 x) : mpY1 x+mpY2 x=1 := by
  have hsq : (rho4 x)^2=x 1^2+x 2^2+x 3^2+x 4^2 :=
    Real.sq_sqrt (by positivity)
  unfold mpY1 mpY2 mpN mpRadialDir
  norm_num
  field_simp [hx.ne']
  linarith

lemma mpY1_nonneg (x : E) : 0 ≤ mpY1 x := by unfold mpY1; positivity
lemma mpY2_nonneg (x : E) : 0 ≤ mpY2 x := by unfold mpY2; positivity

lemma mpU_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : E} (hx : 0 < rho4 x) :
    0 < mpU a b x := by
  have hsum := mpNormSums hx
  have h1 := mpY1_nonneg x
  have h2 := mpY2_nonneg x
  by_cases h : mpY1 x = 0
  · have h' : mpY2 x = 1 := by linarith
    simp [mpU,h,h',ha]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le h2) (mul_pos hb (lt_of_le_of_ne h1 (Ne.symm h)))

lemma mpGamma_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : E} (hx : 0 < rho4 x) :
    0 < mpGamma a b x := div_pos (mul_pos (add_pos ha hb) (mpU_pos ha hb hx)) (by norm_num)

def mpPositiveDomain : Set E := {x | 0 < rho4 x}

lemma mpPositiveDomain_open : IsOpen mpPositiveDomain :=
  isOpen_lt continuous_const (by unfold rho4; fun_prop)

lemma mpRho4_smooth : ContDiffOn ℝ ∞ rho4 mpPositiveDomain := by
  unfold rho4
  apply ContDiffOn.sqrt (by fun_prop)
  intro x hx h
  change 0 < Real.sqrt _ at hx
  rw [h,Real.sqrt_zero] at hx
  exact lt_irrefl _ hx

lemma mpN_smooth (i : I) : ContDiffOn ℝ ∞ (fun x => mpN x i) mpPositiveDomain := by
  by_cases h : i=0
  · subst i; simpa only [mpN_time] using (contDiffOn_const (c := (0:ℝ)) (s := mpPositiveDomain))
  · simp only [mpN,mpRadialDir,h,if_false]
    exact (by fun_prop : ContDiffOn ℝ ∞ (fun x : E => x i) mpPositiveDomain).div
      mpRho4_smooth (fun _ hx => hx.ne')

lemma mpDN_smooth (i j : I) : ContDiffOn ℝ ∞ (fun x => mpDN x i j) mpPositiveDomain := by
  by_cases h : i=0
  · subst i; simp [mpDN,contDiffOn_const]
  · simp only [mpDN,h,if_false]
    exact (contDiffOn_const.sub ((mpN_smooth i).mul (mpN_smooth j))).div
      mpRho4_smooth (fun _ hx => hx.ne')

lemma mpW1_smooth (i : I) : ContDiffOn ℝ ∞ (fun x => mpW1 x i) mpPositiveDomain :=
  ((mpN_smooth 1).mul (mpDN_smooth 2 i)).sub ((mpN_smooth 2).mul (mpDN_smooth 1 i))

lemma mpW2_smooth (i : I) : ContDiffOn ℝ ∞ (fun x => mpW2 x i) mpPositiveDomain :=
  ((mpN_smooth 3).mul (mpDN_smooth 4 i)).sub ((mpN_smooth 4).mul (mpDN_smooth 3 i))

lemma mpU_smooth (a b : ℝ) : ContDiffOn ℝ ∞ (mpU a b) mpPositiveDomain :=
  (contDiffOn_const.mul (((mpN_smooth 3).pow 2).add ((mpN_smooth 4).pow 2))).add
    (contDiffOn_const.mul (((mpN_smooth 1).pow 2).add ((mpN_smooth 2).pow 2)))

lemma mpGamma_smooth (a b : ℝ) : ContDiffOn ℝ ∞ (mpGamma a b) mpPositiveDomain :=
  (contDiffOn_const.mul (mpU_smooth a b)).div contDiffOn_const (fun _ _ => by norm_num)

lemma mpDGamma_smooth (a b : ℝ) (i : I) :
    ContDiffOn ℝ ∞ (fun x => mpDGamma a b x i) mpPositiveDomain :=
  contDiffOn_const.mul ((contDiffOn_const.mul (((mpN_smooth 3).mul (mpDN_smooth 3 i)).add
    ((mpN_smooth 4).mul (mpDN_smooth 4 i)))).add
    (contDiffOn_const.mul (((mpN_smooth 1).mul (mpDN_smooth 1 i)).add
    ((mpN_smooth 2).mul (mpDN_smooth 2 i)))))

lemma mpKFlat_smooth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : I) :
    ContDiffOn ℝ ∞ (fun x => mpKFlat a b x i) mpPositiveDomain :=
  (contDiffOn_const.div (contDiffOn_const.mul (mpU_smooth a b))
    (fun x hx => mul_ne_zero (by norm_num) (mpU_pos ha hb hx).ne')).mul
    ((((mpU_smooth a b).add contDiffOn_const).mul (mpW1_smooth i)).add
      (((mpU_smooth a b).add contDiffOn_const).mul (mpW2_smooth i)))

lemma mpH_smooth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : I) :
    ContDiffOn ℝ ∞ (fun x => mpH a b x i) mpPositiveDomain :=
  ((mpKFlat_smooth ha hb i).sub (mpDGamma_smooth a b i)).div (mpGamma_smooth a b)
    (fun _ hx => (mpGamma_pos ha hb hx).ne')

lemma mpKK_smooth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiffOn ℝ ∞ (mpKK a b) mpPositiveDomain :=
  (contDiffOn_const.div (contDiffOn_const.mul (mpU_smooth a b)) (fun _ hx =>
      mul_ne_zero (by norm_num) (mpU_pos ha hb hx).ne')).mul
    (((((mpU_smooth a b).add contDiffOn_const).mul contDiffOn_const).mul
      (((mpN_smooth 1).pow 2).add ((mpN_smooth 2).pow 2))).add
    ((((mpU_smooth a b).add contDiffOn_const).mul contDiffOn_const).mul
      (((mpN_smooth 3).pow 2).add ((mpN_smooth 4).pow 2))))

lemma mpF_smooth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiffOn ℝ ∞ (mpF a b) mpPositiveDomain :=
  ((mpKK_smooth ha hb).sub (mpGamma_smooth a b)).div ((mpGamma_smooth a b).pow 2)
    (fun _ hx => pow_ne_zero _ (mpGamma_pos ha hb hx).ne')

lemma referenceMP_smooth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : I) :
    ContDiffOn ℝ ∞ (fun x => referenceMP a b x i j) mpPositiveDomain := by
  simp only [mpMetric_eq]
  have hr : ContDiffOn ℝ ∞ mpSignedRad mpPositiveDomain := mpRho4_smooth.sub contDiffOn_const
  have hU : ∀ x ∈ mpPositiveDomain, mpU a b x ≠ 0 := fun _ hx => (mpU_pos ha hb hx).ne'
  have hN := mpN_smooth
  have hDN := mpDN_smooth
  have hH := mpH_smooth ha hb
  have hF := mpF_smooth ha hb
  have hAW (i : I) : ContDiffOn ℝ ∞ (fun x => mpAW a b x i) mpPositiveDomain :=
    (contDiffOn_const.mul (mpW1_smooth i)).add (contDiffOn_const.mul (mpW2_smooth i))
  apply ContDiffOn.add _ (((contDiffOn_const.div (mpU_smooth a b) hU).mul (hAW i)).mul (hAW j))
  exact ((((((contDiffOn_const.mul (hN j)).add ((hN i).mul contDiffOn_const)).add
    ((((hr.pow 2).mul hF).mul contDiffOn_const).mul contDiffOn_const)).add
    (hr.mul ((contDiffOn_const.mul (hH j)).add ((hH i).mul contDiffOn_const)))).add
    (contDiffOn_const.mul (((hDN 1 i).mul (hDN 1 j)).add ((hDN 2 i).mul (hDN 2 j))))).add
    (contDiffOn_const.mul (((hDN 3 i).mul (hDN 3 j)).add ((hDN 4 i).mul (hDN 4 j))))

lemma referenceMP_symm (a b : ℝ) (x : E) : (referenceMP a b x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mpMetric_eq]
  ring

def mpCov (l w : E) : ℝ := ∑ i, l i*w i

lemma mpCov_e (w : E) : mpCov (e 0) w = w 0 := by
  simp [mpCov,e,Pi.single_apply]

lemma mpCov_mpN {x : E} (hx : 0 < rho4 x) : mpCov (mpN x) (mpN x)=1 := by
  simp only [mpCov,Fin.sum_univ_five,mpN_time,zero_mul,zero_add,← pow_two]
  simpa [mpY1,mpY2,add_assoc] using mpNormSums hx

lemma mpCov_dn {x : E} (i : I) (hi : i≠0) (w : E) :
    mpCov (mpDN x i) w = (w i-mpN x i*mpCov (mpN x) w)/rho4 x := by
  simp only [mpCov,mpDN,hi,if_false,sub_div,mul_div_assoc,div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  have h₁ : ∑ j : I, (if j=i then (1:ℝ) else 0)*w j = w i := by simp
  have h₂ : ∑ j : I, mpN x i*mpN x j*w j = mpN x i*∑ j : I, mpN x j*w j := by
    simp [Finset.mul_sum,mul_assoc]
  rw [h₁,h₂,← sub_div]

lemma mpCov_dn_radial {x : E} (hx : 0 < rho4 x) (i : I) :
    mpCov (mpDN x i) (mpN x)=0 := by
  by_cases h : i=0
  · simp [mpDN,h,mpCov]
  · rw [mpCov_dn i h,mpCov_mpN hx,mul_one,sub_self,zero_div]

lemma mpCov_mpW1 (x w : E) :
    mpCov (mpW1 x) w=mpN x 1*mpCov (mpDN x 2) w-mpN x 2*mpCov (mpDN x 1) w := by
  simp only [mpCov,mpW1,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mpCov_mpW2 (x w : E) :
    mpCov (mpW2 x) w=mpN x 3*mpCov (mpDN x 4) w-mpN x 4*mpCov (mpDN x 3) w := by
  simp only [mpCov,mpW2,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mpCov_mpAW (a b : ℝ) (x w : E) :
    mpCov (mpAW a b x) w=a*mpCov (mpW1 x) w+b*mpCov (mpW2 x) w := by
  simp only [mpCov,mpAW,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mpCov_mpH (a b : ℝ) (x w : E) :
    mpCov (mpH a b x) w =
      (((a+b)*Real.sqrt (a*b)/(2*mpU a b x))*
        ((mpU a b x+a)*mpCov (mpW1 x) w+(mpU a b x+b)*mpCov (mpW2 x) w)-
      ((a+b)/2)*(a*(mpN x 3*mpCov (mpDN x 3) w+mpN x 4*mpCov (mpDN x 4) w)+
        b*(mpN x 1*mpCov (mpDN x 1) w+mpN x 2*mpCov (mpDN x 2) w)))/mpGamma a b x := by
  simp only [mpCov,mpH,mpKFlat,mpDGamma,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mpCov_H_radial {x : E} (hx : 0 < rho4 x) (a b : ℝ) :
    mpCov (mpH a b x) (mpN x)=0 := by
  rw [mpCov_mpH,mpCov_mpW1,mpCov_mpW2]
  simp [mpCov_dn_radial hx]

lemma referenceMP_form (a b : ℝ) (x u w : E) :
    form (referenceMP a b x) u w =
      u 0*mpCov (mpN x) w+mpCov (mpN x) u*w 0+
      (mpSignedRad x)^2*mpF a b x*u 0*w 0+
      mpSignedRad x*(u 0*mpCov (mpH a b x) w+mpCov (mpH a b x) u*w 0)+
      (a+b)*a*(mpCov (mpDN x 1) u*mpCov (mpDN x 1) w+
        mpCov (mpDN x 2) u*mpCov (mpDN x 2) w)+
      (a+b)*b*(mpCov (mpDN x 3) u*mpCov (mpDN x 3) w+
        mpCov (mpDN x 4) u*mpCov (mpDN x 4) w)+
      ((a+b)/mpU a b x)*mpCov (mpAW a b x) u*mpCov (mpAW a b x) w := by
  simp only [form,mpMetric_eq,mpCov,Fin.sum_univ_five,e,Pi.single_apply]
  norm_num
  ring

lemma referenceMP_gaussian_null (a b : ℝ) {x : E} (hx : 0 < rho4 x) (w : E) :
    form (referenceMP a b x) (mpRadialDir x) w=w 0 := by
  change form (referenceMP a b x) (mpN x) w=_
  rw [referenceMP_form,mpCov_mpN hx,mpCov_H_radial hx]
  simp [mpN_time,mpCov_dn_radial hx,mpCov_mpAW,mpCov_mpW1,mpCov_mpW2]

lemma referenceMP_section_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x w : E}
    (hx : 0 < rho4 x) (hw0 : w 0=0) (ht : mpCov (mpN x) w=0) (hw : w≠0) :
    0 < form (referenceMP a b x) w w := by
  rw [referenceMP_form,hw0]
  simp only [zero_mul,mul_zero,zero_add,add_zero]
  rw [mpCov_dn 1 (by decide),mpCov_dn 2 (by decide),mpCov_dn 3 (by decide),mpCov_dn 4 (by decide)]
  simp only [ht,mul_zero,sub_zero]
  have hsum : 0 < (w 1 / rho4 x)^2+(w 2 / rho4 x)^2+(w 3 / rho4 x)^2+(w 4 / rho4 x)^2 := by
    by_contra! h
    have h1 : w 1 = 0 := by
      have : w 1 / rho4 x=0 := by nlinarith [sq_nonneg (w 1 / rho4 x),sq_nonneg (w 2 / rho4 x),sq_nonneg (w 3 / rho4 x),sq_nonneg (w 4 / rho4 x)]
      exact (div_eq_zero_iff.mp this).resolve_right hx.ne'
    have h2 : w 2 = 0 := by
      have : w 2 / rho4 x=0 := by nlinarith [sq_nonneg (w 1 / rho4 x),sq_nonneg (w 2 / rho4 x),sq_nonneg (w 3 / rho4 x),sq_nonneg (w 4 / rho4 x)]
      exact (div_eq_zero_iff.mp this).resolve_right hx.ne'
    have h3 : w 3 = 0 := by
      have : w 3 / rho4 x=0 := by nlinarith [sq_nonneg (w 1 / rho4 x),sq_nonneg (w 2 / rho4 x),sq_nonneg (w 3 / rho4 x),sq_nonneg (w 4 / rho4 x)]
      exact (div_eq_zero_iff.mp this).resolve_right hx.ne'
    have h4 : w 4 = 0 := by
      have : w 4 / rho4 x=0 := by nlinarith [sq_nonneg (w 1 / rho4 x),sq_nonneg (w 2 / rho4 x),sq_nonneg (w 3 / rho4 x),sq_nonneg (w 4 / rho4 x)]
      exact (div_eq_zero_iff.mp this).resolve_right hx.ne'
    apply hw
    ext i
    fin_cases i <;> simp [hw0,h1,h2,h3,h4]
  have hA := mul_pos (add_pos ha hb) ha
  have hB := mul_pos (add_pos ha hb) hb
  have hC := div_pos (add_pos ha hb) (mpU_pos ha hb hx)
  have hpos : 0 < (a+b)*a*((w 1 / rho4 x)^2 + (w 2 / rho4 x)^2) +
      (a+b)*b*((w 3 / rho4 x)^2+(w 4 / rho4 x)^2) := by
    by_cases h : 0 < (w 1 / rho4 x)^2+(w 2 / rho4 x)^2
    · exact add_pos_of_pos_of_nonneg (mul_pos hA h) (mul_nonneg hB.le (by positivity))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le (by positivity)) (mul_pos hB (by linarith))
  rw [← pow_two,← pow_two,← pow_two,← pow_two]
  exact add_pos_of_pos_of_nonneg hpos (by nlinarith [mul_nonneg hC.le (sq_nonneg (mpCov (mpAW a b x) w))])

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
