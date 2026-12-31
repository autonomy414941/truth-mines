/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform all-spin perpendicular twist bound

The exact two-angle Gram matrix controls the orthogonal projection of
the calibrated horizon generator, also at either collapsed angle.
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma sectionForm_add_left (g : MetricField) (q u v w : E4) :
    sectionForm g q (u+v) w=sectionForm g q u w+sectionForm g q v w := by
  unfold sectionForm
  rw [embed4_zero_add,form_add_left]

lemma sectionForm_smul_left (g : MetricField) (q u w : E4) (c : ℝ) :
    sectionForm g q (c • u) w=c*sectionForm g q u w := by
  unfold sectionForm
  rw [embed4_zero_smul,form_smul_left]

lemma sectionForm_symm {g : MetricField} {q : E4}
    (hs : (g (embed4 0 q)).IsSymm) (u w : E4) :
    sectionForm g q u w=sectionForm g q w u := form_symm hs _ _

lemma sectionForm_sub_left (g : MetricField) (q u v w : E4) :
    sectionForm g q (u-v) w=sectionForm g q u w-sectionForm g q v w := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ v,sectionForm_add_left,sectionForm_smul_left]
  ring

lemma sectionForm_cauchy {g : MetricField} {q n : E4}
    (hs : (g (embed4 0 q)).IsSymm)
    (hpos : ∀ u : E4, dot4 n u=0 → u≠0 → 0<sectionForm g q u u)
    {u v : E4} (hu : dot4 n u=0) (hv : dot4 n v=0) :
    sectionForm g q u v^2≤sectionForm g q u u*sectionForm g q v v := by
  let γ := sectionForm g q
  have hnon (w : E4) (hw : dot4 n w=0) : 0≤γ w w := by
    by_cases hn : w=0
    · subst w; simp [γ,sectionForm,form,embed4_zero_zero]
    · exact (hpos w hw hn).le
  by_cases hz : v=0
  · subst v
    simp [sectionForm,form,embed4_zero_zero]
  have hvv := hpos v hv hz
  let c := γ u v / γ v v
  have ht : dot4 n (u-c • v)=0 := by
    change n ⬝ᵥ (u-c • v)=0
    rw [dotProduct_sub,dotProduct_smul]
    change dot4 n u-c*dot4 n v=0
    rw [hu,hv,mul_zero,sub_zero]
  have h := hnon (u-c • v) ht
  change 0≤sectionForm g q (u-c • v) (u-c • v) at h
  rw [sectionForm_sub_left,sectionForm_smul_left,sectionForm_symm hs u,
    sectionForm_sub_left,sectionForm_smul_left,sectionForm_symm hs _ u,
    sectionForm_sub_left,sectionForm_smul_left] at h
  change 0≤γ u u-c*γ v u-c*(γ u v-c*γ v v) at h
  rw [sectionForm_symm hs v u] at h
  unfold c at h
  apply (le_of_mul_le_mul_left _ (show 0<γ v v by exact hvv))
  field_simp [hvv.ne'] at h
  nlinarith

def mpYq1 (q : E4) : ℝ := q 0^2+q 1^2
def mpYq2 (q : E4) : ℝ := q 2^2+q 3^2
def mpUq (a b : ℝ) (q : E4) : ℝ := a*mpYq2 q+b*mpYq1 q
def mpVq (a b : ℝ) (q : E4) : ℝ := a*mpYq1 q+b*mpYq2 q
def mpCalZ (q : E4) : E4 := mpJ1 q+mpJ2 q

lemma mpYq_sum {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) : mpYq1 q+mpYq2 q=1 := by
  have h := mpRho_sq q
  rw [mpSection_rho hq,one_pow] at h
  simp [mpYq1,mpYq2,mpRhoSq,Fin.sum_univ_four] at h ⊢
  linarith

lemma mpUq_eq {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) (a b : ℝ) :
    mpU a b (embed4 0 q)=mpUq a b q := by
  unfold mpU mpY1 mpY2 mpUq mpYq1 mpYq2
  rw [mpSectionN hq]
  rfl

lemma mpJ1_tangent {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    dot4 ((mpShell r₀ h₀ h₁).gradR q) (mpJ1 q)=0 := by
  rw [mpSectionGrad hq]
  simp [dot4,Fin.sum_univ_four,mpJ1]
  ring
lemma mpJ2_tangent {r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1} {q : E4}
    (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    dot4 ((mpShell r₀ h₀ h₁).gradR q) (mpJ2 q)=0 := by
  rw [mpSectionGrad hq]
  simp [dot4,Fin.sum_univ_four,mpJ2]
  ring

lemma mpAngle_gram {a b r₀ : ℝ} {h₀ : 0<r₀} {h₁ : r₀<1}
    {q : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    sectionForm (referenceMP a b) q (mpJ1 q) (mpJ1 q)=(a+b)*a*mpYq1 q+
      ((a+b)/mpUq a b q)*a^2*(mpYq1 q)^2 ∧
    sectionForm (referenceMP a b) q (mpJ1 q) (mpJ2 q)=
      ((a+b)/mpUq a b q)*a*b*mpYq1 q*mpYq2 q ∧
    sectionForm (referenceMP a b) q (mpJ2 q) (mpJ2 q)=(a+b)*b*mpYq2 q+
      ((a+b)/mpUq a b q)*b^2*(mpYq2 q)^2 := by
  have hD1 (i : I4) := mpSectionDN hq (mpJ1_tangent hq) i
  have hD2 (i : I4) := mpSectionDN hq (mpJ2_tangent hq) i
  constructor
  · unfold sectionForm
    rw [referenceMP_form]
    simp only [embed4_zero_coord,zero_mul,mul_zero,zero_add,add_zero,mpCov_mpAW,mpCov_mpW1,mpCov_mpW2]
    rw [mpSectionN hq,mpUq_eq hq]
    simp_rw [show (1:I)=(0:I4).succ from rfl,show (2:I)=(1:I4).succ from rfl,
      show (3:I)=(2:I4).succ from rfl,show (4:I)=(3:I4).succ from rfl,hD1]
    simp [mpJ1,mpYq1,embed4]
    ring
  · constructor <;> unfold sectionForm <;> rw [referenceMP_form] <;>
      simp only [embed4_zero_coord,zero_mul,mul_zero,zero_add,add_zero,mpCov_mpAW,mpCov_mpW1,mpCov_mpW2] <;>
      rw [mpSectionN hq,mpUq_eq hq] <;>
      simp_rw [show (1:I)=(0:I4).succ from rfl,show (2:I)=(1:I4).succ from rfl,
        show (3:I)=(2:I4).succ from rfl,show (4:I)=(3:I4).succ from rfl,hD1,hD2] <;>
      simp [mpJ1,mpJ2,mpYq1,mpYq2,embed4] <;> ring

lemma mpCalZ_eq {r₀ : ℝ} (h₀ : 0<r₀) (h₁ : r₀<1) (q : E4) :
    (mpShell r₀ h₀ h₁).rotGen q=mpCalZ q := by
  ext i
  fin_cases i <;> simp [HorizonShell4.rotGen,mpShell,mpRot,mpCalZ,mpJ1,mpJ2,Real.deriv_sin,
    Real.deriv_cos,deriv_const_mul_field,deriv_mul_const_field,deriv_add,deriv_sub]

lemma mpSection_positive {a b r₀ : ℝ} (ha : 0<a) (hb : 0<b) {h₀ : 0<r₀} {h₁ : r₀<1}
    {q w : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection)
    (ht : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) (hw : w≠0) :
    0<sectionForm (referenceMP a b) q w w := by
  have hx : 0<rho4 (embed4 0 q) := by rw [mpRho_embed,mpSection_rho hq];norm_num
  apply referenceMP_section_pos ha hb hx rfl
  · rw [mpSectionCov hq,ht]
  · intro h; apply hw; exact (congrArg proj4 h).trans (by rfl)

lemma mpMargin_bound_algebra {a b y z : ℝ} (ha : 0<a) (hb : 0<b)
    (hy : 0≤y) (hz : 0≤z) (hs : y+z=1) :
    (a+b)*y*z*(a-b)^2/(4*(a*y+b*z))≤
    (1-mpMargin a b)*((a+b)*(a*z+b*y)/4) := by
  have hu : 0<a*z+b*y := by
    by_cases hy' : y=0
    · simp [hy',show z=1 by linarith,ha]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hz) (mul_pos hb (lt_of_le_of_ne hy (Ne.symm hy')))
  have hv : 0<a*y+b*z := by
    by_cases hz' : z=0
    · simp [hz',show y=1 by linarith,hb,ha]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hy) (mul_pos hb (lt_of_le_of_ne hz (Ne.symm hz')))
  have hl := add_pos ha hb
  have hprod : (a+b)^2*y*z≤(a*z+b*y)*(a*y+b*z) := by
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (y-z))]
  unfold mpMargin
  have h := mul_le_mul_of_nonneg_left hprod (sq_nonneg (a-b))
  apply (le_of_mul_le_mul_right _ (show 0<4*(a*y+b*z)*(a+b)^2 by positivity))
  field_simp [hl.ne',hv.ne']
  nlinarith [h, sq_nonneg (a-b)]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
