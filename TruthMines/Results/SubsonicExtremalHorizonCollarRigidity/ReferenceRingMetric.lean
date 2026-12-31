/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingShell
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPDifferential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Cartesian ring reference covectors and the true angular metric

The formulas agree literally with the frozen twisted NHEK ring. The
normalized meridian and circle covectors are regular even at the polar
axes, where no angular coordinate is chosen.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology Real
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def ringP (x : E) : ℝ := ringRho34 (proj4 x)
def ringR (x : E) : ℝ := ringRho2 (proj4 x)
def ringN (x : E) : RE3 := ringUnit3 (proj4 x)
def ringC (x : E) : RE2 := ringUnit2 (proj4 x)

def ringDP (x : E) : E := fun l=>if l=3 then x 3/ringP x else if l=4 then x 4/ringP x else 0

def ringDR (x : E) : E := fun l=>
  if l=1 then x 1/ringR x else if l=2 then x 2/ringR x
  else if l=3 ∨ l=4 then (ringP x-2)*ringDP x l/ringR x else 0

def ringDN1 (x : E) : E := fun l=>((if l=1 then 1 else 0)-ringN x 0*ringDR x l)/ringR x
def ringDN2 (x : E) : E := fun l=>((if l=2 then 1 else 0)-ringN x 1*ringDR x l)/ringR x
def ringDN3 (x : E) : E := fun l=>(ringDP x l-ringN x 2*ringDR x l)/ringR x
def ringDPsi (x : E) : E := fun l=>if l=3 then -x 4/(x 3^2+x 4^2)
  else if l=4 then x 3/(x 3^2+x 4^2) else 0
def ringW (x : E) : E := fun l=>ringN x 0*ringDN2 x l-ringN x 1*ringDN1 x l
def ringSinSq (x : E) : ℝ := ringN x 0^2+ringN x 1^2
def ringGam (x : E) : ℝ := (1+ringN x 2^2)/2
def ringDGam (x : E) : E := fun l=>ringN x 2*ringDN3 x l
def ringKFlat (b : ℝ) (x : E) : E := fun l=>
  (2/(1+ringN x 2^2))*(ringW x l+b*ringSinSq x*ringDPsi x l)
def ringH (b : ℝ) (x : E) : E := fun l=>(ringKFlat b x l-ringDGam x l)/ringGam x
def ringKK (x : E) : ℝ := 2*ringSinSq x/(1+ringN x 2^2)
def ringF (x : E) : ℝ := (ringKK x-ringGam x)/ringGam x^2

def ringWC (x : E) : ℝ := (3+ringN x 2^2)/(2*(1+ringN x 2^2))
def ringPC (b : ℝ) (x : E) : ℝ := (2*b)/(1+ringN x 2^2)
def ringPP (b ell : ℝ) (x : E) : ℝ := 2*b^2*ringSinSq x/(1+ringN x 2^2)+ell^2

def ringFullDomain : Set E := {x | proj4 x∈ringShellDomain}

lemma ringMetric_eq (b ell : ℝ) (x : E) (i j : I) :
    referenceTwistedNHEKRing b ell x i j=
      e 0 i*ringDR x j+ringDR x i*e 0 j+
      (ringR x-1)^2*ringF x*e 0 i*e 0 j+
      (ringR x-1)*(e 0 i*ringH b x j+ringH b x i*e 0 j)+
      ringGam x*(ringDN1 x i*ringDN1 x j+ringDN2 x i*ringDN2 x j+ringDN3 x i*ringDN3 x j)+
      ringWC x*ringW x i*ringW x j+
      ringPC b x*(ringW x i*ringDPsi x j+ringDPsi x i*ringW x j)+
      ringPP b ell x*ringDPsi x i*ringDPsi x j := by
  unfold referenceTwistedNHEKRing ringDR ringDN1 ringDN2 ringDN3 ringDPsi ringW ringH ringKFlat
    ringGam ringF ringKK ringDGam ringSinSq ringWC ringPC ringPP ringN ringR ringP ringDP
    ringUnit3 ringRho2 ringRho34 proj4
  simp
  ring

lemma ringFullDomain_open : IsOpen ringFullDomain :=
  ringShell_open.preimage continuous_proj4

lemma ringP_pos {x : E} (hx : x∈ringFullDomain) : 0<ringP x := ringRho34_pos hx
lemma ringR_pos {x : E} (hx : x∈ringFullDomain) : 0<ringR x := ringRho2_pos hx
lemma ringP_sq (x : E) : ringP x^2=x 3^2+x 4^2 := ringRho34_sq (proj4 x)
lemma ringGam_pos (x : E) : 0<ringGam x := by unfold ringGam; positivity
lemma ringN_sq {x : E} (hx : x∈ringFullDomain) : ringSinSq x+ringN x 2^2=1 :=
  ringUnit3_norm hx

lemma ringDR_eq (free : Bool) {x : E} (hx : x∈ringFullDomain) :
    ringDR x=(ringShell free).radialDir x := by
  ext i
  refine Fin.cases ?_ (fun k=>?_) i
  · rfl
  · change ringDR x k.succ=D4 k ringRadius (proj4 x)
    rw [ringRadius_partial hx]
    fin_cases k <;> simp [ringDR,ringNormal,ringN,ringUnit3,ringUnit2,ringDP,ringR,ringP,proj4] <;> ring

lemma ringR_smooth : ContDiffOn ℝ ∞ ringR ringFullDomain := by
  have h : ContDiffOn ℝ ∞ ringRho2 ringShellDomain := by
    have hr : ringRho2=fun X=>ringRadius X+1:=by funext X; unfold ringRadius; ring
    rw [hr]
    exact ringRadius_smooth.add contDiffOn_const
  exact h.comp contDiff_proj4.contDiffOn (fun _ hx=>hx)

lemma ringP_smooth : ContDiffOn ℝ ∞ ringP ringFullDomain :=
  ringRho34_smooth.comp contDiff_proj4.contDiffOn (fun _ hx=>hx)

lemma ringN_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (fun x=>ringN x i) ringFullDomain := by
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun x : E=>x 1 / ringR x) ringFullDomain
    exact (by fun_prop : ContDiffOn ℝ ∞ (fun x:E=>x 1) ringFullDomain).div ringR_smooth
      (fun _ hx=>(ringR_pos hx).ne')
  · change ContDiffOn ℝ ∞ (fun x : E=>x 2 / ringR x) ringFullDomain
    exact (by fun_prop : ContDiffOn ℝ ∞ (fun x:E=>x 2) ringFullDomain).div ringR_smooth
      (fun _ hx=>(ringR_pos hx).ne')
  · change ContDiffOn ℝ ∞ (fun x=> (ringP x-2) / ringR x) ringFullDomain
    exact (ringP_smooth.sub contDiffOn_const).div ringR_smooth (fun _ hx=>(ringR_pos hx).ne')

lemma ringDP_smooth (i : I) : ContDiffOn ℝ ∞ (fun x=>ringDP x i) ringFullDomain := by
  fin_cases i <;> simp only [ringDP] <;> try exact contDiffOn_const
  all_goals
    apply ContDiffOn.div (by fun_prop) ringP_smooth
    exact fun _ hx=>(ringP_pos hx).ne'

lemma ringDR_smooth (i : I) : ContDiffOn ℝ ∞ (fun x=>ringDR x i) ringFullDomain := by
  fin_cases i <;> simp only [ringDR] <;> try exact contDiffOn_const
  all_goals
    try exact (by fun_prop : ContDiffOn ℝ ∞ (fun x:E=>x _) ringFullDomain).div ringR_smooth (fun _ hx=>(ringR_pos hx).ne')
    exact ((ringP_smooth.sub contDiffOn_const).mul (ringDP_smooth _)).div ringR_smooth
      (fun _ hx=>(ringR_pos hx).ne')

lemma ringDN1_smooth (i : I) : ContDiffOn ℝ ∞ (fun x=>ringDN1 x i) ringFullDomain :=
  (contDiffOn_const.sub ((ringN_smooth 0).mul (ringDR_smooth i))).div ringR_smooth
    (fun _ hx=>(ringR_pos hx).ne')
lemma ringDN2_smooth (i : I) : ContDiffOn ℝ ∞ (fun x=>ringDN2 x i) ringFullDomain :=
  (contDiffOn_const.sub ((ringN_smooth 1).mul (ringDR_smooth i))).div ringR_smooth
    (fun _ hx=>(ringR_pos hx).ne')
lemma ringDN3_smooth (i : I) : ContDiffOn ℝ ∞ (fun x=>ringDN3 x i) ringFullDomain :=
  ((ringDP_smooth i).sub ((ringN_smooth 2).mul (ringDR_smooth i))).div ringR_smooth
    (fun _ hx=>(ringR_pos hx).ne')

lemma ringDPsi_smooth (i : I) : ContDiffOn ℝ ∞ (fun x=>ringDPsi x i) ringFullDomain := by
  have hd : ∀ x∈ringFullDomain, x 3^2+x 4^2≠0 := by
    intro x hx
    rw [← ringP_sq]
    exact pow_ne_zero _ (ringP_pos hx).ne'
  fin_cases i <;> simp only [ringDPsi] <;> try exact contDiffOn_const
  all_goals exact (by fun_prop : ContDiffOn ℝ ∞ _ ringFullDomain).div (by fun_prop) hd

lemma ringGam_smooth : ContDiffOn ℝ ∞ ringGam ringFullDomain :=
  (contDiffOn_const.add ((ringN_smooth 2).pow 2)).div contDiffOn_const (fun _ _=>by norm_num)

lemma ringW_smooth (i : I) : ContDiffOn ℝ ∞ (fun x=>ringW x i) ringFullDomain :=
  ((ringN_smooth 0).mul (ringDN2_smooth i)).sub ((ringN_smooth 1).mul (ringDN1_smooth i))

lemma ringSinSq_smooth : ContDiffOn ℝ ∞ ringSinSq ringFullDomain :=
  ((ringN_smooth 0).pow 2).add ((ringN_smooth 1).pow 2)

lemma ringDen_smooth : ContDiffOn ℝ ∞ (fun x=>1+ringN x 2^2) ringFullDomain :=
  contDiffOn_const.add ((ringN_smooth 2).pow 2)

lemma ringDen_ne (x : E) : 1+ringN x 2^2≠0 := by positivity

lemma ringKFlat_smooth (b : ℝ) (i : I) :
    ContDiffOn ℝ ∞ (fun x=>ringKFlat b x i) ringFullDomain :=
  (contDiffOn_const.div ringDen_smooth (fun _ _=>ringDen_ne _)).mul
    ((ringW_smooth i).add ((contDiffOn_const.mul ringSinSq_smooth).mul (ringDPsi_smooth i)))

lemma ringH_smooth (b : ℝ) (i : I) : ContDiffOn ℝ ∞ (fun x=>ringH b x i) ringFullDomain :=
  ((ringKFlat_smooth b i).sub ((ringN_smooth 2).mul (ringDN3_smooth i))).div
    ringGam_smooth (fun _ _=>(ringGam_pos _).ne')

lemma ringF_smooth : ContDiffOn ℝ ∞ ringF ringFullDomain :=
  (((contDiffOn_const.mul ringSinSq_smooth).div ringDen_smooth (fun _ _=>ringDen_ne _)).sub
    ringGam_smooth).div (ringGam_smooth.pow 2) (fun _ _=>pow_ne_zero _ (ringGam_pos _).ne')

lemma referenceRing_smooth (b ell : ℝ) (i j : I) :
    ContDiffOn ℝ ∞ (fun x=>referenceTwistedNHEKRing b ell x i j) ringFullDomain := by
  simp only [ringMetric_eq]
  have hr := ringR_smooth.sub (contDiffOn_const (c:=(1:ℝ)))
  have hWC : ContDiffOn ℝ ∞ ringWC ringFullDomain :=
    (contDiffOn_const.add ((ringN_smooth 2).pow 2)).div
      (contDiffOn_const.mul ringDen_smooth) (fun _ _=>mul_ne_zero (by norm_num) (ringDen_ne _))
  have hPC : ContDiffOn ℝ ∞ (ringPC b) ringFullDomain :=
    contDiffOn_const.div ringDen_smooth (fun _ _=>ringDen_ne _)
  have hPP : ContDiffOn ℝ ∞ (ringPP b ell) ringFullDomain :=
    ((contDiffOn_const.mul ringSinSq_smooth).div ringDen_smooth (fun _ _=>ringDen_ne _)).add contDiffOn_const
  have h0 := (contDiffOn_const (c:=e 0 i)).mul (ringDR_smooth j)
  have h1 := (ringDR_smooth i).mul (contDiffOn_const (c:=e 0 j))
  have h2 := (((hr.pow 2).mul ringF_smooth).mul (contDiffOn_const (c:=e 0 i))).mul (contDiffOn_const (c:=e 0 j))
  have h3 := hr.mul (((contDiffOn_const (c:=e 0 i)).mul (ringH_smooth b j)).add ((ringH_smooth b i).mul (contDiffOn_const (c:=e 0 j))))
  have h4 := ringGam_smooth.mul ((((ringDN1_smooth i).mul (ringDN1_smooth j)).add ((ringDN2_smooth i).mul (ringDN2_smooth j))).add
      ((ringDN3_smooth i).mul (ringDN3_smooth j)))
  have h5 := (hWC.mul (ringW_smooth i)).mul (ringW_smooth j)
  have h6 := hPC.mul (((ringW_smooth i).mul (ringDPsi_smooth j)).add ((ringDPsi_smooth i).mul (ringW_smooth j)))
  have h7 := (hPP.mul (ringDPsi_smooth i)).mul (ringDPsi_smooth j)
  exact ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7

lemma referenceRing_symm (b ell : ℝ) (x : E) : (referenceTwistedNHEKRing b ell x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,ringMetric_eq]
  ring

lemma referenceRing_form (b ell : ℝ) (x u w : E) :
    form (referenceTwistedNHEKRing b ell x) u w=
      u 0*mpCov (ringDR x) w+mpCov (ringDR x) u*w 0+
      (ringR x-1)^2*ringF x*u 0*w 0+
      (ringR x-1)*(u 0*mpCov (ringH b x) w+mpCov (ringH b x) u*w 0)+
      ringGam x*(mpCov (ringDN1 x) u*mpCov (ringDN1 x) w+
        mpCov (ringDN2 x) u*mpCov (ringDN2 x) w+mpCov (ringDN3 x) u*mpCov (ringDN3 x) w)+
      ringWC x*mpCov (ringW x) u*mpCov (ringW x) w+
      ringPC b x*(mpCov (ringW x) u*mpCov (ringDPsi x) w+mpCov (ringDPsi x) u*mpCov (ringW x) w)+
      ringPP b ell x*mpCov (ringDPsi x) u*mpCov (ringDPsi x) w := by
  simp only [form,ringMetric_eq,mpCov,Fin.sum_univ_five,e,Pi.single_apply]
  norm_num
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
