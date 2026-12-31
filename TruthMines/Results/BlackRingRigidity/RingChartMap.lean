/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingCoframe
public import TruthMines.Results.BlackRingRigidity.RingEFPolynomials
public import TruthMines.Results.BlackRingRigidity.CanonicalRingJets
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local angular representatives suffice for the canonical-coordinate
pullback: the arctangent is used only where the corresponding Cartesian
first coordinate is nonzero. No assertion of a global angular lift is
needed. -/

@[expose] public noncomputable section
open Set TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel

def slit (ν : ℝ) : Set E :=
  {x | x∈ringRegular ∧ x 1≠0 ∧ x 3≠0 ∧ 1+ν*ringEta x≠0 ∧ F ν (ringEta x)≠0}

def chart (ν : ℝ) (x : E) : E :=
  ![x 0+timeShift ν (ringEta x), ringXi x, ringEta x,
    Real.arctan (x 2/x 1),Real.arctan (x 4/x 3)+angularShift ν (ringEta x)]

theorem u1_pos_of_slit {ν : ℝ} {x : E} (hx : x∈slit ν) : 0<u1 x := by
  change _ ∧ x 1≠0 ∧ _ at hx
  unfold u1
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx.2.1) (sq_nonneg _)

theorem u2_pos_of_slit {ν : ℝ} {x : E} (hx : x∈slit ν) : 0<u2 x := by
  change _ ∧ x 1≠0 ∧ x 3≠0 ∧ _ at hx
  unfold u2
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx.2.2.1) (sq_nonneg _)

theorem strict_latitude {ν : ℝ} {x : E} (hx : x∈slit ν) :
    -1 < ringXi x ∧ ringXi x < 1 := by
  have hσ : 0<sigma0 x := hx.1
  have hp : 0<4*u1 x/(sigma0 x)^2 := div_pos (mul_pos (by norm_num) (u1_pos_of_slit hx)) (sq_pos_of_pos hσ)
  rw [← ringXi_square_deficit hσ] at hp
  have hb := ringXi_bounds hσ
  constructor <;> nlinarith

theorem strict_eta {ν : ℝ} {x : E} (hx : x∈slit ν) : ringEta x < -1 := by
  have hσ : 0<sigma0 x := hx.1
  have hp : 0<4*u2 x/(sigma0 x)^2 := div_pos (mul_pos (by norm_num) (u2_pos_of_slit hx)) (sq_pos_of_pos hσ)
  rw [← ringEta_square_excess hσ] at hp
  have hb := ringEta_le_neg_one hσ
  by_contra! h
  rw [le_antisymm hb h] at hp
  norm_num at hp

theorem chart_mapsTo {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) : MapsTo (chart ν) (slit ν) (belt ν) := by
  intro x hx
  obtain ⟨hξ₁,hξ₂⟩ := strict_latitude hx
  have hη := strict_eta hx
  change F ν (ringXi x) ≠0 ∧ F ν (ringEta x)≠0 ∧ G ν (ringXi x)≠0 ∧
    G ν (ringEta x)≠0 ∧ ringXi x-ringEta x≠0
  have hG : G ν (ringEta x) ≠ 0 := by
    unfold G
    apply mul_ne_zero _ hx.2.2.2.1
    exact (show 1-(ringEta x)^2<0 by
      nlinarith [mul_pos (by linarith : 0 < -1-ringEta x) (by linarith : 0 < 1-ringEta x)]).ne
  exact ⟨(F_latitude_pos hν hν1 hξ₁).ne',hx.2.2.2.2,
    (G_latitude_pos hν hν1 hξ₁ hξ₂).ne',hG,(by linarith : 0<ringXi x-ringEta x).ne'⟩

theorem hasDerivAt_efPrimitive {ν η : ℝ} (hν : 0<ν) (hη : 1+ν*η≠0) :
    HasDerivAt (efPrimitive ν) ((η+1)/(1+ν*η)) η := by
  have hL := (Real.hasDerivAt_log hη).comp η (((hasDerivAt_id η).const_mul ν).const_add 1)
  have h := ((hasDerivAt_id η).div_const ν).add (hL.const_mul ((ν-1)/ν^2))
  convert h using 1
  · funext y
    simp [efPrimitive]
  · have hη' : 1+η*ν≠0 := by simpa [mul_comm] using hη
    field_simp [hν.ne',hη,hη']
    ring

theorem hasDerivAt_timeShift {ν η : ℝ} (hν : 0<ν) (hη : 1+ν*η≠0) :
    HasDerivAt (timeShift ν) (efBt ν η) η := by
  convert (hasDerivAt_efPrimitive hν hη).const_mul
    (Real.sqrt (2/(1-ν))*ν^3/(ν-1)^2) using 1
  · rfl
  · unfold efBt
    simp only [div_eq_mul_inv,mul_inv]
    ring

theorem hasDerivAt_angularShift {ν η : ℝ} (hν : 0<ν) (hη : 1+ν*η≠0) :
    HasDerivAt (angularShift ν) (efBψ ν η) η := by
  convert (hasDerivAt_efPrimitive hν hη).const_mul
    (-(1/Real.sqrt (1-ν^2))*ν^3/(ν-1)) using 1
  · rfl
  · unfold efBψ
    simp only [div_eq_mul_inv,mul_inv]
    ring

private def proj (i : I) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

theorem D_arctan_ratio {a b i : I} {x : E} (ha : x a≠0) :
    D i (fun y => Real.arctan (y b/y a)) x =
      (-x b*e i a+x a*e i b)/(x a^2+x b^2) := by
  have hinv := (hasDerivAt_inv ha).comp_hasFDerivAt x (proj a).hasFDerivAt
  have hR := (proj b).hasFDerivAt.mul hinv
  have hd := (Real.hasDerivAt_arctan (x b/x a)).comp_hasFDerivAt_of_eq x hR
    (by simp [proj,div_eq_mul_inv])
  have he : (fun y => Real.arctan (y b/y a)) =
      Real.arctan ∘ ((proj b : E → ℝ)*((fun z => z⁻¹) ∘ (proj a : E → ℝ))) := by
    funext y
    simp [proj,div_eq_mul_inv]
  unfold D Coordinate.partialAlong
  rw [he,hd.fderiv]
  simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul,proj,
    ContinuousLinearMap.proj_apply,Function.comp_apply]
  field_simp [ha,show x a^2+x b^2≠0 by positivity]

theorem D_chart_time {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) (i : I) :
    D i (fun y => chart ν y 0) x=e i 0+efBt ν (ringEta x)*D i ringEta x := by
  have hd := ((contDiffOn_ringEta.contDiffAt (ringRegular_open.mem_nhds hx.1)).differentiableAt (by simp))
  have hS := (hasDerivAt_timeShift hν hx.2.2.2.1).comp_hasFDerivAt x hd.hasFDerivAt
  change fderiv ℝ (fun y => (proj 0) y+(timeShift ν ∘ ringEta) y) x (e i)=_
  rw [fderiv_fun_add (proj 0).differentiableAt hS.differentiableAt,hS.fderiv,(proj 0).fderiv]
  simp [D,Coordinate.partialAlong,proj]

theorem D_chart_ring {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) (i : I) :
    D i (fun y => chart ν y 4) x =
      ringOm2 x i/u2 x+efBψ ν (ringEta x)*D i ringEta x := by
  have hd := ((contDiffOn_ringEta.contDiffAt (ringRegular_open.mem_nhds hx.1)).differentiableAt (by simp))
  have hS := (hasDerivAt_angularShift hν hx.2.2.2.1).comp_hasFDerivAt x hd.hasFDerivAt
  have hA : DifferentiableAt ℝ (fun y : E => Real.arctan (y 4/y 3)) x :=
    by
      have h4 : DifferentiableAt ℝ (fun y : E => y 4) x := (proj 4).differentiableAt
      have h3 : DifferentiableAt ℝ (fun y : E => y 3) x := (proj 3).differentiableAt
      have hR : DifferentiableAt ℝ (fun y : E => y 4/y 3) x := by
        have h := h4.mul (h3.inv hx.2.2.1)
        change DifferentiableAt ℝ (fun y : E => y 4 * (y 3)⁻¹) x at h
        simpa only [div_eq_mul_inv] using h
      exact (Real.differentiableAt_arctan _).comp x hR
  change Coordinate.partialAlong e i (fun y => Real.arctan (y 4/y 3)+(angularShift ν ∘ ringEta) y) x=_
  rw [Coordinate.partialAlong_add e hA hS.differentiableAt]
  change D i (fun y => Real.arctan (y 4/y 3)) x + Coordinate.partialAlong e i
    (angularShift ν ∘ ringEta) x = _
  rw [D_arctan_ratio hx.2.2.1,Coordinate.partialAlong,hS.fderiv]
  fin_cases i <;> simp [D,Coordinate.partialAlong,ringOm2,u2,e]

theorem slit_open (ν : ℝ) : IsOpen (slit ν) := by
  let U := ringRegular ∩ {x : E | x 1≠0} ∩ {x : E | x 3≠0}
  have hU : IsOpen U := (ringRegular_open.inter (isOpen_ne_fun (continuous_apply 1) continuous_const)).inter
    (isOpen_ne_fun (continuous_apply 3) continuous_const)
  have hsub : U⊆ringRegular := fun _ hx => hx.1.1
  have hE := contDiffOn_ringEta.continuousOn.mono hsub
  have hA : ContinuousOn (fun x => 1+ν*ringEta x) U :=
    continuousOn_const.add (continuousOn_const.mul hE)
  have hB : ContinuousOn (fun x => F ν (ringEta x)) U := by
    unfold F
    exact continuousOn_const.add (continuousOn_const.mul hE)
  have hoA := hA.isOpen_inter_preimage hU (isOpen_compl_singleton (x:= (0:ℝ)))
  have hoB := hB.isOpen_inter_preimage hU (isOpen_compl_singleton (x:= (0:ℝ)))
  convert hoA.inter hoB using 1
  ext x
  simp [slit,U,and_assoc,and_left_comm,and_comm]

theorem chart_smooth (ν : ℝ) : ContDiffOn ℝ ∞ (chart ν) (slit ν) := by
  have hx1 : ∀ x∈slit ν,x 1≠0 := fun _ hx => hx.2.1
  have hx3 : ∀ x∈slit ν,x 3≠0 := fun _ hx => hx.2.2.1
  have hξ := contDiffOn_ringXi.mono (fun _ hx => hx.1 : slit ν ⊆ ringRegular)
  have hη := contDiffOn_ringEta.mono (fun _ hx => hx.1 : slit ν ⊆ ringRegular)
  have hLog : ContDiffOn ℝ ∞ (fun x => Real.log (1+ν*ringEta x)) (slit ν) :=
    Real.contDiffOn_log.comp (contDiffOn_const.add (contDiffOn_const.mul hη))
      (fun x hx => hx.2.2.2.1)
  have hP : ContDiffOn ℝ ∞ (fun x => efPrimitive ν (ringEta x)) (slit ν) :=
    (hη.div_const ν).add (contDiffOn_const.mul hLog)
  have hT : ContDiffOn ℝ ∞ (fun x => timeShift ν (ringEta x)) (slit ν) :=
    contDiffOn_const.mul hP
  have hS : ContDiffOn ℝ ∞ (fun x => angularShift ν (ringEta x)) (slit ν) :=
    contDiffOn_const.mul hP
  have hφ : ContDiffOn ℝ ∞ (fun x : E => Real.arctan (x 2/x 1)) (slit ν) :=
    Real.contDiff_arctan.comp_contDiffOn ((proj 2).contDiff.contDiffOn.div (proj 1).contDiff.contDiffOn hx1)
  have hψ : ContDiffOn ℝ ∞ (fun x : E => Real.arctan (x 4/x 3)) (slit ν) :=
    Real.contDiff_arctan.comp_contDiffOn ((proj 4).contDiff.contDiffOn.div (proj 3).contDiff.contDiffOn hx3)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (proj 0).contDiff.contDiffOn.add hT
  · exact hξ
  · exact hη
  · exact hφ
  · exact hψ.add hS

/-- The actual matrix of coordinate derivatives. -/
def chartJac (ν : ℝ) (x : E) : Matrix I I ℝ := fun j i => D i (fun y => chart ν y j) x

theorem chartJac_entry {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) (i : I) :
    chartJac ν x 0 i=e 0 i+efBt ν (ringEta x)*(2/sigma0 x)*scaledDEta x i ∧
    chartJac ν x 1 i=(2/sigma0 x)*scaledDXi x i ∧
    chartJac ν x 2 i=(2/sigma0 x)*scaledDEta x i ∧
    chartJac ν x 3 i=ringOm1 x i/u1 x ∧
    chartJac ν x 4 i=ringOm2 x i/u2 x+efBψ ν (ringEta x)*(2/sigma0 x)*scaledDEta x i := by
  have hσ : 0<sigma0 x := hx.1
  constructor
  · rw [chartJac,D_chart_time hν hx,D_ringEta hσ]
    fin_cases i <;> simp [e,mul_assoc]
  constructor
  · exact D_ringXi hσ i
  constructor
  · exact D_ringEta hσ i
  constructor
  · change D i (fun y => Real.arctan (y 2/y 1)) x=_
    rw [D_arctan_ratio hx.2.1]
    fin_cases i <;> simp [ringOm1,u1,e]
  · rw [chartJac,D_chart_ring hν hx,D_ringEta hσ,mul_assoc]

end TruthMines.Results.BlackRingRigidity.RingModel
