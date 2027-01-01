/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianAliasAlgebra
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianBernstein
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Exact fine and coarse Fourier symbols

The symbols act on the genuine four link directions for each of the sixteen
aliases. The block average is the cos-square product plus the Shapley
path term; the latter is longitudinal at the coarse momentum. All
identities below hold on the full unit torus.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

open Wegner

abbrev FourierLink := Axis→ℂ
abbrev FourierCell := Vertex→FourierLink

def fourierEnergy (v : FourierLink) : ℝ := ∑ i,Complex.normSq (v i)

def fourierInner (v w : FourierLink) : ℂ := ∑ i,star (v i)*w i

def fineGradient (z : FourierLink) : FourierLink := fun i=>z i-1

def coarseGradient (z : FourierLink) : FourierLink := fun i=>z i^2-1

def aliasPhase (z : FourierLink) (l : Vertex) : FourierLink :=
  fun i=>if vertexBit l i then -z i else z i

def halfS (z : FourierLink) (i : Axis) : ℝ := Complex.normSq (z i-1)/4

def halfC (z : FourierLink) (i : Axis) : ℝ := Complex.normSq (z i+1)/4

theorem fourierEnergy_nonneg (v : FourierLink) : 0≤fourierEnergy v :=
  Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _

theorem fourierEnergy_eq_zero {v : FourierLink} : fourierEnergy v=0 ↔ v=0 := by
  constructor
  · intro h
    funext i
    have hi : Complex.normSq (v i)≤fourierEnergy v :=
      Finset.single_le_sum (fun j _=>Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp (le_antisymm (h ▸ hi) (Complex.normSq_nonneg _))
  · rintro rfl
    simp [fourierEnergy]

theorem unit_normSq {z : FourierLink} (hz : ∀ i,‖z i‖=1) (i : Axis) :
    Complex.normSq (z i)=1 := by rw [Complex.normSq_eq_norm_sq,hz]; norm_num

theorem halfS_formula {z : FourierLink} (hz : ∀ i,‖z i‖=1) (i : Axis) :
    halfS z i=(1-(z i).re)/2 := by
  have h := unit_normSq hz i
  simp only [Complex.normSq_apply] at h
  simp [halfS,Complex.normSq_apply]
  nlinarith

theorem halfC_formula {z : FourierLink} (hz : ∀ i,‖z i‖=1) (i : Axis) :
    halfC z i=(1+(z i).re)/2 := by
  have h := unit_normSq hz i
  simp only [Complex.normSq_apply] at h
  simp [halfC,Complex.normSq_apply]
  nlinarith

theorem halfS_nonneg (z : FourierLink) (i : Axis) : 0≤halfS z i :=
  div_nonneg (Complex.normSq_nonneg _) (by norm_num)

theorem halfS_le_half {z : FourierLink} (hz : ∀ i,‖z i‖=1) (hRe : ∀ i,0≤(z i).re)
    (i : Axis) : halfS z i≤1/2 := by rw [halfS_formula hz]; linarith [hRe i]

theorem halfC_eq_one_sub {z : FourierLink} (hz : ∀ i,‖z i‖=1) (i : Axis) :
    halfC z i=1-halfS z i := by
  rw [halfC_formula hz,halfS_formula hz]
  ring

theorem aliasPhase_unit {z : FourierLink} (hz : ∀ i,‖z i‖=1) (l : Vertex) (i : Axis) :
    ‖aliasPhase z l i‖=1 := by
  unfold aliasPhase
  split <;> simp [hz i]

theorem aliasPhase_square (z : FourierLink) (l : Vertex) (i : Axis) :
    (aliasPhase z l i)^2=z i^2 := by unfold aliasPhase; split <;> ring

theorem aliasPhase_halfS {z : FourierLink} (hz : ∀ i,‖z i‖=1) (l : Vertex) (i : Axis) :
    halfS (aliasPhase z l) i=aliasS (halfS z) l i := by
  rw [halfS_formula (aliasPhase_unit hz l)]
  unfold aliasS aliasC aliasPhase
  split <;> simp [halfS_formula hz]
  ring

theorem aliasPhase_halfC {z : FourierLink} (hz : ∀ i,‖z i‖=1) (l : Vertex) (i : Axis) :
    halfC (aliasPhase z l) i=aliasC (halfS z) l i := by
  rw [halfC_eq_one_sub (aliasPhase_unit hz l),aliasPhase_halfS hz]
  simp [aliasS]

theorem fineGradient_energy (z : FourierLink) :
    fourierEnergy (fineGradient z)=4*(∑ i,halfS z i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [halfS,fineGradient]
  ring

theorem coarseGradient_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1) :
    fourierEnergy (coarseGradient z)=4*(∑ i,baseU (halfS z) i) := by
  rw [Finset.mul_sum]
  unfold fourierEnergy
  apply Finset.sum_congr rfl
  intro i _
  have hfactor : coarseGradient z i=(z i-1)*(z i+1) := by unfold coarseGradient; ring
  rw [hfactor,Complex.normSq_mul,baseU,← halfC_eq_one_sub hz]
  unfold halfS halfC
  ring

theorem aliasGradient_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1) (l : Vertex) :
    fourierEnergy (fineGradient (aliasPhase z l))=4*aliasSigma (halfS z) l := by
  rw [fineGradient_energy,aliasSigma]
  simp_rw [aliasPhase_halfS hz]

/-- Exact four-direction symbol of the symmetric 81-shift straight-link
block derivative, in the Laurent-factorized form of Claim 8. -/
def blockedSymbol (z : FourierLink) (v : FourierLink) : FourierLink := fun i =>
  ((∏ j,halfC z j:ℝ):ℂ)*(1+z i)*v i+
    coarseGradient z i*(∑ j,star (fineGradient z j)*((shapley (halfC z) j:ℝ):ℂ)*v j)

theorem blockedSymbol_add (z v w : FourierLink) :
    blockedSymbol z (v+w)=blockedSymbol z v+blockedSymbol z w := by
  funext i
  simp only [blockedSymbol,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem blockedSymbol_smul (z v : FourierLink) (a : ℂ) :
    blockedSymbol z (a • v)=a • blockedSymbol z v := by
  funext i
  simp only [blockedSymbol,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  ring_nf
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem blockedSymbol_gradient {z : FourierLink} (hz : ∀ i,‖z i‖=1) :
    blockedSymbol z (fineGradient z)=coarseGradient z := by
  have hg := shapley_partition (halfC z)
  have hg' : (∏ j,halfC z j)+(∑ j,Complex.normSq (fineGradient z j)*shapley (halfC z) j)=1 := by
    convert hg using 2
    apply Finset.sum_congr rfl
    intro j _
    rw [halfC_eq_one_sub hz]
    unfold halfS fineGradient
    ring
  have hc : (∑ j,star (fineGradient z j)*((shapley (halfC z) j:ℝ):ℂ)*fineGradient z j) =
      ((∑ j,Complex.normSq (fineGradient z j)*shapley (halfC z) j:ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    change starRingEnd ℂ (fineGradient z j)*_ *fineGradient z j =
      (starRingEnd ℂ (fineGradient z j)*fineGradient z j)*_
    ring
  funext i
  unfold blockedSymbol
  rw [hc]
  have hdir : (1+z i)*fineGradient z i=coarseGradient z i := by
    unfold fineGradient coarseGradient
    ring
  rw [mul_assoc,hdir]
  have hgr := congrArg Complex.ofReal hg'
  rw [Complex.ofReal_add,Complex.ofReal_one] at hgr
  linear_combination coarseGradient z i*hgr

/-- The native complex curl square is the six oriented-plane squares. -/
def fourierCurlEnergy (f v : FourierLink) : ℝ :=
  ∑ p : PlaneAxes,Complex.normSq (f p.1.1*v p.1.2-f p.1.2*v p.1.1)

private theorem planes_univ : (Finset.univ : Finset PlaneAxes) =
    {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
      ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by decide

/-- Exact complex Lagrange identity, including zero momentum. -/
theorem fourierCurlEnergy_eq (f v : FourierLink) :
    fourierCurlEnergy f v=fourierEnergy f*fourierEnergy v-Complex.normSq (fourierInner f v) := by
  simp [fourierCurlEnergy,fourierEnergy,fourierInner,planes_univ,Fin.sum_univ_succ,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- Exact orthogonal removal of the gauge direction. -/
def fourierProject (f v : FourierLink) : FourierLink :=
  fun i=>v i-f i*(fourierInner f v/(fourierEnergy f:ℂ))

theorem fourierInner_self (f : FourierLink) :
    fourierInner f f=(fourierEnergy f:ℂ) := by
  rw [fourierInner,fourierEnergy,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change starRingEnd ℂ (f i)*f i=_
  rw [Complex.normSq_eq_conj_mul_self]

theorem fourierInner_project {f v : FourierLink} (hf : 0<fourierEnergy f) :
    fourierInner f (fourierProject f v)=0 := by
  unfold fourierProject
  simp only [fourierInner,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  have h := fourierInner_self f
  rw [fourierInner] at h
  rw [h]
  have hne : (fourierEnergy f:ℂ)≠0 := by exact_mod_cast hf.ne'
  field_simp
  simp

theorem fourierProject_parallel {f : FourierLink} (hf : 0<fourierEnergy f) (a : ℂ) :
    fourierProject f (fun i=>f i*a)=0 := by
  funext i
  unfold fourierProject
  have h : fourierInner f (fun j=>f j*a)=(fourierEnergy f:ℂ)*a := by
    rw [← fourierInner_self f]
    simp only [fourierInner,← mul_assoc,Finset.sum_mul]
  rw [h]
  have hne : (fourierEnergy f:ℂ)≠0 := by exact_mod_cast hf.ne'
  field_simp
  simp

/-- Curl is unaffected by deleting the longitudinal component. -/
theorem fourierCurlEnergy_project (f v : FourierLink) :
    fourierCurlEnergy f (fourierProject f v)=fourierCurlEnergy f v := by
  unfold fourierCurlEnergy
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  unfold fourierProject
  ring

theorem fourierProject_energy {f : FourierLink} (hf : 0<fourierEnergy f)
    (v : FourierLink) :
    fourierEnergy (fourierProject f v)=fourierEnergy v-
      Complex.normSq (fourierInner f v)/fourierEnergy f := by
  have h := fourierCurlEnergy_project f v
  rw [fourierCurlEnergy_eq,fourierCurlEnergy_eq,fourierInner_project hf] at h
  simp only [Complex.normSq_zero,sub_zero] at h
  field_simp
  nlinarith

theorem fourierProject_energy_le {f : FourierLink} (hf : 0<fourierEnergy f) (v : FourierLink) :
    fourierEnergy (fourierProject f v)≤fourierEnergy v := by
  rw [fourierProject_energy hf]
  exact sub_le_self _ (div_nonneg (Complex.normSq_nonneg _) hf.le)

theorem fourierEnergy_smul (a : ℂ) (v : FourierLink) :
    fourierEnergy (a • v)=Complex.normSq a*fourierEnergy v := by
  simp only [fourierEnergy,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]

theorem fourierProject_add (f v w : FourierLink) :
    fourierProject f (v+w)=fourierProject f v+fourierProject f w := by
  funext i
  simp only [fourierProject,fourierInner,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  ring

theorem fourierProject_eq_of_inner_zero {f v : FourierLink} (h : fourierInner f v=0) :
    fourierProject f v=v := by
  funext i
  simp [fourierProject,h]

/-- Exact variance of a real diagonal on the gradient line. -/
theorem fourierProject_diagonal_variance {f : FourierLink} (hf : 0<fourierEnergy f)
    (d : Axis→ℝ) :
    fourierEnergy (fourierProject f (fun i=>(d i:ℂ)*f i)) =
      (∑ p : PlaneAxes,Complex.normSq (f p.1.1)*Complex.normSq (f p.1.2)*
        (d p.1.1-d p.1.2)^2)/fourierEnergy f := by
  let v : FourierLink := fun i=>(d i:ℂ)*f i
  have h := fourierCurlEnergy_project f v
  rw [fourierCurlEnergy_eq,fourierInner_project hf,Complex.normSq_zero,sub_zero] at h
  have he : fourierCurlEnergy f v =
       ∑ p : PlaneAxes,Complex.normSq (f p.1.1)*Complex.normSq (f p.1.2)*
        (d p.1.1-d p.1.2)^2 := by
    unfold fourierCurlEnergy
    apply Finset.sum_congr rfl
    intro p _
    have hterm : f p.1.1*v p.1.2-f p.1.2*v p.1.1 =
        f p.1.1*f p.1.2*((d p.1.2-d p.1.1:ℝ):ℂ) := by
      dsimp [v]
      push_cast
      ring
    rw [hterm,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal]
    ring
  rw [he] at h
  change fourierEnergy (fourierProject f v)=_
  apply (eq_div_iff hf.ne').2
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
