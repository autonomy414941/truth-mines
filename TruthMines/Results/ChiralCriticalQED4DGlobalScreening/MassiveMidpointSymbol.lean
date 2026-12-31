/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveKernelFourier

/-! # Centered link phases and real cosine symbols

The reversed-direction averaging convention uses displacement
z from a ν-link to a μ-link. Under simultaneous coordinate
reflection that displacement is −z+eν−eμ.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def siteCoordinateUnit (μ : Fin 4) : Site4D L := shiftSite 0 μ

def midpointReverse (μ ν : Fin 4) (z : Site4D L) : Site4D L :=
  -z+siteCoordinateUnit ν-siteCoordinateUnit μ

def midpointReverseEquiv (μ ν : Fin 4) : Site4D L≃Site4D L where
  toFun := midpointReverse μ ν
  invFun := midpointReverse μ ν
  left_inv z := by unfold midpointReverse; abel
  right_inv z := by unfold midpointReverse; abel

private theorem star_exp_imaginary (a : ℝ) :
    star (Complex.exp ((a:ℂ)*Complex.I))=Complex.exp (((-a:ℝ):ℂ)*Complex.I) := by
  change (starRingEnd ℂ) (Complex.exp ((a:ℂ)*Complex.I))=_
  rw [← Complex.exp_conj, map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  congr 1
  ring

theorem latticeCharacter_coordinateUnit (q : Site4D L) (μ : Fin 4) :
    latticeCharacter q (siteCoordinateUnit μ)=Complex.exp ((finiteWavevector q μ:ℂ)*Complex.I) := by
  unfold siteCoordinateUnit
  rw [latticeCharacter_shift,latticeCharacter_zero,one_mul]
  have h := finiteWavehat_brillouin q μ
  unfold finiteWavehat brillouinWavehat at h
  exact sub_left_inj.mp h

theorem latticeCharacter_neg_site (q z : Site4D L) :
    latticeCharacter q (-z)=star (latticeCharacter q z) := by
  rw [latticeCharacter_symm q (-z),← latticeCharacter_conj,latticeCharacter_symm z q]

theorem latticeCharacter_phase (q z : Site4D L) :
    star (latticeCharacter q z)=Complex.exp (((-latticeHessianPhase (finiteWavevector q) z:ℝ):ℂ)*Complex.I) := by
  have h := fullMomentumPhase_eq_character (L := L) (fun μ ↦ Int.ofNat (q μ).val) z
  have he : (fun μ ↦ ((Int.ofNat (q μ).val:ℤ):ZMod (L μ)))=q := by funext μ; simp
  rw [he] at h
  rw [← h]
  unfold fullMomentumPhase latticeHessianPhase finiteWavevector
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply congrArg (fun a : ℂ ↦ -a*Complex.I)
  apply Finset.sum_congr rfl
  intro μ _
  rw [show ((Int.ofNat (q μ).val:ℤ):ℂ)=(q μ).val from Int.cast_natCast _]
  ring

def midpointPhase (q : Site4D L) (μ ν : Fin 4) : ℝ :=
  (finiteWavevector q μ-finiteWavevector q ν)/2

def midpointFourierFactor (q : Site4D L) (μ ν : Fin 4) (z : Site4D L) : ℂ :=
  Complex.exp (((-midpointPhase q μ ν:ℝ):ℂ)*Complex.I)*star (latticeCharacter q z)

theorem midpointFourierFactor_reverse (q : Site4D L) (μ ν : Fin 4) (z : Site4D L) :
    midpointFourierFactor q μ ν (midpointReverse μ ν z)=star (midpointFourierFactor q μ ν z) := by
  unfold midpointFourierFactor midpointReverse
  rw [sub_eq_add_neg,latticeCharacter_add,latticeCharacter_add,latticeCharacter_neg_site,
    latticeCharacter_neg_site,latticeCharacter_coordinateUnit,latticeCharacter_coordinateUnit,
    star_mul,star_mul,star_star,star_star,star_mul,star_star,star_exp_imaginary,star_exp_imaginary]
  unfold midpointPhase
  push_cast
  calc
    _ = (Complex.exp (((-(finiteWavevector q μ-finiteWavevector q ν)/2:ℝ):ℂ)*Complex.I)*
      Complex.exp (((-finiteWavevector q ν:ℝ):ℂ)*Complex.I)*
      Complex.exp (((finiteWavevector q μ:ℝ):ℂ)*Complex.I))*latticeCharacter q z := by
      push_cast; ring
    _ = _ := by
      rw [← Complex.exp_add,← Complex.exp_add]
      have he : Complex.exp (((-(finiteWavevector q μ-finiteWavevector q ν)/2:ℝ):ℂ)*Complex.I+
          ((-finiteWavevector q ν:ℝ):ℂ)*Complex.I+((finiteWavevector q μ:ℝ):ℂ)*Complex.I)=
          Complex.exp ((((finiteWavevector q μ-finiteWavevector q ν)/2:ℝ):ℂ)*Complex.I) := by
        congr 1
        push_cast
        ring
      rw [he]
      push_cast
      ring

def midpointKernelSymbol (K : Fin 4→Fin 4→Site4D L→ℝ) (q : Site4D L) (μ ν : Fin 4) : ℂ :=
  Complex.exp (((-midpointPhase q μ ν:ℝ):ℂ)*Complex.I)*latticeKernelFourierSymbol K q μ ν

theorem midpointKernelSymbol_sum (K : Fin 4→Fin 4→Site4D L→ℝ) (q : Site4D L) (μ ν : Fin 4) :
    midpointKernelSymbol K q μ ν=∑ z : Site4D L,(K μ ν z:ℂ)*midpointFourierFactor q μ ν z := by
  unfold midpointKernelSymbol latticeKernelFourierSymbol midpointFourierFactor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem midpointKernelSymbol_real (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ μ ν z,K μ ν (midpointReverse μ ν z)=K μ ν z)
    (q : Site4D L) (μ ν : Fin 4) :
    star (midpointKernelSymbol K q μ ν)=midpointKernelSymbol K q μ ν := by
  rw [midpointKernelSymbol_sum,star_sum]
  calc
    _ = ∑ z : Site4D L,(K μ ν (midpointReverse μ ν z):ℂ)*midpointFourierFactor q μ ν (midpointReverse μ ν z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [star_mul,show star (K μ ν z:ℂ)=(K μ ν z:ℂ) from Complex.conj_ofReal _,
        ← midpointFourierFactor_reverse,hK]
      ring
    _ = _ := Equiv.sum_comp (midpointReverseEquiv μ ν) (fun z ↦ (K μ ν z:ℂ)*midpointFourierFactor q μ ν z)

theorem midpointKernelSymbol_re (K : Fin 4→Fin 4→Site4D L→ℝ) (q : Site4D L) (μ ν : Fin 4) :
    (midpointKernelSymbol K q μ ν).re=
      (∑ z : Site4D L,K μ ν z)*Real.cos (midpointPhase q μ ν)+
      latticeCosineRemainder K (finiteWavevector q) μ ν := by
  rw [midpointKernelSymbol_sum,Complex.re_sum]
  have he (z : Site4D L) : (midpointFourierFactor q μ ν z).re=
      Real.cos (latticeHessianPhase (finiteWavevector q) z+midpointPhase q μ ν) := by
    unfold midpointFourierFactor
    rw [latticeCharacter_phase,← Complex.exp_add]
    rw [show ((-midpointPhase q μ ν:ℝ):ℂ)*Complex.I+
      ((-latticeHessianPhase (finiteWavevector q) z:ℝ):ℂ)*Complex.I=
      ((-(latticeHessianPhase (finiteWavevector q) z+midpointPhase q μ ν):ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  simp_rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]
  unfold latticeCosineRemainder midpointPhase
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

theorem latticeKernelFourierSymbol_norm_eq_abs (K : Fin 4→Fin 4→Site4D L→ℝ)
    (hK : ∀ μ ν z,K μ ν (midpointReverse μ ν z)=K μ ν z)
    (q : Site4D L) (μ ν : Fin 4) :
    ‖latticeKernelFourierSymbol K q μ ν‖=|(midpointKernelSymbol K q μ ν).re| := by
  have h := congrArg Complex.im (midpointKernelSymbol_real K hK q μ ν)
  simp only [← starRingEnd_apply,Complex.conj_im] at h
  have hz : (midpointKernelSymbol K q μ ν).im=0 := by linarith
  have he : midpointKernelSymbol K q μ ν=((midpointKernelSymbol K q μ ν).re:ℂ) := by
    apply Complex.ext <;> simp [hz]
  have hn : ‖midpointKernelSymbol K q μ ν‖=‖latticeKernelFourierSymbol K q μ ν‖ := by
    unfold midpointKernelSymbol
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [← hn,he,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
