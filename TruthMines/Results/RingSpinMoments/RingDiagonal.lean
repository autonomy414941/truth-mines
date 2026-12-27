module

public import TruthMines.Results.RingSpinMoments.Statement.RingMetric
public import TruthMines.Results.RingSpinMoments.Responses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Diagonal identities in the original ring variables, before choosing
coordinates on the end. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace RingData

variable (r : RingData)

lemma one_nu_ne : 1 - (r.nu : ℂ) ≠ 0 := by
  exact_mod_cast (sub_ne_zero.mpr r.n_lt.ne')

lemma axis_ne : r.axisFactor ≠ 0 :=
  div_ne_zero (by norm_num) r.one_nu_ne

lemma f_sum : r.fLeft + r.fRight = C (1-(r.nu:ℂ))*r.diagonal := by
  simp only [fLeft,fRight,diagonal,map_neg,map_add,map_mul,map_pow,map_sub,map_one,map_ofNat]
  ring

lemma H_start : r.H (-1 : ℂ) (-1) ≠ 0 := by
  have e : r.H (-1 : ℂ) (-1) =
      (1-(r.nu:ℂ))*(1+(r.nu:ℂ)-(r.l:ℂ))^2 := by
    simp [H]
    ring
  rw [e]
  have hh : 1+(r.nu:ℂ)-(r.l:ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr r.upper.ne')
  exact mul_ne_zero r.one_nu_ne (pow_ne_zero 2 hh)

lemma lapse_start : r.lapseFactor (-1 : ℂ) (-1) ≠ 0 := by
  have hl : (r.l:ℂ) ≠ 0 := by exact_mod_cast r.l_pos.ne'
  simp [lapseFactor,hl,r.one_nu_ne]

variable {S T : Type*} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]

lemma H_diag (u : S) : r.H u u = aeval u r.diagonal := by
  simp only [diagonal,H,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X,map_one,map_ofNat]
  ring

lemma base_diag (u : S) : r.base u u = aeval u r.P := by
  rw [base,H_diag,P,map_mul,aeval_C]
  rfl

lemma f_diag (u : S) :
    r.fStar u u = algebraMap ℂ S r.axisFactor * aeval u r.G * r.H u u := by
  have h : r.radialFactor * (1-(r.nu:ℂ)) = r.axisFactor := by
    unfold radialFactor axisFactor
    have he := r.one_nu_ne
    field_simp
  rw [fStar,← mul_add,← map_add,f_sum,map_mul,aeval_C,← H_diag,← h,map_mul]
  ring

variable (φ : S →ₐ[ℂ] T) (x y : S)

lemma map_H : φ (r.H x y) = r.H (φ x) (φ y) := by
  simp only [H,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,AlgHom.commutes]

lemma map_base : φ (r.base x y) = r.base (φ x) (φ y) := by
  rw [base,map_mul,AlgHom.commutes,map_H]
  rfl

lemma map_fStar : φ (r.fStar x y) = r.fStar (φ x) (φ y) := by
  simp only [fStar,map_add,map_mul,AlgHom.commutes,← aeval_algHom_apply]

lemma map_jStar : φ (r.jStar x y) = r.jStar (φ x) (φ y) := by
  simp only [jStar,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,AlgHom.commutes]

lemma map_lapseFactor : φ (r.lapseFactor x y) = r.lapseFactor (φ x) (φ y) := by
  simp only [lapseFactor,map_mul,map_sub,map_ofNat,map_one,AlgHom.commutes]

lemma map_shiftSq (s : ℂ) : φ (r.shiftSq s x y) = r.shiftSq s (φ x) (φ y) := by
  simp only [shiftSq,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,AlgHom.commutes]

end RingData

end TruthMines.Results.RingSpinMoments
