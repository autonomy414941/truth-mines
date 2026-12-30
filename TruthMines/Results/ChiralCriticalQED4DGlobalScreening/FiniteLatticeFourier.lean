/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ZeroModeShiftCoulombAndLowerBound
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Fourier analysis on the actual finite rectangular torus

The product of native primitive cyclic additive characters is used
on the actual dependent product of cyclic site coordinates. All
normalizations retain the site cardinal, including Nyquist modes.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def latticeCharacter (q x : Site4D L) : ℂ :=
  ∏ μ : Fin 4,ZMod.stdAddChar (q μ*x μ)

theorem latticeCharacter_zero (q : Site4D L) : latticeCharacter q 0=1 := by
  simp [latticeCharacter]

theorem latticeCharacter_symm (q x : Site4D L) : latticeCharacter q x=latticeCharacter x q := by
  unfold latticeCharacter
  congr 1
  funext μ
  rw [mul_comm]

theorem latticeCharacter_add (q x y : Site4D L) :
    latticeCharacter q (x+y)=latticeCharacter q x*latticeCharacter q y := by
  unfold latticeCharacter
  simp only [Pi.add_apply,mul_add,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem latticeCharacter_add_freq (q r x : Site4D L) :
    latticeCharacter (q+r) x=latticeCharacter q x*latticeCharacter r x := by
  rw [latticeCharacter_symm (q+r),latticeCharacter_add,latticeCharacter_symm x q,latticeCharacter_symm x r]

theorem latticeCharacter_norm (q x : Site4D L) : ‖latticeCharacter q x‖=1 := by
  unfold latticeCharacter
  simp only [norm_prod,ZMod.stdAddChar_apply,Circle.norm_coe,prod_const_one]

theorem latticeCharacter_conj (q x : Site4D L) :
    star (latticeCharacter q x)=latticeCharacter (-q) x := by
  have h₁ : latticeCharacter q x*latticeCharacter (-q) x=1 := by
    rw [← latticeCharacter_add_freq,add_neg_cancel,latticeCharacter_symm,latticeCharacter_zero]
  have h₂ : latticeCharacter q x*star (latticeCharacter q x)=1 := by
    change latticeCharacter q x*(starRingEnd ℂ) (latticeCharacter q x)=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,latticeCharacter_norm]
    norm_num
  exact mul_left_cancel₀ (by
    intro h
    have hn := latticeCharacter_norm q x
    rw [h,norm_zero] at hn
    exact zero_ne_one hn) (h₂.trans h₁.symm)

/-- The native additive character, not a separately postulated phase. -/
def latticeAddChar (q : Site4D L) : AddChar (Site4D L) ℂ where
  toFun := latticeCharacter q
  map_zero_eq_one' := latticeCharacter_zero q
  map_add_eq_mul' := latticeCharacter_add q

theorem latticeCharacter_sum (q : Site4D L) :
    ∑ x : Site4D L,latticeCharacter q x=if q=0 then (Fintype.card (Site4D L):ℂ) else 0 := by
  classical
  split_ifs with h
  · subst q
    simp [latticeCharacter]
  · have hne : latticeAddChar q≠1 := by
      intro hc
      have hq : ∃ μ : Fin 4,q μ≠0 := by
        by_contra! hz
        exact h (funext hz)
      obtain ⟨μ,hμ⟩ := hq
      let x : Site4D L := Function.update (0 : Site4D L) μ (1 : ZMod (L μ))
      have hval : latticeCharacter q x=ZMod.stdAddChar (q μ) := by
        unfold latticeCharacter
        rw [Finset.prod_eq_single μ]
        · simp [x]
        · intro i _ hi
          simp [x,Function.update_of_ne hi]
        · simp
      have hh := congrFun (congrArg (fun c : AddChar (Site4D L) ℂ ↦ (c : Site4D L→ℂ)) hc) x
      change latticeCharacter q x=1 at hh
      rw [hval,← (ZMod.stdAddChar (N := L μ)).map_zero_eq_one] at hh
      exact hμ (ZMod.injective_stdAddChar hh)
    exact AddChar.sum_eq_zero_of_ne_one hne

theorem latticeCharacter_orth (x y : Site4D L) :
    ∑ q : Site4D L,latticeCharacter q x*star (latticeCharacter q y)=
      if x=y then (Fintype.card (Site4D L):ℂ) else 0 := by
  have h (q : Site4D L) : latticeCharacter q x*star (latticeCharacter q y)=latticeCharacter (x-y) q := by
    rw [latticeCharacter_symm q x,latticeCharacter_symm q y,latticeCharacter_conj,← latticeCharacter_add_freq,sub_eq_add_neg]
  simp_rw [h,latticeCharacter_sum,sub_eq_zero]

def finiteLatticeFourier (f : Site4D L→ℂ) (q : Site4D L) : ℂ :=
  ∑ x : Site4D L,f x*star (latticeCharacter q x)

theorem finiteLatticeFourier_zero (f : Site4D L→ℂ) : finiteLatticeFourier f 0=∑ x,f x := by
  simp [finiteLatticeFourier,latticeCharacter]

theorem latticeCharacter_shift (q x : Site4D L) (μ : Fin 4) :
    latticeCharacter q (shiftSite x μ)=latticeCharacter q x*ZMod.stdAddChar (q μ) := by
  have hx : shiftSite x μ=x+Function.update (0 : Site4D L) μ (1 : ZMod (L μ)) := by
    funext i
    by_cases hi : i=μ
    · subst i; simp [shiftSite]
    · simp [shiftSite,hi]
  rw [hx,latticeCharacter_add]
  congr 1
  unfold latticeCharacter
  rw [Finset.prod_eq_single μ]
  · simp
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · simp

theorem finiteLatticeFourier_shift (f : Site4D L→ℂ) (q : Site4D L) (μ : Fin 4) :
    finiteLatticeFourier (fun x ↦ f (shiftSite x μ)) q=
      ZMod.stdAddChar (q μ)*finiteLatticeFourier f q := by
  unfold finiteLatticeFourier
  rw [Finset.mul_sum]
  have h (x : Site4D L) : f (shiftSite x μ)*star (latticeCharacter q x)=
      ZMod.stdAddChar (q μ)*(f (shiftSite x μ)*star (latticeCharacter q (shiftSite x μ))) := by
    rw [latticeCharacter_shift,star_mul]
    have hnorm : ‖ZMod.stdAddChar (q μ)‖=1 := by simp [ZMod.stdAddChar_apply]
    have hh : ZMod.stdAddChar (q μ)*star (ZMod.stdAddChar (q μ))=1 := by
      change ZMod.stdAddChar (q μ)*(starRingEnd ℂ) (ZMod.stdAddChar (q μ))=1
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hnorm]
      norm_num
    calc
      _ = (ZMod.stdAddChar (q μ)*star (ZMod.stdAddChar (q μ)))*
        (f (shiftSite x μ)*star (latticeCharacter q x)) := by rw [hh,one_mul]
      _ = _ := by ring
  simp_rw [h,← Finset.mul_sum]
  congr 1
  let e : Site4D L≃Site4D L := ⟨fun x ↦ shiftSite x μ,fun x ↦ unshiftSite x μ,
    fun x ↦ unshift_shiftSite x μ,fun x ↦ shift_unshiftSite x μ⟩
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem finiteLatticeFourier_inverse (f : Site4D L→ℂ) (y : Site4D L) :
    ∑ q : Site4D L,finiteLatticeFourier f q*latticeCharacter q y=(Fintype.card (Site4D L):ℂ)*f y := by
  classical
  unfold finiteLatticeFourier
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum, mul_comm (star _) (latticeCharacter _ _), latticeCharacter_orth]
  simp [mul_comm]

theorem finiteLatticeFourier_cross_parseval (f g : Site4D L→ℂ) :
    ∑ q : Site4D L,finiteLatticeFourier f q*star (finiteLatticeFourier g q)=
      (Fintype.card (Site4D L):ℂ)*∑ x : Site4D L,f x*star (g x) := by
  have he (q : Site4D L) : star (finiteLatticeFourier g q)=
      ∑ y : Site4D L,star (g y)*latticeCharacter q y := by
    unfold finiteLatticeFourier
    simp [star_mul,mul_comm]
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (y : Site4D L) :
      (∑ q : Site4D L,finiteLatticeFourier f q*(star (g y)*latticeCharacter q y)) =
        star (g y)*(∑ q : Site4D L,finiteLatticeFourier f q*latticeCharacter q y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  simp_rw [h,finiteLatticeFourier_inverse]
  apply Finset.sum_congr rfl
  intro x _
  ring


theorem finiteLatticeFourier_parseval (f : Site4D L→ℂ) :
    ∑ q : Site4D L,Complex.normSq (finiteLatticeFourier f q)=
      (Fintype.card (Site4D L):ℝ)*∑ x : Site4D L,Complex.normSq (f x) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj,starRingEnd_apply]
  exact finiteLatticeFourier_cross_parseval f f

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
