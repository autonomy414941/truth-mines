module

public import TruthMines.Results.VacuumLens.Signed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of the projection scale with the total separation
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

/-- The upper estimate for a mass on the far side of an exterior cut. -/
theorem scaleBounds {a d θ r U T L : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hr : 0 < r) (hr' : r < 1) (ht : 0 < T)
    (hu : 0 < U) (had : a ≤ d) (hsize : (1-r)*d ≤ 1)
    (hθ : θ=(1-r^2)*a) (hU : U*a ≤ d*(1-θ))
    (hmass : T ≤ d*(θ-r)) (hl : (1-r)*a ≤ L) :
    T ≤ a ∧ T ≤ d^2 ∧ T ≤ d*L ∧ T*(1-r) ≤ L := by
  have h₀ : 0 < 1-θ := pos_of_mul_pos_right ((mul_pos hu ha).trans_le hU) hd.le
  have h₁ : 0 < θ-r := pos_of_mul_pos_right (ht.trans_le hmass) hd.le
  have h₂ : θ ≤ a := by nlinarith only [hθ,mul_nonneg (sq_nonneg r) ha.le]
  have h₃ : T ≤ θ := by
    have h₄ : θ-r ≤ (1-r)*θ := by nlinarith only [mul_pos hr h₀]
    linarith only [hmass,mul_le_mul_of_nonneg_left h₄ hd.le,
      mul_le_mul_of_nonneg_right hsize (show 0 ≤ θ by linarith)]
  have h₅ := h₃.trans h₂
  have h₆ : T ≤ d^2 := by
    nlinarith only [hmass,mul_le_mul_of_nonneg_left
      (show θ-r ≤ d by linarith) hd.le]
  have h₇ : T ≤ d*L := by
    have hx : (1+r)*T ≤ d*((1-r)*(1+r)*a) := by
      rw [show (1-r)*(1+r)*a=θ by linarith only [hθ]]
      linarith only [hmass,mul_le_mul_of_nonneg_left (h₅.trans had) hr.le]
    apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
    linarith only [hx,mul_le_mul_of_nonneg_left hl (show 0 ≤ d*(1+r) by positivity)]
  refine ⟨h₅,h₆,h₇,?_⟩
  have hl' := (mul_pos (sub_pos.mpr hr') ha).le.trans hl
  linarith only [mul_le_mul_of_nonneg_left h₇ (sub_nonneg.mpr hr'.le),
    mul_le_mul_of_nonneg_right hsize hl']

private theorem invScale {r τ d N : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ht : 0 ≤ τ) (hd : 0 < d) (hN : 0 < N)
    (hs : (1-r)*d ≤ 1) (hb : τ ≤ (1-r-r*N)*d^2) :
    1/(1-r)+τ ≤ 1/(r*N) := by
  let z := 1-r-r*N
  have hz : 0 ≤ z := nonneg_of_mul_nonneg_left (ht.trans hb) (sq_pos_of_pos hd)
  have hm : r*N ≤ 1-r := by dsimp [z] at hz; linarith
  have ht' : τ*(1-r)*(r*N) ≤ z := by
    have hx := sub_pos.mpr hr'
    have h₁ := mul_le_mul_of_nonneg_right hm (show 0 ≤ τ*(1-r) by positivity)
    have h₂ : ((1-r)*d)^2 ≤ 1 := by nlinarith [show 0 ≤ (1-r)*d by positivity]
    have h₃ := mul_le_mul_of_nonneg_right hb (sq_nonneg (1-r))
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-r-r*N from hz)]
  have := sub_pos.mpr hr'
  field_simp
  dsimp only [z] at ht'
  linarith only [ht']

theorem transverseScale {r τ a b d N U θ u c : ℝ}
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < a)
    (hd : 0 < d) (hu : 0 < u) (hN : 0 < N) (ht : 0 ≤ τ)
    (he : d=a+τ*b) (hsize : (1-r)*d ≤ 1)
    (hbound : τ ≤ (1-r-r*N)*d^2) (hb' : b ≤ a)
    (hU : U*a ≤ d*(1-θ)) (hdef : θ=(1-r^2)*a)
    (hU' : U=u/r) (hc : c*(N*(r/(1+u)))=1-N*u) :
    d ≤ c := by
  have hv := invScale hr hr' ht hd hN hsize hbound
  have hx : U ≤ 1-θ+τ*(1-b*(1-r^2)) := by
    apply le_of_mul_le_mul_right _ ha
    rw [he,hdef] at hU
    rw [hdef]
    linarith only [hU,mul_le_mul_of_nonneg_left hb' ht]
  have ha' : (1-r^2)*d = θ + (1-r^2)*(τ*b) := by rw [he,hdef]; ring
  have hy : r^2*d ≤ r/(1-r) := by
    rw [le_div_iff₀ (sub_pos.mpr hr')]
    nlinarith only [mul_le_mul_of_nonneg_left hsize (sq_nonneg r),hr,hr']
  have hz : d ≤ 1/(r*N)-U := by
    rw [show 1/(1-r)=1+r/(1-r) by have := sub_pos.mpr hr'; field_simp; ring] at hv
    linarith only [hv,hy,hx,ha']
  have h₀ : c/(1+u)=1/(r*N)-U := by
    rw [hU']
    field_simp at hc ⊢
    linarith only [hc]
  rw [← h₀,le_div_iff₀ (by positivity)] at hz
  nlinarith only [hz,mul_pos hd hu]


end TruthMines.Results.VacuumLens
