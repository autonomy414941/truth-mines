/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith

/-! # Exact Stage-2 integer-spin cost ceiling

The integer-spin normalized character is the native SU(2) Weyl
character of even highest weight, at half the SO(3) rotation angle.
The volume cost uses the stated one-loop normalization of the source.
All inequalities are exact; no floating point scan over spins.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel
open scoped BigOperators Classical

/-- Normalized integer-spin character at SO(3) rotation angle θ,
in its sine-quotient expression (used away from sin(θ/2)=0). -/
def integerSpinCharacter (j : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((2*(j:ℝ)+1)*(θ/2))/((2*(j:ℝ)+1)*Real.sin (θ/2))

/-- Equality to the actual native spin character for any lift of
the stated conjugacy half-trace. -/
theorem integerSpinCharacter_native (j : ℕ) (θ : ℝ) (U : SUN 2)
    (hU : halfTrace U=Real.cos (θ/2)) (hθ : Real.sin (θ/2) ≠ 0) :
    integerSpinCharacter j θ = spinCharacter (2*j) U/(2*(j:ℝ)+1) := by
  have h := spinCharacter_mul_sin_of_halfTrace_eq_cos (2*j) U hU
  push_cast at h
  unfold integerSpinCharacter
  rw [← h]
  field_simp

/-- The trial four-link loop cost (one angle π, twenty angles π/4). -/
def spinLoopCost (j : ℕ) : ℝ :=
  (1-integerSpinCharacter j Real.pi)+20*(1-integerSpinCharacter j (Real.pi/4))

/-- The required volume exponent, with T_j/d_j=j(j+1)/3 and C₂=2. -/
def spinVolumeCost (j : ℕ) : ℝ :=
  (16*Real.pi^2/11)*(j:ℝ)*((j:ℝ)+1)

def spinRatioCeiling : ℝ :=
  11*(11-5*Real.sqrt 2)/(24*Real.pi^2)

private theorem sqrt_two_lt : Real.sqrt 2 < 71/50 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]

private theorem sqrt_two_gt : 7/5 < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]

private theorem sin_eighth_gt : (3/8:ℝ) < Real.sin (Real.pi/8) := by
  rw [Real.sin_pi_div_eight]
  have h := Real.sq_sqrt (show 0≤2-Real.sqrt 2 by linarith [sqrt_two_lt])
  nlinarith [Real.sqrt_nonneg (2-Real.sqrt 2),sqrt_two_lt]

private theorem three_eighth_ratio :
    Real.sin (3*Real.pi/8)/Real.sin (Real.pi/8) = 1+Real.sqrt 2 := by
  rw [show 3*Real.pi/8=Real.pi/2-Real.pi/8 by ring,
    Real.sin_pi_div_two_sub,Real.cos_pi_div_eight,Real.sin_pi_div_eight]
  have hs : 0 < Real.sqrt (2-Real.sqrt 2) := Real.sqrt_pos.2 (by linarith [sqrt_two_lt])
  have h1 := Real.sq_sqrt (show 0≤2-Real.sqrt 2 by linarith [sqrt_two_lt])
  have h2 := Real.sq_sqrt (show 0≤2+Real.sqrt 2 by positivity)
  have h3 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have he : Real.sqrt (2+Real.sqrt 2)=(1+Real.sqrt 2)*Real.sqrt (2-Real.sqrt 2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,h1,h2]
    have h4 : Real.sqrt 2^3=2*Real.sqrt 2 := by rw [pow_succ,h3]
    nlinarith [h4]
  rw [he]
  field_simp [hs.ne']

/-- Exact spin-one loop cost. -/
theorem spinLoopCost_one : spinLoopCost 1 = 4*(11-5*Real.sqrt 2)/3 := by
  have hsin : Real.sin (3*Real.pi/8)=(1+Real.sqrt 2)*Real.sin (Real.pi/8) :=
    (div_eq_iff (ne_of_gt (by linarith [sin_eighth_gt]))).mp three_eighth_ratio
  unfold spinLoopCost integerSpinCharacter
  norm_num
  rw [show (3:ℝ)*(Real.pi/2)=Real.pi/2+((1:ℕ):ℝ)*Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi (Real.pi/2) 1,Real.sin_pi_div_two]
  rw [show (3:ℝ)*(Real.pi/4/2)=3*Real.pi/8 by ring,
    show Real.pi/4/2=Real.pi/8 by ring,hsin]
  have ha : Real.sin (Real.pi/8)≠0 := (by linarith [sin_eighth_gt] : 0<Real.sin (Real.pi/8)).ne'
  generalize hx : Real.sin (Real.pi/8) = b at *
  field_simp [ha]
  ring

/-- Exact spin-two value; it is strictly below the spin-one ratio. -/
theorem spinLoopCost_two : spinLoopCost 2 = (84-20*Real.sqrt 2)/5 := by
  have hsin : Real.sin (5*Real.pi/8)=(1+Real.sqrt 2)*Real.sin (Real.pi/8) := by
    rw [show 5*Real.pi/8=Real.pi-3*Real.pi/8 by ring,Real.sin_pi_sub]
    exact (div_eq_iff (ne_of_gt (by linarith [sin_eighth_gt]))).mp three_eighth_ratio
  unfold spinLoopCost integerSpinCharacter
  norm_num
  rw [show (5:ℝ)*(Real.pi/2)=Real.pi/2+((2:ℕ):ℝ)*Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi (Real.pi/2) 2,Real.sin_pi_div_two]
  rw [show (5:ℝ)*(Real.pi/4/2)=5*Real.pi/8 by ring,
    show Real.pi/4/2=Real.pi/8 by ring,hsin]
  have ha : Real.sin (Real.pi/8)≠0 := (by linarith [sin_eighth_gt] : 0<Real.sin (Real.pi/8)).ne'
  generalize hx : Real.sin (Real.pi/8) = b at *
  field_simp [ha]
  ring

theorem spinLoopCost_zero : spinLoopCost 0 = 0 := by
  have hs : Real.sin (Real.pi/8) ≠ 0 := (by linarith [sin_eighth_gt] : 0<Real.sin (Real.pi/8)).ne'
  norm_num only [spinLoopCost,integerSpinCharacter,Nat.cast_zero,mul_zero,zero_add,one_mul,
    Real.sin_pi_div_two,div_one,sub_self,show Real.pi/4/2=Real.pi/8 by ring,div_self hs,add_zero]

/-- Uniform upper bound for all j≥3 using |sin|≤1 and a strict
rational lower bound on sin(π/8). -/
theorem spinLoopCost_large {j : ℕ} (hj : 3 ≤ j) : spinLoopCost j < 29 := by
  let d : ℝ := 2*(j:ℝ)+1
  have hd : 7 ≤ d := by dsimp [d]; exact_mod_cast (show 7≤2*j+1 by omega)
  have hd0 : 0 < d := by linarith
  have hs : 3/8 < Real.sin (Real.pi/8) := sin_eighth_gt
  have hds : (21/8:ℝ) < d*Real.sin (Real.pi/8) := by
    nlinarith [mul_nonneg (show 0≤d-7 by linarith) (show 0≤Real.sin (Real.pi/8)-3/8 by linarith)]
  have hA : -(1/7:ℝ) ≤ Real.sin (d*(Real.pi/2))/d := by
    apply (le_div_iff₀ hd0).2
    linarith [Real.neg_one_le_sin (d*(Real.pi/2))]
  have hB : -(8/21:ℝ) < Real.sin (d*(Real.pi/8))/(d*Real.sin (Real.pi/8)) := by
    apply (lt_div_iff₀ (by linarith : 0<d*Real.sin (Real.pi/8))).2
    linarith [Real.neg_one_le_sin (d*(Real.pi/8))]
  unfold spinLoopCost integerSpinCharacter
  change (1-Real.sin (d*(Real.pi/2))/(d*Real.sin (Real.pi/2)))+
    20*(1-Real.sin (d*(Real.pi/4/2))/(d*Real.sin (Real.pi/4/2)))<29
  rw [Real.sin_pi_div_two,mul_one,show Real.pi/4/2=Real.pi/8 by ring]
  linarith

/-- All nontrivial integer-spin representations obey the exact cost
ceiling, with strict inequality unless j=1. The zero spin costs zero. -/
theorem spinLoopCost_le (j : ℕ) :
    spinLoopCost j ≤ (spinLoopCost 1/2)*(j:ℝ)*((j:ℝ)+1) := by
  have hs : 0<spinLoopCost 1 := by rw [spinLoopCost_one]; linarith [sqrt_two_lt]
  rcases j with _|_|_|j
  · simp [spinLoopCost_zero]
  · norm_num
  · rw [spinLoopCost_two,spinLoopCost_one]
    norm_num
    linarith [sqrt_two_lt]
  · have hj : 3 ≤ j+1+1+1 := by omega
    have h := spinLoopCost_large hj
    have hN : (3:ℝ) ≤ (j+1+1+1:ℕ) := by exact_mod_cast hj
    have hC : 29 < 6*spinLoopCost 1 := by rw [spinLoopCost_one]; linarith [sqrt_two_lt]
    nlinarith [mul_nonneg hs.le (show 0≤((j+1+1+1:ℕ):ℝ)*(((j+1+1+1:ℕ):ℝ)+1)-12 by nlinarith)]

theorem spinLoopCost_strict {j : ℕ} (hj : 2 ≤ j) :
    spinLoopCost j < (spinLoopCost 1/2)*(j:ℝ)*((j:ℝ)+1) := by
  have hs : 0<spinLoopCost 1 := by rw [spinLoopCost_one]; linarith [sqrt_two_lt]
  by_cases h : j=2
  · subst j
    rw [spinLoopCost_two,spinLoopCost_one]
    norm_num
    linarith [sqrt_two_lt]
  · have h3 : 3≤j := by omega
    have hN : (3:ℝ)≤j := by exact_mod_cast h3
    have h := spinLoopCost_large h3
    have hC : 29 < 6*spinLoopCost 1 := by rw [spinLoopCost_one]; linarith [sqrt_two_lt]
    nlinarith [mul_nonneg hs.le (show 0≤(j:ℝ)*((j:ℝ)+1)-12 by nlinarith)]

theorem spinRatioCeiling_pos_lt_one : 0 < spinRatioCeiling ∧ spinRatioCeiling < 1 := by
  have hp := Real.pi_gt_three
  unfold spinRatioCeiling
  constructor
  · positivity [show 0<11-5*Real.sqrt 2 by linarith [sqrt_two_lt]]
  · apply (div_lt_one (by positivity)).2
    nlinarith [Real.sqrt_nonneg 2]

theorem spin_cost_factor (j : ℕ) :
    spinRatioCeiling*spinVolumeCost j = (spinLoopCost 1/2)*(j:ℝ)*((j:ℝ)+1) := by
  unfold spinRatioCeiling spinVolumeCost
  rw [spinLoopCost_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Sharp source universal irreducible ratio. -/
theorem spin_ratio_bound {j : ℕ} (hj : 0<j) :
    spinLoopCost j/spinVolumeCost j ≤ spinRatioCeiling := by
  have hp : 0<spinVolumeCost j := by unfold spinVolumeCost; positivity
  apply (div_le_iff₀ hp).2
  rw [spin_cost_factor]
  exact spinLoopCost_le j

theorem spin_ratio_eq_iff {j : ℕ} (hj : 0<j) :
    spinLoopCost j/spinVolumeCost j = spinRatioCeiling ↔ j=1 := by
  have hp : 0<spinVolumeCost j := by unfold spinVolumeCost; positivity
  rw [div_eq_iff hp.ne',spin_cost_factor]
  constructor
  · intro he
    by_contra! hn
    exact (spinLoopCost_strict (show 2≤j by omega)).ne he
  · rintro rfl
    ring

end TruthMines.Results.YangMills4DMassGap.Stage2
