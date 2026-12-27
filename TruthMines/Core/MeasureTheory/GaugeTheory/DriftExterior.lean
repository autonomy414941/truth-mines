module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftStaples
import Mathlib.Tactic

/-!
# From conditional spin products to the two-cut test

The field, directed edges and even the number of participating
spins may vary with the exterior configuration. Integrate separately
on each box. A bound on one side of the reference log ratio is
provided by the finite spectral comparison, the other by clipping.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph

open _root_.MeasureTheory DriftKernel DriftHaar DirectionalPin WilsonSlabExit

def Realized (b : ℕ) (radius v : ℝ) : Prop :=
  ∃ (n : ℕ) (W : Wiring (Fin n) 1 b) (h : Fin n → Spin) (Y : Fin n → C(SUN 2, Row)),
    (∀ i g, ‖Y i g‖ ≤ radius) ∧ v = W.expectation h Y

theorem reference {Q : Pair} {w : ℝ} (hw : 0 ≤ w)
    (hi : Q.small^2/Q.big ≤ (1+w)^2)
    (lo : (1-1152/10^9)^2 * Q.big ≤ Q.small^2) :
    |Q.excess| ≤ 2*w + 0.0000024 := by
  have h := div_pos (pow_pos Q.s 2) Q.b
  have hp : 0 < (1:ℝ)-1152/10^9 := by norm_num
  have a := Real.log_le_log h hi
  have b := Real.log_le_log (pow_pos hp 2) ((le_div_iff₀ Q.b).mpr lo)
  rw [Real.log_pow] at a b
  push_cast at a b
  have c := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at c
  rw [Pair.excess,abs_le]
  constructor
  · linarith only [hw,b,c]
  · linarith only [a,Real.log_le_sub_one_of_pos (show 0 < 1+w by linarith)]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {P Q : Pair} {A : Ω → ℝ} {B : Ξ → ℝ}

/-- The displayed averages are both taken relative to the original
laws, including any random choices of successors. -/
structure Exterior (μ : Measure Ω) (ν : Measure Ξ) (A : Ω → ℝ) (B : Ξ → ℝ)
    (P Q : Pair) (radius : ℝ) : Prop where
  small : ∀ x, Realized 8 radius (A x)
  big : ∀ y, Realized 16 radius (B y)
  ia : Integrable A μ
  ib : Integrable B ν
  eq₁ : P.small / Q.small = ∫ x, A x ∂μ
  eq₂ : P.big / Q.big = ∫ y, B y ∂ν

theorem Exterior.enough110 (e : Exterior μ ν A B P Q 0.8)
    (hi : Q.small^2/Q.big ≤ (1+0.003586)^2)
    (lo : (1-1152/10^9)^2 * Q.big ≤ Q.small^2) : Enough P 0.00050 := by
  refine tube110 ?_ (reference (by norm_num) hi lo)
  apply fromExterior (by norm_num) (by norm_num) A B e.ia e.ib _ _ e.eq₁ e.eq₂
  · intro x
    obtain ⟨n,W,h,Y,hY,hx⟩ := e.small x
    rw [hx]
    exact W.priced110 h Y hY
  · intro y
    obtain ⟨n,W,h,Y,hY,hy⟩ := e.big y
    rw [hy]
    exact W.priced110 h Y hY

theorem Exterior.enough111 (e : Exterior μ ν A B P Q 0.65)
    (hi : Q.small^2/Q.big ≤ (1+0.004838)^2)
    (lo : (1-1152/10^9)^2 * Q.big ≤ Q.small^2) : Enough P 0.00006 := by
  refine tube111 ?_ (reference (by norm_num) hi lo)
  apply fromExterior (by norm_num) (by norm_num) A B e.ia e.ib _ _ e.eq₁ e.eq₂
  · intro x
    obtain ⟨n,W,h,Y,hY,hx⟩ := e.small x
    rw [hx]
    exact W.priced111 h Y hY
  · intro y
    obtain ⟨n,W,h,Y,hY,hy⟩ := e.big y
    rw [hy]
    exact W.priced111 h Y hY

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph
